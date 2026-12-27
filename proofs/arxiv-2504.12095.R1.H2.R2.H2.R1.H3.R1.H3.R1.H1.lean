import OMAReductions.R_arxiv_2504_12095_R1_H2_R2_H2_R1_H3_R1_H3_R1

-- Credit: @ArneDeutsch
/-!
# Nested minimal regions

Part 1 of the descent from a cut of size at most twelve.
For context see Conjecture 1.1 at https://arxiv.org/abs/2504.12095.
-/
-- CoreWalk
noncomputable section
namespace Grove
open SimpleGraph Finset Classical
variable {V : Type} (G : SimpleGraph V) (S : Finset V)
def nbr (x : V) := S.filter (G.Adj x)
def edges (F : V → V → ℕ) := ∑ x ∈ S, ∑ y ∈ nbr G S x, F x y
def darts := ∑ x ∈ S, (nbr G S x).card
def core := ∀ x ∈ S, (nbr G S x).card = 2 ∨ (nbr G S x).card = 3
theorem flip (F : V → V → ℕ) :
    edges G S F = edges G S (fun x y => F y x) := by
  unfold edges nbr
  simp only [sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by rw [adj_comm]
theorem constant (a : ℕ) :
    edges G S (fun _ _ => a) = darts G S * a := by
  simp [edges,darts,sum_mul]
theorem add (F H : V → V → ℕ) :
    edges G S (fun x y => F x y + H x y) = edges G S F + edges G S H := by
  simp [edges,sum_add_distrib]
theorem scale (a : ℕ) (F : V → V → ℕ) :
    edges G S (fun x y => a * F x y) = a * edges G S F := by
  simp [edges,mul_sum]
theorem mono {F H : V → V → ℕ} (h : ∀ x ∈ S, ∀ y ∈ nbr G S x, F x y ≤ H x y) :
    edges G S F ≤ edges G S H :=
  sum_le_sum fun x hx => sum_le_sum (h x hx)
def branch (y : V) := if (nbr G S y).card = 3 then 1 else 0
def mult (y : V) := if (nbr G S y).card = 3 then 1 else 2
def rich := edges G S (fun x _ => branch G S x)
variable {G S}
lemma choices (h : core G S) {x y : V} (hy : y ∈ S) (hx : x ∈ nbr G S y) :
    mult G S y * ((nbr G S y).erase x).card = 2 := by
  have := card_erase_add_one hx
  unfold mult
  rcases h y hy with d|d <;> split <;> omega
theorem stationary (h : core G S) (F : V → V → ℕ) :
    edges G S (fun x y => mult G S y * ∑ z ∈ (nbr G S y).erase x, F y z) =
    2 * edges G S F := by
  rw [flip]
  unfold edges
  rw [mul_sum]
  refine sum_congr rfl fun y hy => ?_
  let N := nbr G S y
  have switch : (∑ x ∈ N, ∑ z ∈ N.erase x, F y z) =
      ∑ z ∈ N, ∑ _x ∈ N.erase z, F y z := by
    have E (u : V) : N.erase u = N.filter (· ≠ u) := by ext; simp [and_comm]
    simp only [E,sum_filter]
    rw [sum_comm]
    exact sum_congr rfl fun z _ => sum_congr rfl fun x _ => by split <;> split <;> grind
  rw [← mul_sum, switch, mul_sum, mul_sum]
  refine sum_congr rfl fun z hz => ?_
  rw [sum_const,smul_eq_mul,← mul_assoc,choices h hy hz]
variable (G S)
def routes : ℕ → V → V → Finset (List V)
  | 0, _, y => {[y]}
  | i+1, x, y => ((nbr G S y).erase x).biUnion fun z =>
      (routes i y z).image (List.cons y)
variable {G S} {i : ℕ} {x y : V} {p : List V}
lemma starts (hp : p ∈ routes G S i x y) : ∃ t, p = y :: t := by
  cases i with
  | zero => exact ⟨[],mem_singleton.mp hp⟩
  | succ i =>
    obtain ⟨_,_,a⟩ := mem_biUnion.mp hp
    obtain ⟨t,_,e⟩ := mem_image.mp a
    exact ⟨t,e.symm⟩
lemma sum_routes (F : List V → ℕ) :
    ∑ p ∈ routes G S (i+1) x y, F p =
      ∑ z ∈ (nbr G S y).erase x, ∑ p ∈ routes G S i y z, F (y::p) := by
  rw [routes,sum_biUnion]
  · exact sum_congr rfl fun _ _ => sum_image List.cons_injective.injOn
  intro z _ w _ ne
  refine disjoint_left.mpr ?_
  intro a ha hb
  obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
  obtain ⟨q,hq,e⟩ := mem_image.mp hb
  obtain ⟨_,rfl⟩ := starts hp
  obtain ⟨_,rfl⟩ := starts hq
  simp at e
  exact ne e.1.symm
end Grove
end

-- Mean
noncomputable section
namespace Grove
open SimpleGraph Finset Classical
variable {V : Type} (G : SimpleGraph V) (S : Finset V)
def score : List V → ℕ
  | y::z::p => branch G S y + score (z::p)
  | _ => 0
def wt : List V → ℕ
  | y::z::p => mult G S y * wt (z::p)
  | _ => 1
def mass (i : ℕ) (x y : V) := ∑ p ∈ routes G S i x y, wt G S p
def gain (i : ℕ) (x y : V) := ∑ p ∈ routes G S i x y, wt G S p * score G S p
variable {G S} {x y : V} {i : ℕ}
lemma back {x y : V} (hx : x ∈ S) (hy : y ∈ nbr G S x) :
    y ∈ S ∧ x ∈ nbr G S y := by
  obtain ⟨a,b⟩ := mem_filter.mp hy
  exact ⟨a,mem_filter.mpr ⟨hx,b.symm⟩⟩
lemma cancel {p : List V} (hp : p ∈ routes G S i x y) :
    wt G S p * 2^score G S p = 2^i := by
  induction i generalizing x y p with
  | zero => rw [show p = [y] from mem_singleton.mp hp]; rfl
  | succ i ih =>
    obtain ⟨z,_,a⟩ := mem_biUnion.mp hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp a
    obtain ⟨p,rfl⟩ := starts hq
    rw [wt,score,pow_add,pow_succ,← ih hq]
    unfold mult branch
    split <;> ring
lemma unit (h : core G S) (hx : x ∈ S) (hy : y ∈ nbr G S x) :
    mass G S i x y = 2^i := by
  induction i generalizing x y with
  | zero => simp [mass,routes,wt]
  | succ i ih =>
    obtain ⟨ys,xy⟩ := back hx hy
    unfold mass
    rw [sum_routes]
    calc
      _ = ∑ _z ∈ (nbr G S y).erase x, mult G S y * 2^i := by
        refine sum_congr rfl fun z hz => ?_
        rw [← ih ys (mem_erase.mp hz).2, mass,mul_sum]
        refine sum_congr rfl fun p hp => ?_
        obtain ⟨_,rfl⟩ := starts hp
        rw [wt]
      _ = _ := by
        rw [sum_const,smul_eq_mul,← mul_assoc,mul_comm _ (mult _ _ _),choices h ys xy,pow_succ,mul_comm]
lemma nextGain (h : core G S) (hx : x ∈ S) (hy : y ∈ nbr G S x) :
    gain G S (i+1) x y =
      2^(i+1) * branch G S y + mult G S y * ∑ z ∈ (nbr G S y).erase x, gain G S i y z := by
  rw [← unit h hx hy, gain,mass,sum_routes,sum_routes,sum_mul,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  rw [gain,sum_mul,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨_,rfl⟩ := starts hp
  rw [score,wt]
  ring
theorem mean (h : core G S) (i : ℕ) :
    edges G S (gain G S i) = 2^i * (i * rich G S) := by
  induction i with
  | zero => simp [edges,gain,routes,score]
  | succ i ih =>
    have step : edges G S (gain G S (i+1)) =
        edges G S (fun x y => 2^(i+1) * branch G S y +
          mult G S y * ∑ z ∈ (nbr G S y).erase x, gain G S i y z) :=
      sum_congr rfl fun _ hx => sum_congr rfl fun _ hy => nextGain h hx hy
    rw [step,add,scale,stationary h,ih,flip G S (fun _ y => branch G S y)]
    unfold rich
    ring
theorem tangent (j b : ℕ) : 2^j * (1+b) ≤ 2^b + 2^j*j := by
  rcases le_or_gt j b with hb|hb
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hb
    have H : 1+d ≤ 2^d := by
      induction d with
      | zero => decide
      | succ d ih => rw [pow_succ]; omega
    rw [pow_add]
    linarith only [Nat.mul_le_mul_left (2^j) H]
  · have := Nat.mul_le_mul_left (2^j) (show 1+b ≤ j by omega)
    exact this.trans (Nat.le_add_left _ _)
end Grove
end

-- Levels
noncomputable section
namespace Grove
open SimpleGraph Finset Classical
variable {V : Type} {G : SimpleGraph V} {S : Finset V}
def count (G : SimpleGraph V) (S : Finset V) (i : ℕ) (x y : V) :=
  (routes G S i x y).card
lemma lower (h : core G S) (i j : ℕ) :
    2^j * (darts G S + i * rich G S) ≤
      edges G S (count G S i) + (2^j*j) * darts G S := by
  have aux : edges G S (fun x y => 2^j * (2^i + gain G S i x y)) ≤
      edges G S (fun x y => 2^i * count G S i x y + 2^j*j*2^i) := by
    refine mono G S fun x hx y hy => ?_
    have a (p : List V) (hp : p ∈ routes G S i x y) :
        2^j * (wt G S p + wt G S p * score G S p) ≤ 2^i + 2^j*j*wt G S p := by
      have u := Nat.mul_le_mul_left (wt G S p) (tangent j (score G S p))
      rw [mul_add (wt G S p) (2^score G S p),cancel hp] at u
      linarith only [u]
    have b := sum_le_sum a
    rw [← mul_sum,sum_add_distrib,sum_add_distrib,sum_const,← mul_sum,smul_eq_mul] at b
    change 2^j * (mass G S i x y + gain G S i x y) ≤
      count G S i x y * 2^i + 2^j*j*mass G S i x y at b
    rwa [unit h hx hy,mul_comm (count _ _ _ _ _)] at b
  rw [scale,add,constant,mean h,add,scale,constant] at aux
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (2:ℕ)^i by positivity)
  linarith only [aux]
def term (a b i : ℕ) := 2^(i*a/b) * (b + i*a%b)
def total (a b k : ℕ) := 2 * ∑ i ∈ range (k+1), term a b i
theorem level (h : core G S) {a b : ℕ} (frac : a*darts G S ≤ b*rich G S) (i : ℕ) :
    term a b i * darts G S ≤ b * edges G S (count G S i) := by
  let j := i*a/b
  have u := Nat.mul_le_mul_left b (lower h i j)
  have f := Nat.mul_le_mul_left (2^j*i) frac
  have d := congrArg (fun x => 2^j*x*darts G S) (Nat.mod_add_div (i*a) b)
  change 2^j*(i*a%b+b*j)*darts G S = 2^j*(i*a)*darts G S at d
  change 2^j*(b+i*a%b)*darts G S ≤ _
  linarith only [d,f,u]
def spread (G : SimpleGraph V) (S : Finset V) (k : ℕ) (x y : V) :=
  ∑ i ∈ range (k+1), count G S i x y
theorem both (h : core G S) {a b k : ℕ} (frac : a*darts G S ≤ b*rich G S)
    (pos : 0 < darts G S)
    (cap : ∀ x ∈ S, ∀ y ∈ nbr G S x, spread G S k x y + spread G S k y x ≤ S.card) :
    total a b k ≤ S.card * b := by
  have top : edges G S (fun x y => spread G S k x y + spread G S k y x) ≤
      edges G S (fun _ _ => S.card) := mono G S cap
  rw [add,← flip G S (spread G S k), constant] at top
  have E : edges G S (spread G S k) = ∑ i ∈ range (k+1), edges G S (count G S i) := by
    unfold edges spread
    rw [sum_comm (s := range (k+1))]
    exact sum_congr rfl fun _ _ => sum_comm
  have bot := sum_le_sum (s:=range (k+1)) (fun i _ => level h frac i)
  rw [← sum_mul,← mul_sum,← E] at bot
  apply Nat.le_of_mul_le_mul_left _ pos
  unfold total
  linarith only [bot,Nat.mul_le_mul_left b top]
end Grove
end

-- Forest
noncomputable section
namespace Grove
open SimpleGraph Finset Classical
variable {V : Type} {G : SimpleGraph V} {S B : Finset V} {x y : V}
  {p q : List V} {i j k : ℕ}
def inside (G : SimpleGraph V) (B : Finset V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ x ∈ B ∧ y ∈ B
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩
lemma shape (hp : p ∈ routes G S i x y) (hy : y ∈ S) :
    p.length = i+1 ∧ p.toFinset ⊆ S := by
  induction i generalizing x y p with
  | zero => rw [show p = [y] from mem_singleton.mp hp]; simp [hy]
  | succ i ih =>
    obtain ⟨z,hz,a⟩ := mem_biUnion.mp hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp a
    obtain ⟨l,s⟩ := ih hq (mem_filter.mp (mem_erase.mp hz).2).1
    rw [List.length_cons,List.toFinset_cons]
    exact ⟨by omega,insert_subset hy s⟩
lemma path (ac : (inside G B).IsAcyclic) (xy : G.Adj x y)
    (hp : p ∈ routes G S i x y) (sub : p.toFinset ⊆ B) :
    ∃ (v : V) (w : (inside G B).Walk y v), w.IsPath ∧ w.support = p ∧
      x ∉ w.support ∧ p.getLast? = some v := by
  induction i generalizing x y p with
  | zero =>
    rw [show p = [y] from mem_singleton.mp hp]
    exact ⟨y,.nil,.nil,rfl,by simp [xy.ne],rfl⟩
  | succ i ih =>
    obtain ⟨z,hz,a⟩ := mem_biUnion.mp hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp a
    obtain ⟨ne,hz⟩ := mem_erase.mp hz
    have yz := (mem_filter.mp hz).2
    rw [List.toFinset_cons,insert_subset_iff] at sub
    obtain ⟨v,w,hw,supp,absent,last⟩ := ih yz hq sub.2
    have zb : z ∈ B := sub.2 (List.mem_toFinset.mpr (supp ▸ w.start_mem_support))
    have edge : (inside G B).Adj y z := ⟨yz,sub.1,zb⟩
    refine ⟨v,.cons edge w,hw.cons absent,by rw [Walk.support_cons,supp],?_,?_⟩
    · intro present
      have xb : x ∈ B := (insert_subset sub.1 sub.2) (by
        rw [Walk.support_cons,supp] at present
        simpa using present)
      have e := ac.eq_snd_of_adj_start (hw.cons (h:=edge) absent) ⟨xy.symm,sub.1,xb⟩ present
      rw [Walk.snd_cons] at e
      exact ne e.symm
    · obtain ⟨_,rfl⟩ := starts hq
      exact last
def clear (G : SimpleGraph V) (S : Finset V) (k : ℕ) :=
  ∀ B : Finset V, B ⊆ S → B.card ≤ 2*k+1 → (inside G B).IsAcyclic
lemma union_forest (h : clear G S k) (hx : x ∈ S) (hy : y ∈ S)
    {u w : V} (hp : p ∈ routes G S i u x) (hq : q ∈ routes G S j w y)
    (hi : i ≤ k) (hj : j ≤ k) (e : p.getLast? = q.getLast?) :
    (inside G (p.toFinset ∪ q.toFinset)).IsAcyclic := by
  obtain ⟨l,s⟩ := shape hp hx
  obtain ⟨r,t⟩ := shape hq hy
  apply h _ (union_subset s t)
  have common : (p.toFinset ∩ q.toFinset).Nonempty := by
    obtain ⟨a,rfl⟩ := starts hp
    obtain ⟨v,hv⟩ : ∃ v, (x::a).getLast? = some v :=
      ⟨_,List.getLast?_eq_getLast_of_ne_nil (by simp)⟩
    obtain ⟨_,eq⟩ := List.getLast?_eq_some_iff.mp hv
    obtain ⟨_,rfl⟩ := List.getLast?_eq_some_iff.mp (e.symm.trans hv)
    exact ⟨v,mem_inter.mpr ⟨by rw [eq];simp,by simp⟩⟩
  have := card_union_add_card_inter p.toFinset q.toFinset
  have := card_pos.mpr common
  have := List.toFinset_card_le p
  have := List.toFinset_card_le q
  omega
end Grove
end

-- Endpoints
noncomputable section
namespace Grove
open SimpleGraph Finset Classical
variable {V : Type} {G : SimpleGraph V} {S : Finset V} {x y : V}
  {p q : List V} {k : ℕ}
def ball (G : SimpleGraph V) (S : Finset V) (k : ℕ) (x y : V) :=
  (range (k+1)).biUnion fun i => routes G S i x y
lemma ball_card (hy : y ∈ S) :
    (ball G S k x y).card = spread G S k x y := by
  apply card_biUnion
  intro i _ j _ ne
  exact disjoint_left.mpr fun p hp hq => ne (by
    have := (shape hp hy).1
    have := (shape hq hy).1
    omega)
lemma extract (hp : p ∈ ball G S k x y) : ∃ i ≤ k, p ∈ routes G S i x y := by
  obtain ⟨i,hi,hp⟩ := mem_biUnion.mp hp
  exact ⟨i,Nat.le_of_lt_succ (mem_range.mp hi),hp⟩
lemma head_mem (hp : p ∈ ball G S k x y) : y ∈ p.toFinset := by
  obtain ⟨_,_,a⟩ := extract hp
  obtain ⟨_,rfl⟩ := starts a
  simp
lemma same (h : clear G S k) (hy : y ∈ S) (xy : G.Adj x y)
    (hp : p ∈ ball G S k x y) (hq : q ∈ ball G S k x y)
    (e : p.getLast? = q.getLast?) : p = q := by
  obtain ⟨_,hi,a⟩ := extract hp
  obtain ⟨_,hj,b⟩ := extract hq
  have ac := union_forest h hy hy a b hi hj e
  obtain ⟨u,w,hw,wp,_,lw⟩ := path ac xy a subset_union_left
  obtain ⟨v,t,ht,tq,_,lt⟩ := path ac xy b subset_union_right
  obtain rfl := Option.some.inj (lw.symm.trans (e.trans lt))
  refine wp.symm.trans (Eq.trans ?_ tq)
  rw [Subtype.mk.inj ((ac.subsingleton_path y u).elim ⟨w,hw⟩ ⟨t,ht⟩)]
lemma opposite (h : clear G S k) (hx : x ∈ S) (hy : y ∈ S) (xy : G.Adj x y)
    (hp : p ∈ ball G S k x y) (hq : q ∈ ball G S k y x)
    (e : p.getLast? = q.getLast?) : False := by
  obtain ⟨_,hi,a⟩ := extract hp
  obtain ⟨_,hj,b⟩ := extract hq
  have ac := union_forest h hy hx a b hi hj e
  have edge : (inside G (p.toFinset ∪ q.toFinset)).Adj x y :=
    ⟨xy,mem_union_right _ (head_mem hq),mem_union_left _ (head_mem hp)⟩
  obtain ⟨u,w,hw,_,absent,lw⟩ := path ac xy a subset_union_left
  obtain ⟨v,t,ht,_,avoid,lt⟩ := path ac xy.symm b subset_union_right
  obtain rfl := Option.some.inj (lw.symm.trans (e.trans lt))
  have eq := Subtype.mk.inj ((ac.subsingleton_path x u).elim
    ⟨t,ht⟩ ⟨.cons edge w,hw.cons absent⟩)
  apply avoid
  rw [eq,Walk.support_cons]
  exact List.mem_cons_of_mem _ w.start_mem_support
theorem capacity (h : clear G S k) (x : V) (hx : x ∈ S) (y : V) (hy : y ∈ nbr G S x) :
    spread G S k x y + spread G S k y x ≤ S.card := by
  obtain ⟨ys,xy⟩ := mem_filter.mp hy
  have dis : Disjoint (ball G S k x y) (ball G S k y x) :=
    disjoint_left.mpr fun _ a b => opposite h hx ys xy a b rfl
  rw [← ball_card ys,← ball_card hx,← card_union_of_disjoint dis]
  have target : (S.image (@some V)).card = S.card := card_image_of_injective _ (Option.some_injective _)
  rw [← target]
  refine card_le_card_of_injOn List.getLast? ?_ ?_
  · have aux {p : List V} {u v : V} (hv : v ∈ S) (a : p ∈ ball G S k u v) :
        p.getLast? ∈ S.image (@some V) := by
      obtain ⟨_,_,b⟩ := extract a
      obtain ⟨l,s⟩ := shape b hv
      have ne : p ≠ [] := by intro e; simp [e] at l
      rw [List.getLast?_eq_getLast_of_ne_nil ne]
      exact mem_image.mpr ⟨_,s (List.mem_toFinset.mpr (List.getLast_mem ne)),rfl⟩
    exact fun _ a => (mem_union.mp a).elim (aux ys) (aux hx)
  · intro p hp q hq e
    rcases mem_union.mp hp with a|a <;> rcases mem_union.mp hq with b|b
    · exact same h ys xy a b e
    · exact (opposite h hx ys xy a b e).elim
    · exact (opposite h hx ys xy b a e.symm).elim
    · exact same h hx xy.symm a b e
end Grove
end

-- Prune
noncomputable section
namespace Grove
open SimpleGraph Finset Classical
variable {V : Type} {G : SimpleGraph V} {S : Finset V} {x : V}
  {v w k : ℕ}
def subcubic (G : SimpleGraph V) (S : Finset V) :=
  ∀ x ∈ S, (nbr G S x).card ≤ 3
theorem erase_darts (G : SimpleGraph V) (hx : x ∈ S) :
    darts G (S.erase x) + 2*(nbr G S x).card = darts G S := by
  have E : ∀ y, (nbr G (S.erase x) y).card + (if G.Adj x y then 1 else 0) =
      (nbr G S y).card := by
    intro y
    have e : nbr G (S.erase x) y = (nbr G S y).erase x := by
      ext; simp [nbr,and_assoc]
    rw [e]
    split
    · rename_i h
      exact card_erase_add_one (mem_filter.mpr ⟨hx,h.symm⟩)
    · rename_i h
      rw [erase_eq_of_notMem (by simp [nbr,adj_comm,h]),add_zero]
  have z := sum_congr (s₁:=S.erase x) rfl (fun y _ => E y)
  rw [sum_add_distrib,← card_filter] at z
  have n : (S.erase x).filter (G.Adj x) = nbr G S x := by
    ext y
    simp only [nbr,mem_filter,mem_erase]
    exact ⟨fun a => ⟨a.1.2,a.2⟩,fun a => ⟨⟨a.2.ne',a.1⟩,a.2⟩⟩
  rw [n] at z
  unfold darts
  rw [two_mul,← add_assoc,z,sum_erase_add _ _ hx]
lemma trim (sub : subcubic G S) (den : w < v) (non : 0 < S.card)
    (avg : (3*v-w)*S.card ≤ v*darts G S) :
    ∃ T ⊆ S, core G T ∧ 0 < T.card ∧ (3*v-w)*T.card ≤ v*darts G T := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : core G S
    · exact ⟨S,Subset.rfl,h,non,avg⟩
    unfold core at h
    push Not at h
    obtain ⟨x,hx,a,b⟩ := h
    have d := sub x hx
    have low : (nbr G S x).card ≤ 1 := by omega
    have cnt := card_erase_add_one hx
    have del := erase_darts G hx
    have strict : 2*v < 3*v-w := by omega
    have bound : 2*v*(nbr G S x).card < 3*v-w :=
      lt_of_le_of_lt (by simpa using Nat.mul_le_mul_left (2*v) low) strict
    have new : (3*v-w)*(S.erase x).card < v*darts G (S.erase x) := by
      linarith only [avg,bound,congrArg (fun t => (3*v-w)*t) cnt,congrArg (fun t => v*t) del]
    have nz : 0 < (S.erase x).card := by
      by_contra! h
      have empty := card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
      simp [empty,darts] at new
    have small : subcubic G (S.erase x) := by
      intro y hy
      exact (card_le_card (filter_subset_filter _ (erase_subset x S))).trans
        (sub y (mem_erase.mp hy).2)
    obtain ⟨T,ts,c,p,e⟩ := ih _ (erase_ssubset hx) small nz new.le
    exact ⟨T,ts.trans (erase_subset x S),c,p,e⟩
lemma rich_eq (h : core G S) : rich G S + 6*S.card = 3*darts G S := by
  have e := sum_congr (s₁:=S) rfl (fun x hx =>
    show (∑ _y ∈ nbr G S x, branch G S x) + 6 = 3*(nbr G S x).card from by
      rcases h x hx with a|a <;> simp [branch,a])
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_comm S.card,← mul_sum] at e
  exact e
theorem density (sub : subcubic G S) (den : w < v) (non : 0 < S.card)
    (avg : (3*v-w)*S.card ≤ v*darts G S) (h : clear G S k) :
    total (3*(v-w)) (3*v-w) k ≤ S.card * (3*v-w) := by
  obtain ⟨T,ts,c,p,e⟩ := trim sub den non avg
  have pos : 0 < darts G T := by
    have := lt_of_lt_of_le (Nat.mul_pos (show 0 < 3*v-w by omega) p) e
    exact Nat.pos_of_mul_pos_left this
  have frac : 3*(v-w)*darts G T ≤ (3*v-w)*rich G T := by
    have u : 3*(v-w)+6*v = 3*(3*v-w) := by omega
    linarith only [e,congrArg (fun a => a*darts G T) u,
      congrArg (fun a => (3*v-w)*a) (rich_eq c)]
  have ct : clear G T k := fun B bs => h B (bs.trans ts)
  exact (both c frac pos (capacity ct)).trans (Nat.mul_le_mul_right _ (card_le_card ts))
end Grove
end

-- Region
noncomputable section
namespace Grove
open SimpleGraph Finset Classical
variable {V : Type} {G : SimpleGraph V} {S : Finset V} {v w k : ℕ}
def ringIn (G : SimpleGraph V) (S : Finset V) (m : ℕ) :=
  3 ≤ m ∧ ∃ f : Fin m ↪ V, (∀ i, f i ∈ S) ∧ ∀ i j,
    (i.val + 1 = j.val ∨ i.val + 1 = m ∧ j.val = 0) → G.Adj (f i) (f j)
theorem cycle {B : Finset V} (c : G.Coloring (Fin 2)) (bad : ¬ (inside G B).IsAcyclic) :
    ∃ m ≤ B.card, Even m ∧ ringIn G B m := by
  unfold IsAcyclic at bad
  push Not at bad
  obtain ⟨x,p,h⟩ := bad
  have lo := h.isCircuit.three_le_length
  let f : Fin p.length ↪ V := ⟨fun i => p.getVert i.val,fun i j e =>
    Fin.ext (h.getVert_injOn' (show i.val ≤ p.length-1 by omega)
      (show j.val ≤ p.length-1 by omega) e)⟩
  have mem (i : Fin p.length) : f i ∈ B := (p.adj_getVert_succ i.isLt).2.1
  have card : p.length ≤ B.card := by
    simpa using card_le_card_of_injOn (s:=univ) (t:=B) f (fun i _ => mem i) f.injective.injOn
  have b : (inside G B).Coloring (Fin 2) := Coloring.mk c (fun e => c.valid e.1)
  let d : (inside G B).Coloring Bool := (inside G B).recolorOfCardLE (by simp) b
  refine ⟨p.length,card,(d.even_length_iff_congr p).mpr Iff.rfl,lo,f,mem,?_⟩
  intro i j ij
  change G.Adj (p.getVert i.val) (p.getVert j.val)
  have e := (p.adj_getVert_succ i.isLt).1
  rcases ij with ij|⟨u,t⟩
  · rwa [ij] at e
  · rw [u,p.getVert_length] at e
    simpa [t] using e
lemma forest_of_no_ring (c : G.Coloring (Fin 2))
    (no : ∀ m ≤ 2*k, ¬ ringIn G S m) : clear G S k := by
  intro B sub card
  by_contra bad
  obtain ⟨m,le,⟨r,eq⟩,lo,f,mem,adj⟩ := cycle c bad
  exact no m (by omega) ⟨lo,f,fun i => sub (mem i),adj⟩
variable [Fintype V]
def boundary (G : SimpleGraph V) (S : Finset V) :=
  ∑ x ∈ S, ((nbr G univ x) \ S).card
lemma degree (reg : ∀ x, (G.neighborSet x).ncard = 3) (x : V) :
    (nbr G univ x).card = 3 := by
  have eq : (↑(nbr G univ x) : Set V) = G.neighborSet x := by
    ext; simp [nbr]
  rw [← Set.ncard_coe_finset,eq,reg]
lemma boundary_eq (reg : ∀ x, (G.neighborSet x).ncard = 3) (S : Finset V) :
    boundary G S + darts G S = 3*S.card := by
  unfold boundary darts
  rw [← sum_add_distrib]
  have e (x : V) : (nbr G univ x ∩ S) = nbr G S x := by
    ext; simp [nbr,and_comm]
  simp_rw [← e,card_sdiff_add_card_inter,degree reg]
  simp [mul_comm]
theorem moore (c : G.Coloring (Fin 2)) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (pos : 0 < S.card) (den : w < v) (frac : boundary G S * v ≤ S.card * w)
    (no : ∀ m ≤ 2*k, ¬ ringIn G S m) :
    total (3*(v-w)) (3*v-w) k ≤ S.card * (3*v-w) := by
  have sub : subcubic G S := by
    intro x _
    rw [← degree reg x]
    exact card_le_card (filter_subset_filter _ (subset_univ _))
  apply density sub den pos _ (forest_of_no_ring c no)
  have diff : 3*v-w+w = 3*v := by omega
  linarith only [frac,congrArg (fun t => v*t) (boundary_eq reg S),
    congrArg (fun t => t*S.card) diff]
end Grove
end

-- Peel
noncomputable section
namespace Grove
open SimpleGraph Finset Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S L : Finset V} {x : V}
theorem delete (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (hx : x ∈ S) (low : (nbr G S x).card ≤ 1) :
    boundary G (S.erase x) + 1 ≤ boundary G S := by
  have := erase_darts G hx
  have := card_erase_add_one hx
  have := boundary_eq reg S
  have := boundary_eq reg (S.erase x)
  omega
theorem peel (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (sub : L ⊆ S) (low : ∀ x ∈ L, (nbr G S x).card ≤ 1) :
    boundary G (S \ L) + L.card ≤ boundary G S := by
  induction L using Finset.induction_on generalizing S with
  | empty => simp
  | @insert x L hx ih =>
    obtain ⟨xs,ls⟩ := insert_subset_iff.mp sub
    have la : L ⊆ S.erase x := fun y hy =>
      mem_erase.mpr ⟨by rintro rfl; contradiction, ls hy⟩
    have lb : ∀ y ∈ L, (nbr G (S.erase x) y).card ≤ 1 := fun y hy =>
      (card_le_card (filter_subset_filter _ (erase_subset _ _))).trans
        (low y (mem_insert_of_mem hy))
    have step := delete reg xs (low x (mem_insert_self _ _))
    have eq : S \ insert x L = S.erase x \ L := by
      ext; simp [and_assoc,and_left_comm,and_comm]
    rw [eq,card_insert_of_notMem hx]
    have := ih la lb
    omega
lemma forest_cut (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (pos : 0 < S.card) (short : S.card ≤ 19) (ac : clear G S 10) :
    S.card + 2 ≤ boundary G S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : core G S
    · have cap := ac
      have d : 0 < darts G S := by
        obtain ⟨x,hx⟩ := card_pos.mp pos
        exact lt_of_lt_of_le (show 0 < (nbr G S x).card by have := h x hx; omega)
          (single_le_sum (f:=fun y => (nbr G S y).card) (fun _ _ => Nat.zero_le _) hx)
      have b := both h (a:=0) (b:=1) (by simp) d (capacity cap)
      have eq : total 0 1 10 = 22 := by decide
      omega
    unfold core at h
    push Not at h
    obtain ⟨x,hx,u,v⟩ := h
    have le : (nbr G S x).card ≤ 3 := by
      rw [← degree reg x]
      exact card_le_card (filter_subset_filter _ (subset_univ _))
    have step := delete reg hx (by omega)
    have count := card_erase_add_one hx
    by_cases e : (S.erase x).card = 0
    · have empty := card_eq_zero.mp e
      have zero : (nbr G S x).card = 0 := by
        apply card_eq_zero.mpr
        exact subset_empty.mp (show nbr G S x ⊆ ∅ by
          rw [← empty]
          exact fun y hy => mem_erase.mpr
            ⟨(mem_filter.mp hy).2.ne',(mem_filter.mp hy).1⟩)
      have a := erase_darts G hx
      simp [zero,empty,darts] at a
      have := boundary_eq reg S
      unfold darts at *
      omega
    have ac' : clear G (S.erase x) 10 := fun B bs => ac B (bs.trans (erase_subset _ _))
    have := ih _ (erase_ssubset hx) (by omega) (by omega) ac'
    omega
end Grove
end

-- Sizes
noncomputable section
namespace Grove
open SimpleGraph Finset Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V} {k : ℕ}
theorem improve (c : G.Coloring (Fin 2)) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (no : ∀ m ≤ 2*k, ¬ ringIn G S m) {b : ℕ} (cut : boundary G S ≤ b)
    {l u : ℕ} (low : l ≤ S.card) (ok : b < l)
    (cert : (u-1)*(3*l-b) < total (3*(l-b)) (3*l-b) k) : u ≤ S.card := by
  have frac : boundary G S*l ≤ S.card*b := by
    rw [mul_comm _ l]
    exact Nat.mul_le_mul low cut
  have h := moore c reg (by omega) ok frac no
  by_contra! fail
  exact (not_le_of_gt cert) (h.trans (Nat.mul_le_mul_right _ (by omega)))
end Grove
end

-- Shores
noncomputable section
namespace Grove
open SimpleGraph Finset Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V}
def long (G : SimpleGraph V) (k : ℕ) :=
  ∀ (T : Finset V), ∀ m ≤ 2*k, ¬ ringIn G T m
variable {M a k t u x r z c g C : ℕ}
end Grove
end

-- Weights
noncomputable section
namespace Grove
open SimpleGraph Finset Classical
variable {V : Type} (G : SimpleGraph V) (S : Finset V)
def marked (y : V) := (nbr G S y).card ≠ 3
def marks (B : Finset V) := (B.filter (marked G S)).card
variable {G S} {x y : V} {i k : ℕ} {p : List V}
end Grove
end

-- Layers
noncomputable section
namespace Grove
open SimpleGraph Finset Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {D T S : Finset V}
def inner (G : SimpleGraph V) (D : Finset V) := D.filter (fun x => (nbr G D x).card = 3)
lemma smallNbr (reg : ∀ x, (G.neighborSet x).ncard = 3) (D : Finset V) (x : V) :
    (nbr G D x).card ≤ 3 := by
  rw [← degree reg x]
  exact card_le_card (filter_subset_filter _ (subset_univ _))
lemma outside_count (reg : ∀ x, (G.neighborSet x).ncard = 3) (D : Finset V) :
    marks G D D ≤ boundary G D := by
  have cmp : marks G D D + darts G D ≤ 3*D.card := by
    unfold marks darts
    rw [card_filter,← sum_add_distrib]
    apply le_trans (b:=∑ _x ∈ D, (3:ℕ))
    · apply sum_le_sum
      intro x _
      have := smallNbr reg D x
      unfold marked
      split <;> omega
    · simp [mul_comm]
  have := boundary_eq reg D
  omega
lemma strip (reg : ∀ x, (G.neighborSet x).ncard = 3) (ts : T ⊆ D)
    (low : ∀ x ∈ T, (nbr G D x).card ≤ 2) :
    boundary G (D \ T) + (D \ T).card ≤ boundary G D + D.card := by
  induction T using Finset.induction_on generalizing D with
  | empty => simp
  | @insert x T hx ih =>
    obtain ⟨xs,ls⟩ := insert_subset_iff.mp ts
    have la : T ⊆ D.erase x := fun y hy =>
      mem_erase.mpr ⟨by rintro rfl; contradiction, ls hy⟩
    have lb : ∀ y ∈ T, (nbr G (D.erase x) y).card ≤ 2 := fun y hy =>
      (card_le_card (filter_subset_filter _ (erase_subset _ _))).trans
        (low y (mem_insert_of_mem hy))
    have eq : D \ insert x T = D.erase x \ T := by
      ext; simp [and_assoc,and_left_comm,and_comm]
    rw [eq]
    refine (ih la lb).trans ?_
    have := boundary_eq reg D
    have := boundary_eq reg (D.erase x)
    have := card_erase_add_one xs
    have := low x (mem_insert_self _ _)
    have := erase_darts G xs
    omega
theorem layer (reg : ∀ x, (G.neighborSet x).ncard = 3) (D : Finset V) :
    inner G D ⊆ D ∧ D.card ≤ (inner G D).card + boundary G D ∧
    boundary G (inner G D) ≤ 2*boundary G D ∧
    boundary G (inner G D) + (inner G D).card ≤ boundary G D + D.card := by
  let T := D.filter (marked G D)
  have sub : T ⊆ D := filter_subset _ _
  have eq : inner G D = D \ T := by ext; simp [inner,T,marked]; tauto
  have low : ∀ x ∈ T, (nbr G D x).card ≤ 2 := by
    intro x h
    have := (mem_filter.mp h).2
    have l := smallNbr reg D x
    unfold marked at *
    omega
  have le : T.card ≤ boundary G D := outside_count reg D
  have := card_sdiff_add_card_eq_card sub
  have := strip reg sub low
  rw [eq]
  exact ⟨sdiff_subset,by omega,by omega,by omega⟩
def depths (G : SimpleGraph V) (D : Finset V) : ℕ → Finset V
  | 0 => D
  | n+1 => inner G (depths G D n)
theorem depth_bounds (reg : ∀ x, (G.neighborSet x).ncard = 3) (D : Finset V) (n : ℕ) :
    depths G D n ⊆ D ∧ D.card ≤ (depths G D n).card + (2^n-1)*boundary G D ∧
    boundary G (depths G D n) ≤ 2^n*boundary G D ∧
    boundary G (depths G D n) + (depths G D n).card ≤ boundary G D + D.card := by
  induction n with
  | zero => simp [depths]
  | succ n ih =>
    obtain ⟨a,b,c,d⟩ := layer reg (depths G D n)
    obtain ⟨s,t,u,w⟩ := ih
    have e : 2^(n+1)-1 = 2^n-1+2^n := by
      have : 0 < (2:ℕ)^n := by positivity
      rw [pow_succ]; omega
    rw [depths,e,add_mul,pow_succ, mul_comm _ 2, mul_assoc 2 (2^n)]
    exact ⟨a.trans s,by omega,by omega,by omega⟩
end Grove
end

-- Prices
namespace Grove
def checkRange (l h d k b : ℕ) :=
  ∀ U C : ℕ, l ≤ U + (2^d-1)*b → U ≤ h → C ≤ 2^d*b → U+C ≤ h+b →
    ∃ v w : ℕ, 0 < U ∧ w < v ∧ v ≤ U ∧ C ≤ w ∧ U*(3*v-w) < total (3*(v-w)) (3*v-w) k
open SimpleGraph Finset
theorem interval {V : Type} [Fintype V] {G : SimpleGraph V} {D : Finset V}
    (col : G.Coloring (Fin 2)) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    {l h d k b : ℕ} (test : checkRange l h d k b)
    (lo : l ≤ D.card) (hi : D.card ≤ h) (cut : boundary G D ≤ b) :
    ∃ i ≤ 2*k, ringIn G (depths G D d) i := by
  obtain ⟨sub,low,c,s⟩ := depth_bounds reg D d
  obtain ⟨v,w,pos,den,vv,cc,strict⟩ := test _ _
    (lo.trans (low.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ cut) _)))
    ((card_le_card sub).trans hi) (c.trans (Nat.mul_le_mul_left _ cut)) (by omega)
  by_contra! no
  apply (not_le_of_gt strict)
  apply moore col reg pos den _ no
  rw [mul_comm _ v]
  exact Nat.mul_le_mul vv cc
end Grove

-- SelectCycle
noncomputable section
namespace Grove
open SimpleGraph Finset Classical
variable {V : Type} {G : SimpleGraph V} {D S T : Finset V} {m k : ℕ}
lemma ring_mono (sub : S ⊆ T) (r : ringIn G S m) : ringIn G T m := by
  obtain ⟨lo,f,mem,adj⟩ := r
  exact ⟨lo,f,fun i => sub (mem i),adj⟩
lemma evenRing (col : G.Coloring (Fin 2)) (r : ringIn G S m) : Even m := by
  obtain ⟨lo,f,_,e⟩ := r
  let a := (col (f ⟨0,by omega⟩)).val
  have step (i : ℕ) (hi : i < m) :
      ((col (f ⟨i,hi⟩)).val = a ↔ i%2 = 0) := by
    induction i with
    | zero => simp [a]
    | succ i ih =>
      have p := ih (by omega)
      have ne := col.valid (e ⟨i,by omega⟩ ⟨i+1,hi⟩ (.inl rfl))
      have l : a < 2 := (col _).isLt
      omega
  have p := step (m-1) (by omega)
  have ne := col.valid (e ⟨m-1,by omega⟩ ⟨0,by omega⟩ (.inr ⟨by simp;omega,rfl⟩))
  unfold a at p
  exact ⟨m/2,by omega⟩
variable [Fintype V]
end Grove
end

-- Locality
noncomputable section
namespace Grove
open SimpleGraph Finset Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {D S T : Finset V} {m k : ℕ}
def halo (G : SimpleGraph V) (S : Finset V) := S ∪ S.biUnion (nbr G univ)
lemma halo_sub (reg : ∀ x, (G.neighborSet x).ncard = 3) (sub : S ⊆ inner G T) :
    halo G S ⊆ T := by
  refine union_subset (sub.trans (layer reg T).1) (biUnion_subset.mpr ?_)
  intro x hx
  have eq : nbr G T x = nbr G univ x :=
    eq_of_subset_of_card_le (filter_subset_filter _ (subset_univ _))
      (by rw [degree reg,(mem_filter.mp (sub hx)).2])
  rw [← eq]
  exact filter_subset _ _
end Grove
end

-- Clean
namespace Grove
open SimpleGraph Classical Finset
variable {n m : ℕ} {G : SimpleGraph (Fin n)}
lemma halo_in {V : Type} [Fintype V] {H : SimpleGraph V} {S : Finset V} {x : V} (h : x ∈ S) :
    x ∈ halo H S := mem_union_left _ h
lemma halo_adj {V : Type} [Fintype V] {H : SimpleGraph V} {S : Finset V} {x y : V}
    (h : x ∈ S) (e : H.Adj x y) : y ∈ halo H S :=
  mem_union_right _ (mem_biUnion.mpr ⟨x,h,mem_filter.mpr ⟨mem_univ _,e⟩⟩)
lemma parts (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (x : Fin n) :
    (G.neighborSet x \ (S : Set (Fin n))).ncard +
    (G.neighborSet x ∩ (S : Set (Fin n))).ncard = (G.neighborSet x).ncard := by
  rw [← Set.ncard_union_eq Set.disjoint_sdiff_inter, Set.sdiff_union_inter]
lemma one_val [NeZero m] (lo : 3 ≤ m) : (1 : Fin m).val = 1 := by
  change 1 % m = 1
  exact Nat.mod_eq_of_lt (by omega)
lemma next [NeZero m] (lo : 3 ≤ m) (i : Fin m) :
    i.val + 1 = (i+1).val ∨ i.val + 1 = m ∧ (i+1).val = 0 := by
  rw [Fin.val_add,one_val lo]
  by_cases h : i.val + 1 < m
  · simp [Nat.mod_eq_of_lt h]
  · have eq : i.val + 1 = m := by omega
    simp [eq]
variable [NeZero m] {f : Fin m ↪ Fin n}
lemma close (cyc : ∀ i, G.Adj (f i) (f (i+1)))
    (minim : ∀ t, ringIn G (halo G (univ.image f)) t → m/2+3 ≤ t) (u : Fin m) (l : ℕ) (hl : 1 ≤ l) (le : l < m)
    (z : Fin n) (start : G.Adj z (f u)) (stop : G.Adj (f (u + ⟨l,le⟩)) z)
    (fresh : ∀ i : Fin m, i.val ≤ l → f (u+i) ≠ z) : m/2+3 ≤ l + 2 := by
  let g (i : Fin (l+2)) := if hi : i.val ≤ l then f (u+⟨i.val,by omega⟩) else z
  apply minim
  refine ⟨by omega,⟨g,?_⟩,?_,?_⟩
  · intro i j e
    unfold g at e
    split at e <;> split at e
    · exact Fin.ext (congrArg (@Fin.val m) (add_left_cancel (f.injective e)))
    · exact (fresh _ (by assumption) e).elim
    · exact (fresh _ (by assumption) e.symm).elim
    · exact Fin.ext (by omega)
  · intro i
    change g i ∈ _
    unfold g
    split
    · exact halo_in (mem_image_of_mem f (mem_univ _))
    · exact halo_adj (mem_image_of_mem f (mem_univ u)) start.symm
  · intro i j h
    change G.Adj (g i) (g j)
    unfold g
    split <;> split
    · have eq : (⟨j.val,by omega⟩ : Fin m) = (⟨i.val,by omega⟩ : Fin m) + 1 := by
        apply Fin.ext
        rw [Fin.val_add_one_of_lt' (by simp; omega)]
        simp; omega
      rw [eq,← add_assoc]
      exact cyc _
    · have eq : i.val = l := by omega
      simpa only [eq] using stop
    · have eq : j.val = 0 := by omega
      rw [show (⟨j.val, by omega⟩ : Fin m) = 0 from Fin.ext eq,add_zero]; exact start
    · omega
omit [NeZero m] in
lemma gaps (i j : Fin m) (ne : i ≠ j) : (j-i).val + (i-j).val = m := by
  have work (a b : Fin m) (h : a.val < b.val) : (b-a).val + (a-b).val = m := by
    rw [Fin.sub_val_of_le (show a ≤ b from h.le),Fin.val_sub,Nat.mod_eq_of_lt (by omega)]
    omega
  rcases lt_or_gt_of_ne ne with h|h
  · exact work i j h
  · rw [add_comm]; exact work j i h
lemma chord (lo : 3 ≤ m) (cyc : ∀ i, G.Adj (f i) (f (i+1)))
    (minim : ∀ t, ringIn G (halo G (univ.image f)) t → m/2+3 ≤ t) (i j : Fin m) (e : G.Adj (f i) (f j)) :
    f j = f (i+1) ∨ f j = f (i-1) := by
  have side (i j : Fin m) (e : G.Adj (f i) (f j)) :
      f j = f (i+1) ∨ m/2+3 ≤ (j-i).val+1 := by
    have ne : i ≠ j := fun eq => e.ne (congrArg f eq)
    have hz : (j-i).val ≠ 0 := fun h => ne (sub_eq_zero.mp (Fin.ext h)).symm
    have val := one_val lo
    by_cases h : (j-i).val = 1
    · exact Or.inl (congrArg f ((sub_eq_iff_eq_add').mp (Fin.ext (h.trans val.symm))))
    have le : (j-i).val-1 < m := by omega
    have eq : i + (⟨(j-i).val-1,le⟩ : Fin m) + 1 = j := by
      rw [add_assoc,show (⟨(j-i).val-1,le⟩ : Fin m) + 1 = j-i by
        apply Fin.ext
        rw [Fin.val_add_one_of_lt' (by simp; omega)]
        simp; omega,add_sub_cancel]
    have low := close cyc minim i _ (by omega) le (f j) e.symm
      (by simpa only [eq] using cyc (i + ⟨(j-i).val-1,le⟩)) (by
        intro r hr same
        have er : j-i = r := sub_eq_iff_eq_add'.mpr (f.injective same).symm
        have := congrArg Fin.val er
        omega)
    exact Or.inr (by omega)
  rcases side i j e with a|a
  · exact Or.inl a
  rcases side j i e.symm with b|b
  · exact Or.inr (congrArg f (eq_sub_iff_add_eq.mpr (f.injective b).symm))
  have := gaps i j (fun eq => e.ne (congrArg f eq))
  omega
lemma spokes (_lo : 5 ≤ m) (cyc : ∀ i, G.Adj (f i) (f (i+1)))
    (minim : ∀ t, ringIn G (halo G (univ.image f)) t → m/2+3 ≤ t) (i j : Fin m) {z : Fin n}
    (outside : ∀ r, f r ≠ z) (e : G.Adj z (f i)) (g : G.Adj z (f j)) : i = j := by
  by_contra ne
  have aux (a b : Fin m) (na : a ≠ b) (p : G.Adj z (f a)) (q : G.Adj z (f b)) :
      m/2+3 ≤ (b-a).val+2 := by
    have hz : (b-a).val ≠ 0 := fun h => na (sub_eq_zero.mp (Fin.ext h)).symm
    exact close cyc minim a _ (by omega) (b-a).isLt z p (by simpa using q.symm)
      (fun r _ => outside _)
  have := aux i j ne e g
  have := aux j i (Ne.symm ne) g e
  have := gaps i j ne
  omega
lemma clean {S : Finset (Fin n)} (lo : 5 ≤ m) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (cyc : ∀ i, G.Adj (f i) (f (i+1))) (minim : ∀ t, ringIn G (halo G (univ.image f)) t → m/2+3 ≤ t)
    (hs : S = Finset.univ.image f) :
    (∀ x ∈ S, (G.neighborSet x \ (S : Set (Fin n))).ncard = 1) ∧
    (∀ {x y z}, G.Adj x y → G.Adj x z →
      ¬ (x ∈ S ↔ y ∈ S) → ¬ (x ∈ S ↔ z ∈ S) → y = z) := by
  have mem (i : Fin m) : f i ∈ S := hs ▸ Finset.mem_image_of_mem f (Finset.mem_univ _)
  have out (x) (hx : x ∈ S) : (G.neighborSet x \ (S : Set (Fin n))).ncard = 1 := by
    rw [hs] at hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    have pair : G.neighborSet (f i) ∩ (S : Set (Fin n)) = {f (i+1),f (i-1)} := by
      ext y
      constructor
      · rintro ⟨e,hy⟩
        change y ∈ S at hy
        rw [hs] at hy
        obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
        exact chord (by omega) cyc minim i j e
      · rintro (rfl | h)
        · exact ⟨cyc i,mem _⟩
        obtain rfl : y = f (i-1) := h
        exact ⟨by simpa using (cyc (i-1)).symm,mem _⟩
    have ne : ∀ i : Fin m, i+1 ≠ i-1 := by
      intro i e
      have u : i+1+1 = i := eq_sub_iff_add_eq.mp e
      have t : (1 : Fin m)+1 = 0 := by
        rw [add_assoc] at u
        exact add_left_cancel (u.trans (add_zero _).symm)
      have v := congrArg Fin.val t
      rw [Fin.val_add_one_of_lt' (by have := one_val (m := m) (by omega); omega),
        one_val (by omega),Fin.val_zero] at v
      omega
    have p := parts G S (f i)
    rw [pair, Set.ncard_pair (f.injective.ne (ne i)), reg] at p
    omega
  refine ⟨out,?_⟩
  intro x y z e g ey ez
  by_cases hx : x ∈ S
  · exact (Set.ncard_le_one (Set.toFinite _)).mp (out x hx).le
      y ⟨e,fun hy => ey (iff_of_true hx hy)⟩ z ⟨g,fun hz => ez (iff_of_true hx hz)⟩
  have hy : y ∈ S := Classical.byContradiction fun h => ey (iff_of_false hx h)
  have hz : z ∈ S := Classical.byContradiction fun h => ez (iff_of_false hx h)
  rw [hs] at hy hz
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
  have eq := spokes lo cyc minim i j (z := x) (fun r eq => hx (eq ▸ mem r)) e g
  exact congrArg f eq
end Grove

-- Anchors
noncomputable section
namespace Grove
open SimpleGraph Finset Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {D S T : Finset V} {k : ℕ}
lemma halo_mono (G : SimpleGraph V) (sub : T ⊆ S) : halo G T ⊆ halo G S := by
  apply union_subset (sub.trans subset_union_left)
  apply biUnion_subset.mpr
  intro x hx y hy
  exact mem_union_right _ (mem_biUnion.mpr ⟨x,sub hx,hy⟩)
section Fixed
variable {n : ℕ} {H : SimpleGraph (Fin n)} {A B : Finset (Fin n)}
structure Anchored (H : SimpleGraph (Fin n)) (A : Finset (Fin n)) (k : ℕ) : Prop where
  size : A.card = 2*k
  ring : ∃ (_ : NeZero (2*k)) (f : Fin (2*k) ↪ Fin n), A = univ.image f ∧
    ∀ i, H.Adj (f i) (f (i+1))
  out : ∀ x ∈ A, (H.neighborSet x \ (A : Set (Fin n))).ncard = 1
  indep : ∀ {x y z}, H.Adj x y → H.Adj x z →
    ¬ (x ∈ A ↔ y ∈ A) → ¬ (x ∈ A ↔ z ∈ A) → y = z
theorem anchor (reg : ∀ x, (H.neighborSet x).ncard = 3)
    (lo : 5 ≤ 2*k) (r : ringIn H B (2*k))
    (near : ∀ i, ringIn H (halo H B) i → k+3 ≤ i) :
    ∃ A ⊆ B, Anchored H A k := by
  obtain ⟨l,f,mem,adj⟩ := r
  have nz : NeZero (2*k) := ⟨by omega⟩
  have cyc (i) := adj i (i+1) (next l i)
  have sub : univ.image f ⊆ B := image_subset_iff.mpr (fun i _ => mem i)
  have localMin (t : ℕ) (tr : ringIn H (halo H (univ.image f)) t) : 2*k/2+3 ≤ t := by
    have := near t (ring_mono (halo_mono H sub) tr)
    omega
  obtain ⟨out,ind⟩ := clean lo reg cyc localMin rfl
  refine ⟨_,sub,?_,⟨nz,f,rfl,cyc⟩,out,ind⟩
  rw [card_image_of_injective _ f.injective]
  simp
end Fixed
end Grove
end

-- RegionCut
noncomputable section
namespace Grove
open SimpleGraph Finset Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {D A T : Finset V}
def cross (G : SimpleGraph V) (A B : Finset V) := ∑ x ∈ A, (nbr G B x).card
omit [Fintype V] in
lemma swapCross (G : SimpleGraph V) (A B : Finset V) :
    cross G A B = cross G B A := by
  unfold cross nbr
  simp only [card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [adj_comm]
omit [Fintype V] in
lemma partsCross (G : SimpleGraph V) (A B D : Finset V) (dj : Disjoint A B) :
    cross G D (A ∪ B) = cross G D A + cross G D B := by
  unfold cross nbr
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [filter_union,card_union_of_disjoint
    (Disjoint.mono (filter_subset _ A) (filter_subset _ B) dj)]
theorem cut_identity (reg : ∀ x, (G.neighborSet x).ncard = 3) (sub : A ⊆ D) :
    boundary G A + boundary G (D \ A) = boundary G D + 2*cross G A (D \ A) := by
  let B := D \ A
  have dj : Disjoint A B := disjoint_sdiff_self_right
  have eq : A ∪ B = D := union_sdiff_of_subset sub
  have d : darts G D = darts G A + darts G B + 2*cross G A B := by
    rw [← eq]
    change cross G (A ∪ B) (A ∪ B) = cross G A A + cross G B B + 2*cross G A B
    rw [partsCross G A B _ dj,swapCross G _ A,swapCross G (A ∪ B) B,
      partsCross G A B A dj,partsCross G A B B dj,swapCross G B A]
    omega
  have := boundary_eq reg A
  have := boundary_eq reg B
  have := boundary_eq reg D
  have sz : A.card+B.card=D.card := by rw [← card_union_of_disjoint dj,eq]
  change boundary G A + boundary G B = boundary G D + 2*cross G A B
  omega
end Grove
end

-- Roots
noncomputable section
namespace Grove
open SimpleGraph Finset Classical
variable {n k d : ℕ} {G : SimpleGraph (Fin n)} {D S T : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i : Fin 2}
def roots (G : SimpleGraph (Fin n)) (col : G.Coloring (Fin 2)) (i : Fin 2)
    (S : Finset (Fin n)) := Sᶜ.filter fun v => col v = i ∧ ¬∀ w, G.Adj v w → w ∈ Sᶜ
lemma root_mem {v : Fin n} (h : v ∈ roots G col i S) :
    v ∉ S ∧ col v = i ∧ ∃ w ∈ S, G.Adj v w := by
  obtain ⟨a,b,c⟩ := mem_filter.mp h
  push Not at c
  obtain ⟨w,e,s⟩ := c
  exact ⟨mem_compl.mp a,b,w,by simpa using s,e⟩
lemma roots_in (reg : ∀ x, (G.neighborSet x).ncard = 3) (near : S ⊆ inner G D) :
    roots G col i S ⊆ D := by
  intro v hv
  obtain ⟨_,_,u,us,e⟩ := root_mem hv
  exact halo_sub reg near (halo_adj us e.symm)
end Grove
end

-- TrimEdges
noncomputable section
namespace Grove
open SimpleGraph Finset Classical
variable {n k d : ℕ} {G : SimpleGraph (Fin n)} {D S T R L K : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i : Fin 2}
lemma nb_union (G : SimpleGraph (Fin n)) (x : Fin n) (dj : Disjoint T R) :
    (nbr G (T ∪ R) x).card = (nbr G T x).card + (nbr G R x).card := by
  unfold nbr
  rw [filter_union,card_union_of_disjoint
    (Disjoint.mono (filter_subset _ T) (filter_subset _ R) dj)]
lemma splitCross (G : SimpleGraph (Fin n)) (L : Finset (Fin n)) (dj : Disjoint T R) :
    cross G L (T ∪ R) = cross G L T + cross G L R := by
  unfold cross
  simp_rw [nb_union G _ dj,sum_add_distrib]
lemma degreeSplit (reg : ∀ x, (G.neighborSet x).ncard = 3) (T : Finset (Fin n)) (x : Fin n) :
    (nbr G T x).card + (nbr G Tᶜ x).card = 3 := by
  rw [← nb_union G x disjoint_compl_right,union_compl,degree reg]
lemma outsideEdges (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) :
    boundary G T = cross G T Tᶜ := by
  exact sum_congr rfl fun x _ => congrArg card (by ext; simp [nbr,and_comm])
lemma crossSub (G : SimpleGraph (Fin n)) {X Y U V : Finset (Fin n)}
    (x : X ⊆ Y) (u : U ⊆ V) : cross G X U ≤ cross G Y V := by
  exact (sum_le_sum (s:=X) fun _ _ => card_le_card (filter_subset_filter _ u)).trans
    (sum_le_sum_of_subset x)
lemma rootFree (h : ∀ x ∈ R, col x = i) {x : Fin n} (hx : x ∈ R) :
    ∀ y, G.Adj x y → y ∉ R := fun y e hy => col.valid e ((h x hx).trans (h y hy).symm)
end Grove
end

-- Arc
noncomputable section
namespace Grove
open SimpleGraph Finset Classical
variable {V : Type} {G H : SimpleGraph V} {S T B : Finset V}
  {x y z : V} {m i j k : ℕ} {p q : List V}
lemma routeReach (a : p ∈ routes G T i x y) (endp : p.getLast? = some z)
    (lift : ∀ u ∈ p.toFinset, ∀ v ∈ p.toFinset, G.Adj u v → H.Adj u v) :
    H.Reachable y z := by
  induction i generalizing x y p with
  | zero =>
    rw [show p = [y] from mem_singleton.mp a] at endp
    obtain rfl : y = z := by simpa using endp
    exact .rfl
  | succ i ih =>
    obtain ⟨w,hw,t⟩ := mem_biUnion.mp a
    obtain ⟨r,hr,rfl⟩ := mem_image.mp t
    obtain ⟨u,rfl⟩ := starts hr
    have e := lift y (by simp) w (by simp) (mem_filter.mp (mem_erase.mp hw).2).2
    exact e.reachable.trans (ih hr endp (fun u hu v hv => lift u
      (by rw [List.toFinset_cons]; exact mem_insert_of_mem hu) v
      (by rw [List.toFinset_cons]; exact mem_insert_of_mem hv)))
variable [NeZero m] {f : Fin m ↪ V}
def arcSet (f : Fin m ↪ V) (a b : Fin m) :=
  univ.image (fun i : Fin ((b-a).val+1) => f (a + ⟨i.val,by omega⟩))
lemma arcReach (cyc : ∀ i, G.Adj (f i) (f (i+1))) (a b : Fin m)
    (lift : ∀ u ∈ arcSet f a b, ∀ v ∈ arcSet f a b, G.Adj u v → H.Adj u v) :
    H.Reachable (f a) (f b) := by
  have work (i : ℕ) (hi : i ≤ (b-a).val) : H.Reachable (f a) (f (a+⟨i,by omega⟩)) := by
    have mem (j : ℕ) (hj : j ≤ (b-a).val) : f (a+⟨j,by omega⟩) ∈ arcSet f a b :=
      mem_image.mpr ⟨⟨j,by omega⟩,mem_univ _,rfl⟩
    induction i with
    | zero =>
      rw [show (⟨0,by omega⟩ : Fin m) = 0 from rfl,add_zero]
    | succ i ih =>
      apply (ih (by omega) mem).trans
      apply Adj.reachable
      apply lift _ (mem i (by omega)) _ (mem _ hi)
      rw [show (⟨i+1,by omega⟩ : Fin m) = ⟨i,by omega⟩ + 1 by
        apply Fin.ext; rw [Fin.val_add_one_of_lt' (by simp; omega)],← add_assoc]
      exact cyc _
  simpa using work (b-a).val le_rfl
theorem arcCycle (cyc : ∀ i, G.Adj (f i) (f (i+1))) {a b : Fin m} (ne : a ≠ b)
    (dis : ∀ u, f u ∉ T) (ys : y ∈ T) (zs : z ∈ T)
    (e : G.Adj (f a) y) (g : G.Adj (f b) z)
    (hp : p ∈ routes G T i (f a) y) (hq : q ∈ routes G T j (f b) z)
    (eq : p.getLast? = q.getLast?) :
    ¬ (inside G (arcSet f a b ∪ (p.toFinset ∪ q.toFinset))).IsAcyclic := by
  let U := arcSet f a b ∪ (p.toFinset ∪ q.toFinset)
  let H := (inside G U).deleteEdges {s(f a,y)}
  have amem : f a ∈ arcSet f a b := by
    refine mem_image.mpr ⟨⟨0,by omega⟩,mem_univ _,?_⟩
    change f (a + 0) = _
    rw [add_zero]
  have bmem : f b ∈ arcSet f a b := by
    refine mem_image.mpr ⟨⟨(b-a).val,by omega⟩,mem_univ _,?_⟩
    change f (a + (b-a)) = _
    rw [add_sub_cancel]
  have ym : y ∈ p.toFinset := by obtain ⟨_,rfl⟩ := starts hp; simp
  have zm : z ∈ q.toFinset := by obtain ⟨_,rfl⟩ := starts hq; simp
  have lift {u v} (um : u ∈ U) (vm : v ∈ U) (h : G.Adj u v)
      (avoid : ¬ (u = f a ∧ v = y) ∧ ¬ (u = y ∧ v = f a)) : H.Adj u v := by
    refine deleteEdges_adj.mpr ⟨⟨h,um,vm⟩,?_⟩
    simpa [Sym2.eq_iff] using avoid
  have arc : H.Reachable (f a) (f b) := by
    apply arcReach cyc
    intro u hu v hv adj
    apply lift (mem_union_left _ hu) (mem_union_left _ hv) adj
    obtain ⟨w,_,rfl⟩ := mem_image.mp hu
    obtain ⟨r,_,rfl⟩ := mem_image.mp hv
    exact ⟨fun h => dis _ (h.2.symm ▸ ys),fun h => dis _ (h.1.symm ▸ ys)⟩
  have last : H.Adj (f b) z := lift (mem_union_left _ bmem)
    (mem_union_right _ (mem_union_right _ zm)) g
    ⟨fun h => ne (f.injective h.1).symm,fun h => dis b (h.1.symm ▸ ys)⟩
  have extLift (w : Finset V) (ws : w ⊆ T) (wu : w ⊆ U) :
      ∀ u ∈ w, ∀ v ∈ w, G.Adj u v → H.Adj u v :=
    fun u hu v hv adj => lift (wu hu) (wu hv) adj
      ⟨fun h => dis a (h.1 ▸ ws hu),fun h => dis a (h.2 ▸ ws hv)⟩
  obtain ⟨t,tend⟩ : ∃ t, p.getLast? = some t := by
    obtain ⟨w,rfl⟩ := starts hp
    exact ⟨_,List.getLast?_eq_getLast_of_ne_nil (by simp)⟩
  have l := routeReach hp tend (extLift _ (shape hp ys).2
    (subset_union_left.trans subset_union_right))
  have r := routeReach hq (eq.symm.trans tend) (extLift _ (shape hq zs).2
    (subset_union_right.trans subset_union_right))
  have spoke : (inside G U).Adj (f a) y :=
    ⟨e,mem_union_left _ amem,mem_union_right _ (mem_union_left _ ym)⟩
  intro ac
  exact isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp ac spoke)
    (arc.trans (last.reachable.trans (r.trans l.symm)))
theorem arcBound (cyc : ∀ i, G.Adj (f i) (f (i+1))) {a b : Fin m} (ne : a ≠ b)
    (dis : ∀ u, f u ∉ T) (ys : y ∈ T) (zs : z ∈ T)
    (e : G.Adj (f a) y) (g : G.Adj (f b) z)
    (hp : p ∈ routes G T i (f a) y) (hq : q ∈ routes G T j (f b) z)
    (eq : p.getLast? = q.getLast?) (forest : clear G S k)
    (sub : ∀ u, f u ∈ S) (ps : p.toFinset ⊆ S) (qs : q.toFinset ⊆ S) :
    2*k+2 ≤ (b-a).val+i+j+2 := by
  by_contra! h
  apply arcCycle cyc ne dis ys zs e g hp hq eq
  apply forest
  · apply union_subset _ (union_subset ps qs)
    exact image_subset_iff.mpr fun _ _ => sub _
  have u : (arcSet f a b).card ≤ (b-a).val+1 := by
    unfold arcSet
    exact card_image_le.trans (by simp)
  have both : (p.toFinset ∩ q.toFinset).Nonempty := by
    obtain ⟨w,rfl⟩ := starts hp
    obtain ⟨v,hv⟩ : ∃ v, (y::w).getLast? = some v :=
      ⟨_,List.getLast?_eq_getLast_of_ne_nil (by simp)⟩
    obtain ⟨_,e₁⟩ := List.getLast?_eq_some_iff.mp hv
    obtain ⟨_,e₂⟩ := List.getLast?_eq_some_iff.mp (eq.symm.trans hv)
    exact ⟨v,mem_inter.mpr ⟨by rw [e₁];simp,by rw [e₂];simp⟩⟩
  have := card_union_add_card_inter p.toFinset q.toFinset
  have := card_pos.mpr both
  have := List.toFinset_card_le p
  have := List.toFinset_card_le q
  have := (shape hp ys).1
  have := (shape hq zs).1
  exact (card_union_le _ _).trans (by omega)
end Grove
end

-- Collision
noncomputable section
namespace Grove
open SimpleGraph Finset Classical
variable {n k i j : ℕ} [NeZero (2*k)] {G : SimpleGraph (Fin n)}
    {D S T : Finset (Fin n)} {f : Fin (2*k) ↪ Fin n} {a b : Fin (2*k)}
    {y z : Fin n} {p q : List (Fin n)}
structure Meeting (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) (f : Fin (2*k) ↪ Fin n)
    (a b : Fin (2*k)) (y z : Fin n) (p q : List (Fin n)) (i j : ℕ) : Prop where
  cyc : ∀ r, G.Adj (f r) (f (r+1))
  diff : a ≠ b
  dis : ∀ r, f r ∉ T
  left : y ∈ T
  right : z ∈ T
  first : G.Adj (f a) y
  second : G.Adj (f b) z
  route₁ : p ∈ routes G T i (f a) y
  route₂ : q ∈ routes G T j (f b) z
  eq : p.getLast? = q.getLast?
variable (h : Meeting G T f a b y z p q i j)
include h
lemma Meeting.swap : Meeting G T f b a z y q p j i :=
  ⟨h.cyc,h.diff.symm,h.dis,h.right,h.left,h.second,h.first,h.route₂,h.route₁,h.eq.symm⟩
lemma Meeting.girth (col : G.Coloring (Fin 2)) {u : ℕ} (no : long G u) :
    2*u+2 ≤ (b-a).val+i+j+2 :=
  arcBound h.cyc h.diff h.dis h.left h.right h.first h.second h.route₁ h.route₂ h.eq
    (forest_of_no_ring col (no univ)) (fun _ => mem_univ _) (subset_univ _) (subset_univ _)
end Grove
end

-- Fare
namespace Grove
open SimpleGraph Finset Classical
variable {U : Type} [Fintype U] {h z k : ℕ}
lemma toBall {W : Type} {H : SimpleGraph W} {X : Finset W} {x y : W}
    {p : List W} {j r : ℕ} (a : p ∈ routes H X j x y) (le : j ≤ r) :
    p ∈ ball H X r x y := mem_biUnion.mpr ⟨j,mem_range.mpr (by omega),a⟩
variable {n : ℕ} [NeZero (2*k)] {G : SimpleGraph (Fin n)}
    {D S T : Finset (Fin n)} {f : Fin (2*k) ↪ Fin n} {col : G.Coloring (Fin 2)}
end Grove

-- Remove
noncomputable section
namespace Grove
open SimpleGraph Finset Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {X Y T L R K A : Finset (Fin n)} {v : Fin n}
lemma splitLeft (G : SimpleGraph (Fin n)) (Y : Finset (Fin n)) (dj : Disjoint X T) :
    cross G (X ∪ T) Y = cross G X Y + cross G T Y := sum_union dj
end Grove
end

-- HallCore
namespace Direct20
namespace FourCut
open SimpleGraph Classical
variable {n : ℕ} {S U V : Finset (Fin n)} {G D : SimpleGraph (Fin n)}
lemma internal (G : SimpleGraph (Fin n)) (S T : Finset (Fin n)) :
    (∑ x ∈ S, (G.neighborSet x ∩ (T : Set (Fin n))).ncard) =
      ∑ x ∈ S, ∑ y ∈ T, if G.Adj x y then 1 else 0 := by
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.card_filter, ← Set.ncard_coe_finset]
  congr 1
  ext y
  simp [and_comm]
lemma swap (G : SimpleGraph (Fin n)) (S T : Finset (Fin n)) :
    (∑ x ∈ S, (G.neighborSet x ∩ (T : Set (Fin n))).ncard) =
      ∑ y ∈ T, (G.neighborSet y ∩ (S : Set (Fin n))).ncard := by
  rw [internal, internal, Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    if_congr (G.adj_comm y x) rfl rfl
lemma flip_cut (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    (∑ x ∈ Sᶜ, (G.neighborSet x \ (↑(Sᶜ) : Set (Fin n))).ncard) =
      ∑ x ∈ S, (G.neighborSet x \ (S : Set (Fin n))).ncard := by
  have h := swap G Sᶜ S
  rw [Finset.coe_compl] at *
  simp only [Set.sdiff_eq, compl_compl]
  exact h
lemma parts (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (x : Fin n) :
    (G.neighborSet x \ (S : Set (Fin n))).ncard +
    (G.neighborSet x ∩ (S : Set (Fin n))).ncard = (G.neighborSet x).ncard := by
  rw [← Set.ncard_union_eq Set.disjoint_sdiff_inter, Set.sdiff_union_inter]
lemma partition_count (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (S U V : Finset (Fin n))
    (sub : ∀ x ∈ U, ∀ y, G.Adj x y → (y ∈ S ↔ y ∈ V)) :
    (∑ x ∈ U, (G.neighborSet x \ (S : Set (Fin n))).ncard) +
    (∑ x ∈ U, (G.neighborSet x ∩ (V : Set (Fin n))).ncard) = U.card * 3 := by
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ _x ∈ U, 3 := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have eq : G.neighborSet x ∩ (V : Set (Fin n)) =
          G.neighborSet x ∩ (S : Set (Fin n)) := by
        ext y
        exact and_congr_right fun e => (sub x hx y e).symm
      rw [eq]
      exact (parts G S x).trans (reg x)
    _ = _ := by simp
lemma split_count (D : SimpleGraph (Fin n)) (p q : Fin n → Prop)
    (adj : ∀ x ∈ U, ∀ y, D.Adj x y → y ∈ V)
    (sep : ∀ x ∈ U, ∀ y, D.Adj x y → (p x ↔ q y))
    (yes : ∀ X Y : Finset (Fin n), (∀ x ∈ X, x ∈ U ∧ p x) →
      (∀ x ∈ X, ∀ y, D.Adj x y → y ∈ Y) → X.card ≤ Y.card)
    (no : ∀ X Y : Finset (Fin n), (∀ x ∈ X, x ∈ U ∧ ¬ p x) →
      (∀ x ∈ X, ∀ y, D.Adj x y → y ∈ Y) → X.card ≤ Y.card) :
    U.card ≤ V.card := by
  rw [← Finset.card_filter_add_card_filter_not (s := U) p,
    ← Finset.card_filter_add_card_filter_not (s := V) q]
  apply Nat.add_le_add
  · apply yes _ _ (fun _ hx => Finset.mem_filter.mp hx)
    intro x hx y e
    obtain ⟨hu,hp⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨adj x hu y e,(sep x hu y e).mp hp⟩
  · apply no _ _ (fun _ hx => Finset.mem_filter.mp hx)
    intro x hx y e
    obtain ⟨hu,hp⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨adj x hu y e,mt (sep x hu y e).mpr hp⟩
lemma hall_shore (c : G.Coloring (Fin 2))
    (count : ∀ (i : Fin 2) (X Y : Finset (Fin n)),
      (∀ x ∈ X, c x = i) → X ⊆ S → (∀ x ∈ X, ∀ y, G.Adj x y → y ∈ S) →
      (∀ x ∈ X, ∀ y, G.Adj x y → (∀ z, G.Adj y z → z ∈ S) → y ∈ Y) →
      X.card ≤ Y.card)
    (sub : D ≤ G) (inside : U ⊆ S)
    (free : ∀ x ∈ U, ∀ y, G.Adj x y → y ∈ S)
    (keep : ∀ x ∈ U, ∀ y, G.Adj x y → (∀ z, G.Adj y z → z ∈ S) → D.Adj x y)
    (adj : ∀ x ∈ U, ∀ y, D.Adj x y → y ∈ V) :
    U.card ≤ V.card := by
  have work (i : Fin 2) (X Y : Finset (Fin n)) (xs : X ⊆ U)
      (one : ∀ x ∈ X, c x = i) (edges : ∀ x ∈ X, ∀ y, D.Adj x y → y ∈ Y) :
      X.card ≤ Y.card :=
    count i X Y one (xs.trans inside)
      (fun x hx => free x (xs hx))
      (fun x hx y e f => edges x hx y (keep x (xs hx) y e f))
  refine split_count D (fun x => c x = 0) (fun y => c y ≠ 0) adj ?_ ?_ ?_
  · intro x _ y e
    have := c.valid (sub e)
    omega
  · intro X Y hx
    exact work 0 X Y (fun _ h => (hx _ h).1) (fun _ h => (hx _ h).2)
  · intro X Y hx
    exact work 1 X Y (fun _ h => (hx _ h).1) (fun x h => by have := (hx x h).2; omega)
lemma extend_cut (bip : G.IsBipartite)
    (c : G.Coloring (Fin 2))
    (indep : ∀ {x y z}, G.Adj x y → G.Adj x z →
      ¬ (x ∈ S ↔ y ∈ S) → ¬ (x ∈ S ↔ z ∈ S) → y = z)
    (count : ∀ (S' : Finset (Fin n)), S' = S ∨ S' = Sᶜ → ∀ (i : Fin 2) (X Y : Finset (Fin n)),
      (∀ x ∈ X, c x = i) → X ⊆ S' → (∀ x ∈ X, ∀ y, G.Adj x y → y ∈ S') →
      (∀ x ∈ X, ∀ y, G.Adj x y → (∀ z, G.Adj y z → z ∈ S') → y ∈ Y) →
      X.card ≤ Y.card) :
    ∃ M : G.Subgraph, M.IsPerfectMatching ∧
      ∀ x y, G.Adj x y → ¬ (x ∈ S ↔ y ∈ S) → M.Adj x y := by
  obtain ⟨s,t,b⟩ := bip.exists_isBipartiteWith
  let free := fun x => ∀ y, G.Adj x y → (x ∈ S ↔ y ∈ S)
  let D : SimpleGraph (Fin n) :=
    { Adj := fun x y => G.Adj x y ∧ ((x ∈ S ↔ y ∈ S) → free x ∧ free y)
      symm := ⟨fun _ _ h => ⟨h.1.symm,fun eq => (h.2 eq.symm).symm⟩⟩
      loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  have le : D ≤ G := fun _ _ h => h.1
  have db : D.IsBipartiteWith s t := ⟨b.disjoint,fun _ _ e => b.mem_of_adj (le e)⟩
  have sep (x y) (e : D.Adj x y) : free x ↔ free y :=
    ⟨fun h => (e.2 (h y e.1)).2,fun h => (e.2 (h x e.1.symm).symm).1⟩
  have diff {x y} (e : G.Adj x y) (h : ¬ (x ∈ S ↔ y ∈ S)) : D.Adj x y :=
    ⟨e,fun ee => (h ee).elim⟩
  have hall (U V : Finset (Fin n)) (adj : ∀ x ∈ U, ∀ y, D.Adj x y → y ∈ V) :
      U.card ≤ V.card := by
    refine split_count D free free adj (fun x _ => sep x) ?_ ?_
    · intro X Y hX edges
      refine split_count D (· ∈ S) (· ∈ S) edges (fun x hx y e => (hX x hx).2 y e.1) ?_ ?_
      · intro A B ha edge
        have fr (x) (hx : x ∈ A) := (hX x (ha x hx).1).2
        refine hall_shore c (count S (.inl rfl)) le (fun x hx => (ha x hx).2)
          (fun x hx y e => (fr x hx y e).mp (ha x hx).2) ?_ edge
        intro x hx y e f
        exact ⟨e,fun eq => ⟨fr x hx,fun z g => iff_of_true (eq.mp (ha x hx).2) (f z g)⟩⟩
      · intro A B ha edge
        have fr (x) (hx : x ∈ A) := (hX x (ha x hx).1).2
        refine hall_shore c (count Sᶜ (.inr rfl)) le
          (fun x hx => Finset.mem_compl.mpr (ha x hx).2)
          (fun x hx y e => Finset.mem_compl.mpr (mt (fr x hx y e).mpr (ha x hx).2)) ?_ edge
        intro x hx y e f
        exact ⟨e,fun eq => ⟨fr x hx,fun z g =>
          iff_of_false (mt eq.mpr (ha x hx).2) (Finset.mem_compl.mp (f z g))⟩⟩
    · intro X Y hX edges
      have ex (x : X) : ∃ y, G.Adj x.val y ∧ ¬ (x.val ∈ S ↔ y ∈ S) := by
        have no : ¬ free x.val := (hX x.val x.property).2
        unfold free at no
        exact not_forall.mp no |>.imp fun _ h => Classical.not_imp.mp h
      choose f hf using ex
      let g : X → Y := fun x => ⟨f x,edges _ x.property _ (diff (hf x).1 (hf x).2)⟩
      apply Finset.card_le_card_of_injective (f := g)
      intro x y he
      have eq : f x = f y := congrArg Subtype.val he
      have hy := hf y
      rw [← eq] at hy
      exact Subtype.ext (indep (hf x).1.symm hy.1.symm
        (fun h => (hf x).2 h.symm) (fun h => hy.2 h.symm))
  obtain ⟨M,hm⟩ := exists_isPerfectMatching_of_forall_ncard_le db (by
    intro W
    have card (Z : Set (Fin n)) : Z.ncard = Z.toFinset.card := by
      rw [← Set.ncard_coe_finset, Set.coe_toFinset]
    rw [card W, card (⋃ x ∈ W, D.neighborSet x)]
    refine hall _ _ ?_
    intro x hx y e
    have mem (Z : Set (Fin n)) (hy : y ∈ Z) : y ∈ Z.toFinset := Set.mem_toFinset.mpr hy
    apply mem
    exact Set.mem_iUnion.mpr ⟨x,Set.mem_iUnion.mpr ⟨Set.mem_toFinset.mp hx,e⟩⟩)
  let P := G.toSubgraph M.spanningCoe (show M.spanningCoe ≤ G from fun _ _ e => le (M.adj_sub e))
  refine ⟨P, (Subgraph.IsPerfectMatching.toSubgraph_iff _).mpr hm, ?_⟩
  intro x y e h
  obtain ⟨z,f,_⟩ := Subgraph.isPerfectMatching_iff.mp hm x
  have g : D.Adj x z := M.adj_sub f
  have ne : ¬ (x ∈ S ↔ z ∈ S) := fun eq => h ((g.2 eq).1 y e)
  have := indep g.1 e ne h
  subst z
  exact f
end FourCut
namespace Force
open SimpleGraph Classical _root_.Direct20.FourCut
variable {n : ℕ} {S U V : Finset (Fin n)} {G : SimpleGraph (Fin n)}
lemma exterior_count (c : G.Coloring (Fin 2)) (i : Fin 2)
    (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (out : ∀ x ∈ S, (G.neighborSet x \ (S : Set (Fin n))).ncard = 1)
    (indep : ∀ {x y z}, G.Adj x y → G.Adj x z →
      ¬ (x ∈ S ↔ y ∈ S) → ¬ (x ∈ S ↔ z ∈ S) → y = z)
    :
    2 * (Sᶜ.filter (fun z => c z = i)).card + S.card = n ∧
    2 * (Sᶜ.filter (fun z => c z = i ∧ ∀ w, G.Adj z w → w ∈ Sᶜ)).card + 2 * S.card = n := by
  let T := Sᶜ
  let A := T.filter fun z => c z = i
  let B := T.filter fun z => ¬ c z = i
  let d := fun x => (G.neighborSet x \ (T : Set (Fin n))).ncard
  have ha := partition_count reg T A B (by
    intro x hx y e
    have eq : c x = i := (Finset.mem_filter.mp hx).2
    have ne : c y ≠ i := fun hy => c.valid e (eq.trans hy.symm)
    simp [B,ne])
  have hb := partition_count reg T B A (by
    intro x hx y e
    have ne : c x ≠ i := (Finset.mem_filter.mp hx).2
    have eq : c y = i := by have := c.valid e; omega
    simp [A,eq])
  rw [swap] at hb
  have tot : (∑ x ∈ A, d x) + (∑ x ∈ B, d x) = S.card := by
    rw [Finset.sum_filter_add_sum_filter_not]
    unfold d T
    rw [flip_cut,Finset.sum_congr rfl out]
    simp
  have balance (P : Finset (Fin n)) (k : ℕ)
      (const : ∀ x ∈ P, (G.neighborSet x \ (P : Set (Fin n))).ncard = k)
      (small : k < 3) : 2 * (P.filter (fun z => c z = i)).card = P.card := by
    let A := P.filter fun z => c z = i
    let B := P.filter fun z => ¬ c z = i
    have ha := partition_count reg P A B (by
      intro x hx y e
      have eq : c x = i := (Finset.mem_filter.mp hx).2
      have ne : c y ≠ i := fun hy => c.valid e (eq.trans hy.symm)
      simp [B,ne])
    have hb := partition_count reg P B A (by
      intro x hx y e
      have ne : c x ≠ i := (Finset.mem_filter.mp hx).2
      have eq : c y = i := by
        have := c.valid e
        omega
      simp [A,eq])
    rw [swap] at hb
    have cons (Q : Finset (Fin n)) (h : Q ⊆ P) :
        (∑ x ∈ Q, (G.neighborSet x \ (P : Set (Fin n))).ncard) = Q.card * k := by
      rw [Finset.sum_congr rfl (fun x hx => const x (h hx))]
      simp
    rw [cons _ (Finset.filter_subset _ P)] at ha hb
    have split : A.card + B.card = P.card := Finset.card_filter_add_card_filter_not ..
    unfold A B at ha hb split
    interval_cases k <;> omega
  have inside := balance S 1 out (by decide)
  have both := balance Finset.univ 0 (fun x _ => by simp) (by decide)
  have together : (S.filter (fun z => c z = i)).card + A.card =
      (Finset.univ.filter (fun z => c z = i)).card := by
    unfold A T
    rw [← Finset.card_union_of_disjoint
      (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) disjoint_compl_right),
      ← Finset.filter_union,Finset.union_compl]
  rw [Finset.card_univ,Fintype.card_fin] at both
  have ct : A.card + B.card + S.card = n := by
    rw [Finset.card_filter_add_card_filter_not,Finset.card_compl,Fintype.card_fin]
    have := Finset.card_le_univ S
    rw [Fintype.card_fin] at this
    omega
  let free := fun x => ∀ y, G.Adj x y → y ∈ T
  have part := Finset.card_filter_add_card_filter_not (s := A) free
  have eq : (A.filter (fun x => ¬free x)).card = ∑ x ∈ A, d x := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun x hx => ?_
    have xt : x ∈ T := (Finset.mem_filter.mp hx).1
    split
    next h =>
      have atMost : d x ≤ 1 := by
        refine (Set.ncard_le_one (Set.toFinite _)).mpr ?_
        rintro a ⟨xa,na⟩ b ⟨xb,nb⟩
        exact indep xa xb (fun e => na (Finset.mem_compl.mpr (mt e.mpr (Finset.mem_compl.mp xt))))
          (fun e => nb (Finset.mem_compl.mpr (mt e.mpr (Finset.mem_compl.mp xt))))
      unfold free at h
      push Not at h
      obtain ⟨w,e,hw⟩ := h
      exact Nat.le_antisymm (Nat.one_le_iff_ne_zero.mpr (Set.ncard_ne_zero_of_mem ⟨e,hw⟩)) atMost
    next h =>
      have sub : G.neighborSet x ⊆ (T : Set (Fin n)) := not_not.mp h
      unfold d
      rw [Set.sdiff_eq_empty.mpr sub, Set.ncard_empty]
  change 2 * A.card + S.card = n ∧ 2 * (T.filter (fun z => c z = i ∧ free z)).card + 2 * S.card = n
  rw [← Finset.filter_filter]
  change 2 * A.card + S.card = n ∧ 2 * (A.filter free).card + 2 * S.card = n
  unfold d at *
  omega
end Force
namespace Force
open SimpleGraph Classical _root_.Direct20.FourCut
variable {n : ℕ} {S X Z : Finset (Fin n)} {G : SimpleGraph (Fin n)}
def Away (G : SimpleGraph (Fin n)) (c : G.Coloring (Fin 2)) (i : Fin 2)
    (S X : Finset (Fin n)) :=
  ∀ x ∈ X, x ∈ Sᶜ ∧ c x = i ∧ ∀ y, G.Adj x y → y ∈ Sᶜ
def Blocked (G : SimpleGraph (Fin n)) (c : G.Coloring (Fin 2)) (S : Finset (Fin n)) :=
  ∃ (i j : Fin 2) (X Z : Finset (Fin n)), i ≠ j ∧
    Away G c i S X ∧ Away G c j S Z ∧ X.Nonempty ∧ Z.Nonempty ∧
    (∀ x ∈ X, ∀ z ∈ Z, ¬ G.Adj x z) ∧ n < 2 * (S.card + X.card + Z.card)
lemma extend (c : G.Coloring (Fin 2)) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (no : ¬ Blocked G c S)
    (out : ∀ x ∈ S, (G.neighborSet x \ (S : Set (Fin n))).ncard = 1)
    (indep : ∀ {x y z}, G.Adj x y → G.Adj x z →
      ¬ (x ∈ S ↔ y ∈ S) → ¬ (x ∈ S ↔ z ∈ S) → y = z) :
    ∃ M : G.Subgraph, M.IsPerfectMatching ∧
      ∀ x y, G.Adj x y → ¬ (x ∈ S ↔ y ∈ S) → M.Adj x y := by
  have counts (i) := exterior_count c i reg out indep
  refine extend_cut ⟨c⟩ c indep ?_
  rintro T (rfl | rfl) i X Y one sub free keep
  · by_cases h : X.Nonempty
    · obtain ⟨x,hx⟩ := h
      have inc : G.neighborSet x ⊆ (T : Set (Fin n)) := fun y e => free x hx y e
      have p := out x (sub hx)
      rw [Set.sdiff_eq_empty.mpr inc,Set.ncard_empty] at p
      omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp h]
  · by_contra! fail
    obtain ⟨j,hj⟩ := exists_ne i
    let R := fun k => Sᶜ.filter (fun z => c z = k ∧ ∀ w, G.Adj z w → w ∈ Sᶜ)
    have bal (k) : 2 * (R k).card + 2 * S.card = n := (counts k).2
    have xi : X ⊆ R i := fun x hx => Finset.mem_filter.mpr ⟨sub hx,one x hx,free x hx⟩
    let Z := R j \ Y
    have low : (R j).card ≤ Z.card + Y.card := by
      have inc : R j ⊆ Z ∪ Y := by
        intro z hz
        by_cases h : z ∈ Y
        · exact Finset.mem_union_right _ h
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hz,h⟩)
      exact (Finset.card_le_card inc).trans (Finset.card_union_le _ _)
    have high := Finset.card_le_card xi
    have := bal i
    have := bal j
    have prop (z) (hz : z ∈ Z) := Finset.mem_filter.mp (Finset.mem_sdiff.mp hz).1
    have rest (z) (hz : z ∈ Z) : ∀ w, G.Adj z w → w ∈ Sᶜ := (prop z hz).2.2
    have anti (x) (hx : x ∈ X) (z) (hz : z ∈ Z) : ¬ G.Adj x z :=
      fun e => (Finset.mem_sdiff.mp hz).2 (keep x hx z e (rest z hz))
    apply no
    exact ⟨i,j,X,Z,hj.symm,fun x hx => ⟨sub hx,one x hx,free x hx⟩,prop,
      Finset.card_pos.mp (by omega),Finset.card_pos.mp (by omega),anti,by omega⟩
lemma surround (c : G.Coloring (Fin 2)) {i j : Fin 2}
    (ij : i ≠ j) (one : Away G c i S X) (other : Away G c j S Z)
    (anti : ∀ x ∈ X, ∀ z ∈ Z, ¬ G.Adj x z) :
    ∃ Y : Finset (Fin n), Y.card + Z.card = (Sᶜ.filter fun v => c v = j).card ∧
      (∀ y ∈ Y, y ∈ Sᶜ ∧ c y = j ∧ y ∉ Z) ∧
      (∀ x ∈ X, ∀ y, G.Adj x y → y ∈ Y) := by
  let T := Sᶜ.filter fun v => c v = j
  have sub : Z ⊆ T := fun z hz => Finset.mem_filter.mpr ⟨(other z hz).1,(other z hz).2.1⟩
  refine ⟨T \ Z, Finset.card_sdiff_add_card_eq_card sub,?_,?_⟩
  · intro y hy
    obtain ⟨m,e⟩ := Finset.mem_sdiff.mp hy
    exact ⟨(Finset.mem_filter.mp m).1,(Finset.mem_filter.mp m).2,e⟩
  · intro x hx y e
    have := c.valid e
    have := (one x hx).2.1
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
      ⟨(one x hx).2.2 y e,by omega⟩,fun h => anti x hx y h e⟩
end Force
namespace Force
open SimpleGraph Classical _root_.Direct20.FourCut
variable {n : ℕ} {S X Y Z W : Finset (Fin n)} {G : SimpleGraph (Fin n)}
noncomputable def cut (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :=
  ∑ x ∈ S, (G.neighborSet x \ (S : Set (Fin n))).ncard
structure Shore (G : SimpleGraph (Fin n)) (c : G.Coloring (Fin 2))
    (i j : Fin 2) (S X Y : Finset (Fin n)) (d : ℕ) : Prop where
  away : Away G c i S X
  non : X.Nonempty
  other : ∀ y ∈ Y, y ∈ Sᶜ ∧ c y = j
  all : ∀ x ∈ X, ∀ y, G.Adj x y → y ∈ Y
  card : Y.card = X.card + d
  edges : cut G (X ∪ Y) = 3*d
def Division (G : SimpleGraph (Fin n)) (c : G.Coloring (Fin 2)) (S : Finset (Fin n)) :=
  ∃ (i j : Fin 2) (X Y Z W : Finset (Fin n)) (d : ℕ), i ≠ j ∧
    Shore G c i j S X Y d ∧ Shore G c j i S Z W d ∧
    Disjoint (X ∪ Y) (Z ∪ W) ∧ (X ∪ Y) ∪ (Z ∪ W) = Sᶜ ∧
    2 ≤ d ∧ 2*d < S.card ∧ S.card ≤ 6*d ∧
    n = S.card + 2*(X.card + Z.card + d)
lemma count_edges (c : G.Coloring (Fin 2)) (i : Fin 2)
    (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (one : ∀ x ∈ X, c x = i) (other : ∀ y ∈ Y, c y ≠ i)
    (all : ∀ x ∈ X, ∀ y, G.Adj x y → y ∈ Y) :
    cut G (X ∪ Y) + 3*X.card = 3*Y.card := by
  have dj := Finset.disjoint_left.mpr
    (show ∀ ⦃x⦄, x ∈ X → x ∈ Y → False from fun x h k => other x k (one x h))
  have a := partition_count reg (X ∪ Y) X Y (by
    intro x hx y e
    exact iff_of_true (Finset.mem_union_right _ (all x hx y e)) (all x hx y e))
  have b := partition_count reg (X ∪ Y) Y X (by
    intro x hx y e
    have ne : y ∉ Y := by
      intro hy
      have := other x hx
      have := other y hy
      have := c.valid e
      omega
    simp [ne])
  rw [swap] at b
  have z : (∑ x ∈ X, (G.neighborSet x \ (↑(X ∪ Y) : Set (Fin n))).ncard) = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    have h : G.neighborSet x ⊆ (↑(X ∪ Y) : Set (Fin n)) :=
      fun y e => Finset.mem_union_right _ (all x hx y e)
    rw [Set.sdiff_eq_empty.mpr h, Set.ncard_empty]
  unfold cut
  rw [Finset.sum_union dj]
  omega
lemma sum_cuts (G : SimpleGraph (Fin n)) (X Y : Finset (Fin n)) (dj : Disjoint X Y) :
    cut G (X ∪ Y) ≤ cut G X + cut G Y := by
  unfold cut
  rw [Finset.sum_union dj]
  apply Nat.add_le_add
  · exact Finset.sum_le_sum fun _ _ => Set.ncard_le_ncard
      (Set.sdiff_subset_sdiff_right (Finset.coe_subset.mpr Finset.subset_union_left))
  · exact Finset.sum_le_sum fun _ _ => Set.ncard_le_ncard
      (Set.sdiff_subset_sdiff_right (Finset.coe_subset.mpr Finset.subset_union_right))
lemma divide (c : G.Coloring (Fin 2)) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (block : Blocked G c S) (lo : 7 ≤ S.card)
    (out : ∀ x ∈ S, (G.neighborSet x \ (S : Set (Fin n))).ncard = 1)
    (indep : ∀ {x y z}, G.Adj x y → G.Adj x z →
      ¬ (x ∈ S ↔ y ∈ S) → ¬ (x ∈ S ↔ z ∈ S) → y = z) : Division G c S := by
  obtain ⟨i,j,X,Z,ij,hx,hz,nx,nz,anti,lt⟩ := block
  obtain ⟨Y,ys,hy,xy⟩ := surround c ij hx hz anti
  obtain ⟨W,ws,hw,zw⟩ := surround c ij.symm hz hx (fun z k x h e => anti x h z k e.symm)
  have xc (x) (h : x ∈ X) := (hx x h).2.1
  have zc (z) (h : z ∈ Z) := (hz z h).2.1
  have yc (y) (h : y ∈ Y) : c y ≠ i := fun e => ij (e.symm.trans (hy y h).2.1)
  have wc (w) (h : w ∈ W) : c w ≠ j := fun e => ij ((hw w h).2.1.symm.trans e)
  have off : X ∪ Y ⊆ Sᶜ := Finset.union_subset
    (fun x h => (hx _ h).1) (fun y h => (hy _ h).1)
  have bi := (exterior_count c i reg out indep).1
  have bj := (exterior_count c j reg out indep).1
  have lx := count_edges c i reg xc yc xy
  have lz := count_edges c j reg zc wc zw
  have dj : Disjoint (X ∪ Y) (Z ∪ W) := by
    refine Finset.disjoint_left.mpr ?_
    intro v h k
    rcases Finset.mem_union.mp h with a|a <;> rcases Finset.mem_union.mp k with b|b
    · exact ij ((xc v a).symm.trans (zc v b))
    · exact (hw v b).2.2 a
    · exact (hy v a).2.2 b
    · exact wc v b (hy v a).2.1
  have eq : X ∪ Y ∪ (Z ∪ W) = Sᶜ := by
    apply Finset.eq_of_subset_of_card_le (Finset.union_subset off (Finset.union_subset
      (fun z h => (hz _ h).1) (fun w h => (hw _ h).1)))
    rw [Finset.card_union_of_disjoint dj,
      Finset.card_union_of_disjoint (show Disjoint X Y from
        Finset.disjoint_left.mpr fun _ a b => yc _ b (xc _ a)),
      Finset.card_union_of_disjoint (show Disjoint Z W from
        Finset.disjoint_left.mpr fun _ a b => wc _ b (zc _ a)),
      Finset.card_compl,Fintype.card_fin]
    omega
  have le := sum_cuts G _ _ dj
  rw [eq,show cut G Sᶜ = S.card from by
    unfold cut
    rw [flip_cut,Finset.sum_congr rfl out]
    simp] at le
  refine ⟨i,j,X,Y,Z,W,Y.card-X.card,ij,⟨hx,nx,fun y h => ⟨(hy y h).1,(hy y h).2.1⟩,
    xy,by omega,by omega⟩,⟨hz,nz,fun w h => ⟨(hw w h).1,(hw w h).2.1⟩,
    zw,by omega,by omega⟩,dj,eq,by omega,by omega,by omega,by omega⟩
end Force
end Direct20

-- General
noncomputable section
namespace Direct20
open SimpleGraph Finset Classical Grove
variable {n k d : ℕ} {G : SimpleGraph (Fin n)} {D S T X Y Z W : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i j : Fin 2}
lemma rootCount (col : G.Coloring (Fin 2)) (i : Fin 2)
    (reg : ∀ x, (G.neighborSet x).ncard = 3) (a : Anchored G S k) :
    (roots G col i S).card = k := by
  obtain ⟨b,e⟩ := Force.exterior_count col i reg a.out a.indep
  let L := Sᶜ.filter fun v => col v = i
  let free := fun v => ∀ w, G.Adj v w → w ∈ Sᶜ
  have eq : (L.filter free).card + (roots G col i S).card = L.card := by
    have := card_filter_add_card_filter_not (s:=L) free
    simpa only [roots,L,free,filter_filter] using this
  unfold L free at eq
  rw [filter_filter] at eq
  have := a.size
  omega
open Classical in
lemma delete_matching_regular {n d : ℕ}
    {H : SimpleGraph (Fin n)} (M : H.Subgraph) (hM : M.IsPerfectMatching)
    (hreg : ∀ v, (H.neighborSet v).ncard = d) :
    let H' : SimpleGraph (Fin n) :=
      { Adj := fun u v => H.Adj u v ∧ ¬ M.Adj u v
        symm := ⟨fun _ _ h => ⟨h.1.symm, fun hm => h.2 hm.symm⟩⟩
        loopless := ⟨fun _ h => H.loopless.irrefl _ h.1⟩ }
    H' ≤ H ∧ (∀ v, (H'.neighborSet v).ncard = d - 1) ∧ (∀ u v, ¬ (M.Adj u v ∧ H'.Adj u v)) := by
  intro H'
  refine ⟨fun _ _ h => h.1, ?_, fun _ _ ⟨hm, hh⟩ => hh.2 hm⟩
  intro v
  rw [SimpleGraph.Subgraph.isPerfectMatching_iff] at hM
  obtain ⟨w, hvw, hw_uniq⟩ := hM v
  have hw_mem : w ∈ H.neighborSet v := M.adj_sub hvw
  have hset : H'.neighborSet v = H.neighborSet v \ {w} := by
    ext z
    simp only [SimpleGraph.mem_neighborSet, Set.mem_sdiff, Set.mem_singleton_iff, H']
    constructor
    · rintro ⟨hz1, hz2⟩
      exact ⟨hz1, fun hzw => hz2 (hzw ▸ hvw)⟩
    · rintro ⟨hz1, hzw⟩
      exact ⟨hz1, fun hm => hzw (hw_uniq z hm)⟩
  rw [hset, Set.ncard_sdiff_singleton_of_mem hw_mem, hreg v]
end Direct20
end

-- Sides
noncomputable section
namespace Canopy
open SimpleGraph Finset Classical Grove Direct20
variable {n k d : ℕ} {G : SimpleGraph (Fin n)} {D S T X Y Z W R : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i j : Fin 2}
structure Shore (G : SimpleGraph (Fin n)) (col : G.Coloring (Fin 2))
    (D S T : Finset (Fin n)) (i : Fin 2) (k d : ℕ) : Prop where
  surplus : 2 ≤ d ∧ d < k
  edge : boundary G T = 3*d
  off : Disjoint T S
  closed : ∀ v ∈ T, col v ≠ i → ∀ w, G.Adj v w → w ∈ T
  number : (roots G col i S).card = k
  contains : roots G col i S ⊆ T
  half : 2*(D ∩ T).card ≤ D.card
lemma toShore (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (a : Anchored G S k) (ne : i ≠ j)
    (s : Force.Shore G col i j S X Y d) (t : Force.Shore G col j i S Z W d)
    (all : (X ∪ Y) ∪ (Z ∪ W) = Sᶜ) (sur : 2 ≤ d ∧ d < k)
    (half : 2*(D ∩ (X ∪ Y)).card ≤ D.card) : Shore G col D S (X ∪ Y) j k d := by
  refine ⟨sur,?_,?_,?_,rootCount col j reg a,?_,half⟩
  · rw [← s.edges]
    unfold boundary Force.cut
    apply sum_congr rfl
    intro x _
    rw [← Set.ncard_coe_finset]
    congr 1
    ext y
    simp [nbr]
  · apply Finset.disjoint_left.mpr
    intro v hv m
    rcases mem_union.mp hv with u|u
    · exact mem_compl.mp (s.away v u).1 m
    · exact mem_compl.mp (s.other v u).1 m
  · intro v hv h w e
    rcases mem_union.mp hv with u|u
    · exact mem_union_right _ (s.all v u w e)
    · exact (h (s.other v u).2).elim
  · intro v hv
    obtain ⟨off,color,w,ws,e⟩ := root_mem hv
    have m := mem_compl.mpr off
    rw [← all] at m
    rcases mem_union.mp m with u|u
    · exact u
    rcases mem_union.mp u with h|h
    · exact (mem_compl.mp ((t.away v h).2.2 w e) ws).elim
    · exact (ne ((t.other v h).2.symm.trans color)).elim
end Canopy
end

-- Result18
noncomputable section
namespace Canopy
open SimpleGraph Finset Classical Grove Direct20
variable {n k d : ℕ} {G : SimpleGraph (Fin n)} {D S T : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i : Fin 2}
def SplitFactor (G : SimpleGraph (Fin n)) :=
  (∃ F : SimpleGraph (Fin n), F ≤ G ∧ (∀ x, (F.neighborSet x).ncard = 2) ∧ ¬ F.Connected) ∨
    ∃ W : Finset (Fin n), 165 ≤ W.card ∧ boundary G W ≤ 42 ∧ ∀ m ≤ 14, ¬ ringIn G W m
end Canopy
end

-- Partners
noncomputable section
namespace Canopy
open SimpleGraph Finset Classical Grove
variable {n k : ℕ} [NeZero (2*k)] {G : SimpleGraph (Fin n)}
    {R S T : Finset (Fin n)} {col : G.Coloring (Fin 2)} {i : Fin 2}
    {f : Fin (2*k) ↪ Fin n} {p q : List (Fin n)} {u v w x : Fin n}
    [Nonempty (Fin n)]
section
variable {V : Type} {G : SimpleGraph V} {T : Finset V} {u v x : V} {p : List V}
lemma prepend {j : ℕ} (a : G.Adj u v) (t : v ∈ T) (ne : v ≠ x)
    (member : p ∈ routes G T j u v) : u::p ∈ routes G T (j+1) x u :=
  mem_biUnion.mpr ⟨v,mem_erase.mpr ⟨ne,mem_filter.mpr ⟨t,a⟩⟩,mem_image.mpr ⟨p,member,rfl⟩⟩
end
end Canopy
end

-- Jump18
namespace Canopy
open Grove Finset
variable {c f t a b u v w l h j U C : ℕ}
def series (a b : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => series a b n + term a b n
lemma seriesSum (a b n : ℕ) : series a b n = ∑ i ∈ range n, term a b i := by
  induction n with
  | zero => simp [series]
  | succ n ih => rw [series,ih,sum_range_succ]
def jumps (j cap budget h : ℕ) : ℕ → List ℕ → Bool
  | v, [] => decide (h < v)
  | v, u::r =>
    let w := min cap (budget-v)
    decide (w < v) &&
    decide ((u-1)*(3*v-w) < 2*series (3*(v-w)) (3*v-w) (j+1)) &&
    jumps j cap budget h u r
lemma jumps.sound {cap budget : ℕ} {r : List ℕ} (ok : jumps j cap budget h v r = true)
    (lo : v ≤ U) (cut : C ≤ cap) (all : C+U ≤ budget)
    (dens : ∀ v w : ℕ, w < v → v ≤ U → C ≤ w →
      total (3*(v-w)) (3*v-w) j ≤ U*(3*v-w)) : h < U := by
  induction r generalizing v with
  | nil => simp only [jumps,decide_eq_true_eq] at ok;omega
  | cons u r ih =>
    simp only [jumps,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨den,step⟩,next⟩ := ok
    apply ih next
    have m := dens _ _ den lo (by omega)
    rw [seriesSum] at step
    unfold total at m
    by_contra! h
    exact (not_le_of_gt step) (m.trans (Nat.mul_le_mul_right _ (by omega)))
end Canopy

-- Transfer16
noncomputable section
namespace Alpine
open SimpleGraph Finset Classical Grove
variable {n : ℕ} {G : SimpleGraph (Fin n)} {A D U V : Finset (Fin n)}
lemma splitCut (reg : ∀ v, (G.neighborSet v).ncard = 3) (sub : A ⊆ D) :
    boundary G A + boundary G (D \ A) = boundary G D + 2*cross G A (D \ A) := by
  have h := cut_identity reg sub
  have de : (fun a b : Fin n => Classical.propDecidable (a = b)) = instDecidableEqFin n :=
    Subsingleton.elim _ _
  rw [de] at h
  exact h
lemma cutSubmod (reg : ∀ v, (G.neighborSet v).ncard = 3) (U V : Finset (Fin n)) :
    boundary G (U ∩ V) + boundary G (U ∪ V) ≤ boundary G U + boundary G V := by
  have l := splitCut reg (show U ∩ V ⊆ U from inter_subset_left)
  have r := splitCut reg (show V ⊆ U ∪ V from subset_union_right)
  have a : U \ (U ∩ V) = U \ V := by ext; simp
  have b : (U ∪ V) \ V = U \ V := by ext; simp;tauto
  rw [a] at l
  rw [b] at r
  have := crossSub G (show U ∩ V ⊆ V from inter_subset_right) (Subset.refl (U \ V))
  omega
end Alpine
end

-- UpperCore16
noncomputable section
namespace Alpine
open SimpleGraph Finset Classical Grove
variable {n m k l h b d : ℕ} {G : SimpleGraph (Fin n)} {D : Finset (Fin n)}
    {col : G.Coloring (Fin 2)}
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 3000 in
lemma checkedRange16 (pos : (2^d-1)*b < l) {seq : List ℕ}
    (chain : Canopy.jumps k (2^d*b) (h+b) h (l-(2^d-1)*b) seq = true) :
    checkRange l h d k b := by
  intro v c low hi cut both
  by_contra! deny
  apply hi.not_gt
  apply Canopy.jumps.sound (C:=c) chain (by omega) cut (by omega)
  intro x y den small cap
  exact deny x y (by omega) den small cap
end Alpine
end

-- Delete8
noncomputable section
namespace Alpine
open SimpleGraph Finset Classical Grove Canopy
variable {n : ℕ} {G : SimpleGraph (Fin n)} {A D U : Finset (Fin n)}
    {col : G.Coloring (Fin 2)}
theorem independentExits (reg : ∀ v, (G.neighborSet v).ncard = 3) {x y : Fin n}
    (hx : x ∈ D) (hy : y ∈ D) (edge : G.Adj x y)
    (strict : cross G {x,y} Dᶜ < cross G {x,y} (D \ {x,y}))
    (out : 0 < (nbr G Dᶜ x).card) : (nbr G Dᶜ y).card = 0 := by
  have sub : ({x,y} : Finset (Fin n)) ⊆ D := insert_subset hx (singleton_subset_iff.mpr hy)
  have all := splitCross G {x,y} (T:=D) (R:=Dᶜ) disjoint_compl_right
  rw [union_compl] at all
  have part := splitCross G {x,y} (T:={x,y}) (R:=D \ {x,y}) disjoint_sdiff_self_right
  rw [union_sdiff_of_subset sub] at part
  have l : 0 < (nbr G {x,y} x).card := card_pos.mpr ⟨y,mem_filter.mpr ⟨by simp,edge⟩⟩
  have r : 0 < (nbr G {x,y} y).card := card_pos.mpr ⟨x,mem_filter.mpr ⟨by simp,edge.symm⟩⟩
  simp [cross,edge.ne,degree reg] at strict part all
  omega
end Alpine
end

-- AddCycle16
noncomputable section
namespace Alpine
open SimpleGraph Finset Classical Grove Canopy
variable {n k d : ℕ} {G : SimpleGraph (Fin n)} {D S T R L A B : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i : Fin 2}
lemma joinCut16 (reg : ∀ x, (G.neighborSet x).ncard = 3) (off : Disjoint A B) :
    boundary G (A ∪ B) + 2*cross G A B = boundary G A + boundary G B := by
  have h := splitCut reg (show A ⊆ A ∪ B from subset_union_left)
  have e : (A ∪ B) \ A = B := by
    ext x
    have f (m : x ∈ A) : x ∉ B := Finset.disjoint_left.mp off m
    simp;tauto
  rw [e] at h
  exact h.symm
lemma rootCut16 (sub : R ⊆ roots G col i S) : R.card ≤ cross G R S := by
  have e : (∑ _x ∈ R, (1:ℕ)) = R.card := by simp
  rw [← e]
  apply sum_le_sum
  intro x hx
  obtain ⟨_,_,u,m,edge⟩ := root_mem (sub hx)
  exact card_pos.mpr ⟨u,mem_filter.mpr ⟨m,edge⟩⟩
lemma anchorCut16 (anc : Anchored G S k) : boundary G S = 2*k := by
  rw [outsideEdges,cross]
  have e (x) (hx : x ∈ S) : (nbr G Sᶜ x).card = 1 := by
    rw [← Set.ncard_coe_finset]
    have a : (↑(nbr G Sᶜ x) : Set (Fin n)) = G.neighborSet x \ (S : Set (Fin n)) := by
      ext; simp [nbr,and_comm]
    rw [a,anc.out x hx]
  rw [sum_const_nat e,mul_one,anc.size]
end Alpine
end

-- Linked
noncomputable section
namespace Fourteen
open Finset SimpleGraph Classical Grove Alpine
variable {n p lo : ℕ} {G : SimpleGraph (Fin n)} {D X A Y Z : Finset (Fin n)}
def Linked (G : SimpleGraph (Fin n)) (D : Finset (Fin n)) :=
  ∀ Y : Finset (Fin n), boundary G D ≤ boundary G (D ∪ Y) ∨
    boundary G D ≤ boundary G (D ∪ Yᶜ)
lemma complement (G : SimpleGraph (Fin n)) (Y : Finset (Fin n)) :
    boundary G Yᶜ = boundary G Y := by
  rw [outsideEdges,compl_compl,swapCross,outsideEdges]
theorem Linked.localize (d : Linked G D)
    (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (sub : X ⊆ D) (bad : ¬ Linked G X) :
    ∃ A ⊆ D \ X, boundary G A < boundary G X ∧
      boundary G (X ∪ A) < boundary G X := by
  unfold Linked at bad
  push Not at bad
  obtain ⟨Y,a,b⟩ := bad
  have swap (U : Finset (Fin n)) (h : boundary G D ≤ boundary G (D ∪ U))
      (s : boundary G (X ∪ U) < boundary G X)
      (t : boundary G (X ∪ Uᶜ) < boundary G X) :
      ∃ A ⊆ D \ X, boundary G A < boundary G X ∧
        boundary G (X ∪ A) < boundary G X := by
    refine ⟨D ∩ (U \ X),?_,?_,?_⟩
    · exact fun _ hx => mem_sdiff.mpr ⟨(mem_inter.mp hx).1,
        (mem_sdiff.mp (mem_inter.mp hx).2).2⟩
    · have r := cutSubmod reg D (U \ X)
      have e : D ∪ (U \ X) = D ∪ U := by ext v; simp; have := @sub v; tauto
      have f : U \ X = (X ∪ Uᶜ)ᶜ := by ext v; simp; tauto
      rw [e,f,complement] at r
      rw [f]
      omega
    · have r := cutSubmod reg D (X ∪ U)
      have e : D ∪ (X ∪ U) = D ∪ U := by ext v; simp; have := @sub v; tauto
      have f : D ∩ (X ∪ U) = X ∪ (D ∩ (U \ X)) := by ext v; simp; have := @sub v; tauto
      rw [e,f] at r
      omega
  rcases d Y with h|h
  · exact swap Y h a b
  exact swap Yᶜ h b (by simpa)
end Fourteen
end

-- Terminal
noncomputable section
namespace Fourteen
open Finset SimpleGraph Classical Grove Alpine
variable {n P : ℕ} {G : SimpleGraph (Fin n)} {D X : Finset (Fin n)}
lemma parity (reg : ∀ v, (G.neighborSet v).ncard = 3) (Y : Finset (Fin n)) :
    Y.card%2 = (boundary G Y)%2 := by
  have h := boundary_eq reg Y
  suffices darts G Y % 2 = 0 by omega
  clear h
  induction Y using Finset.induction_on with
  | empty => simp [darts]
  | @insert x S hx ih =>
    have e := erase_darts G (mem_insert_self x S)
    have de : (fun a b : Fin n => Classical.propDecidable (a = b)) = instDecidableEqFin n := Subsingleton.elim _ _
    rw [de,erase_insert hx] at e
    omega
end Fourteen
end

-- Density14
noncomputable section
namespace Fourteen
open Finset SimpleGraph Classical Grove
variable {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
def rulesOut (k t b : ℕ) :=
  b < t ∧ t*(3*t-b) < total (3*(t-b)) (3*t-b) k
instance (k t b : ℕ) : Decidable (rulesOut k t b) := by unfold rulesOut; infer_instance
lemma improveCut (col : G.Coloring (Fin 2)) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    {k b : ℕ} (no : long G k) (test : rulesOut k S.card b) :
    b < boundary G S := by
  by_contra! h
  have := moore col reg (Nat.zero_lt_of_lt test.1) test.1
    (by rw [mul_comm S.card b];exact Nat.mul_le_mul_right _ h) (no S)
  exact test.2.not_ge this
end Fourteen
end

-- Difference
noncomputable section
namespace Fourteen
open Finset SimpleGraph Classical Grove Alpine
variable {n P R : ℕ} {G : SimpleGraph (Fin n)} {D X Y : Finset (Fin n)}
theorem posi (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (X Y : Finset (Fin n)) :
    boundary G (X \ Y) + boundary G (Y \ X) ≤ boundary G X + boundary G Y := by
  have a : X ∩ Yᶜ = X \ Y := by ext; simp
  have b : X ∪ Yᶜ = (Y \ X)ᶜ := by ext; simp; tauto
  have h := cutSubmod reg X Yᶜ
  rw [a,b,complement,complement] at h
  exact h
end Fourteen
end

-- LocalLeaves
noncomputable section
namespace LocalTen
open Finset SimpleGraph Classical Grove Fourteen
variable {n k : ℕ} {G : SimpleGraph (Fin n)} {S B R : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i : Fin 2}
lemma single (col : G.Coloring (Fin 2)) (no : ∀ m ≤ 10, ¬ ringIn G B m) (anc : Anchored G S k) (hi : k ≤ 7)
    (sb : S ⊆ B) (rb : R ⊆ B) {x : Fin n} (xb : x ∈ B) (outside : x ∉ S) (sub : R ⊆ roots G col i S) : (nbr G R x).card ≤ 1 := by
  obtain ⟨nz,f,img,cyc⟩ := anc.ring
  have mem (a) : f a ∈ S := img ▸ mem_image_of_mem f (mem_univ _)
  have out (a) : f a ∉ Sᶜ := fun h => mem_compl.mp h (mem a)
  have source {v} (h : v ∈ R) : ∃ a, G.Adj (f a) v := by
    obtain ⟨_,_,u,m,e⟩ := root_mem (sub h)
    rw [img] at m
    obtain ⟨a,_,rfl⟩ := mem_image.mp m
    exact ⟨a,e.symm⟩
  have one {y} (a) (e : G.Adj x y) : [y,x] ∈ routes G Sᶜ 1 (f a) y :=
    by
      have ne : x ≠ f a := fun e => outside (e.symm ▸ mem a)
      simp [routes,nbr,outside,e.symm,ne]
  apply card_le_one.mpr
  intro y u z v
  obtain ⟨m,e⟩ := mem_filter.mp u
  obtain ⟨l,g⟩ := mem_filter.mp v
  obtain ⟨a,ay⟩ := source m
  obtain ⟨b,bz⟩ := source l
  have ey := (root_mem (sub m)).1
  have ez := (root_mem (sub l)).1
  by_cases eq : a = b
  · subst b
    exact anc.indep ay bz (fun h => ey (h.mp (mem a))) (fun h => ez (h.mp (mem a)))
  have clash : Meeting G Sᶜ f a b y z [y,x] [z,x] 1 1 :=
    ⟨cyc,eq,out,mem_compl.mpr ey,mem_compl.mpr ez,ay,bz,one a e,one b g,rfl⟩
  have py : @List.toFinset (Fin n) (fun u v => propDecidable (u=v)) [y,x] ⊆ B := by intro w hw; simp at hw;rcases hw with rfl|rfl;exact rb m;exact xb
  have pz : @List.toFinset (Fin n) (fun u v => propDecidable (u=v)) [z,x] ⊆ B := by intro w hw; simp at hw;rcases hw with rfl|rfl;exact rb l;exact xb
  have := arcBound cyc eq out clash.left clash.right ay bz clash.route₁ clash.route₂
    clash.eq (forest_of_no_ring (k:=5) col no) (fun u => sb (mem u)) py pz
  have := arcBound cyc (Ne.symm eq) out clash.right clash.left bz ay clash.route₂ clash.route₁
    clash.eq.symm (forest_of_no_ring (k:=5) col no) (fun u => sb (mem u)) pz py
  have := Grove.gaps a b eq
  omega
end LocalTen
end

-- Select10
noncomputable section
namespace Ten
open Finset SimpleGraph Classical Grove Alpine
open Fourteen (Linked posi)
variable {n P R t : ℕ} {G : SimpleGraph (Fin n)} {D X Y : Finset (Fin n)}
def Narrow (G : SimpleGraph (Fin n)) (D : Finset (Fin n)) (R : ℕ)
    (X : Finset (Fin n)) := X ⊆ D ∧ 15 ≤ X.card ∧ boundary G X ≤ R
end Ten
end

-- Orient10
noncomputable section
namespace Ten
open Finset SimpleGraph Classical Grove Alpine Canopy Direct20
variable {n k d : ℕ} {G : SimpleGraph (Fin n)} {D S T X Y : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i j : Fin 2}
theorem blocked14 (col : G.Coloring (Fin 2)) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (h : Anchored G S k) (lo : 5 ≤ k) (bad : ¬ Canopy.SplitFactor G) :
    Force.Blocked G col S := by
  by_contra unblocked
  apply bad
  apply Or.inl
  obtain ⟨M,hm,crossing⟩ := Force.extend col reg unblocked h.out h.indep
  let F : SimpleGraph (Fin n) :=
    { Adj := fun x y => G.Adj x y ∧ ¬ M.Adj x y
      symm := ⟨fun _ _ g => ⟨g.1.symm,fun k => g.2 k.symm⟩⟩
      loopless := ⟨fun _ g => g.1.ne rfl⟩ }
  refine ⟨F,fun _ _ g => g.1,(Direct20.delete_matching_regular M hm reg).2.1,?_⟩
  have := h.size
  have := (Force.exterior_count col 0 reg h.out h.indep).2
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < Sᶜ.card by rw [card_compl,Fintype.card_fin]; omega)
  intro conn
  obtain ⟨p⟩ := conn.preconnected x y
  have travel {u v} (w : F.Walk u v) (hu : u ∈ S) : v ∈ S := by
    induction w with
    | nil => exact hu
    | cons e t ih =>
      apply ih
      by_contra off
      exact e.2 (crossing _ _ e.1 (fun eq => off (eq.mp hu)))
  exact mem_compl.mp hy (travel p hx)
lemma chooseSide (col : G.Coloring (Fin 2)) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (h : Anchored G S k) (lo : 5 ≤ k) (bad : ¬ Canopy.SplitFactor G)
    (sub : S ⊆ D) (linked : Fourteen.Linked G D) :
    ∃ T Y i j d, Canopy.Shore G col ∅ S T i k d ∧ Canopy.Shore G col ∅ S Y j k d ∧
      Disjoint T Y ∧ boundary G D ≤ boundary G (D ∪ T) := by
  have := h.size
  obtain ⟨i,j,A,B,U,V,d,ne,s,t,dj,all,l,u,_⟩ :=
    Force.divide col reg (blocked14 col reg h lo bad) (by omega : 7 ≤ S.card) h.out h.indep
  have a : Canopy.Shore G col ∅ S (A ∪ B) j k d :=
    Canopy.toShore reg h ne s t all ⟨l,by omega⟩ (by simp)
  have b : Canopy.Shore G col ∅ S (U ∪ V) i k d :=
    Canopy.toShore reg h ne.symm t s ((union_comm _ _).trans all) ⟨l,by omega⟩ (by simp)
  rcases linked (A ∪ B) with yes|yes
  · exact ⟨_,_,_,_,_,a,b,dj,yes⟩
  have eq : D ∪ (A ∪ B)ᶜ = D ∪ (U ∪ V) := by
    ext x
    have parts : x ∈ A ∪ B ∨ x ∈ U ∪ V ↔ x ∉ S := by
      rw [← mem_union,all,mem_compl]
    have sep : x ∈ A ∪ B → x ∈ U ∪ V → False := fun l m => Finset.disjoint_left.mp dj l m
    have incl := @sub x
    rw [mem_union,mem_union,mem_compl]
    tauto
  rw [eq] at yes
  exact ⟨_,_,_,_,_,b,a,dj.symm,yes⟩
end Ten
end

-- Density10
noncomputable section
namespace Ten
open Finset SimpleGraph Classical Grove Alpine Canopy
variable {n k : ℕ} {G : SimpleGraph (Fin n)} {S B R : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i : Fin 2}
lemma gap (col : G.Coloring (Fin 2)) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (no : long G 4) (cost : boundary G B ≤ 12) (sm : B.card ≤ 41) :
    B.card ≤ 14 ∧ (boundary G B ≤ 11 → B.card ≤ 11) ∧ (10 ≤ B.card → B.card ≤ 14 → B.card ≤ boundary G B ∨ B.card = 14) := by
  have check : ∀ t : Fin 42, ∀ b : Fin 13,
      b.val%2 = t.val%2 → 10 ≤ t.val → b.val < t.val →
      (b.val = 12 ∧ t.val = 14) ∨ Fourteen.rulesOut 4 t.val b.val := by decide +kernel
  have p := Fourteen.parity reg B
  by_cases a : 10 ≤ B.card ∧ boundary G B < B.card
  · have t := check ⟨B.card,by omega⟩ ⟨boundary G B,by omega⟩ p.symm a.1 a.2
    rcases t with h|h
    · simp only at h;omega
    exact (lt_irrefl _ (Fourteen.improveCut (S:=B) col reg no h)).elim
  omega
lemma single (col : G.Coloring (Fin 2)) (no : long G 4) (anc : Anchored G S k) (hi : k ≤ 5)
    {x : Fin n} (outside : x ∉ S) (sub : R ⊆ roots G col i S) : (nbr G R x).card ≤ 1 := by
  obtain ⟨nz,f,img,cyc⟩ := anc.ring
  have mem (a) : f a ∈ S := img ▸ mem_image_of_mem f (mem_univ _)
  have out (a) : f a ∉ Sᶜ := fun h => mem_compl.mp h (mem a)
  have source {v} (h : v ∈ R) : ∃ a, G.Adj (f a) v := by
    obtain ⟨_,_,u,m,e⟩ := root_mem (sub h)
    rw [img] at m
    obtain ⟨a,_,rfl⟩ := mem_image.mp m
    exact ⟨a,e.symm⟩
  have one {y} (a) (e : G.Adj x y) : [y,x] ∈ routes G Sᶜ 1 (f a) y :=
    by
      have ne : x ≠ f a := fun e => outside (e.symm ▸ mem a)
      simp [routes,nbr,outside,e.symm,ne]
  apply card_le_one.mpr
  intro y u z v
  obtain ⟨m,e⟩ := mem_filter.mp u
  obtain ⟨l,g⟩ := mem_filter.mp v
  obtain ⟨a,ay⟩ := source m
  obtain ⟨b,bz⟩ := source l
  have ey := (root_mem (sub m)).1
  have ez := (root_mem (sub l)).1
  by_cases eq : a = b
  · subst b
    exact anc.indep ay bz (fun h => ey (h.mp (mem a))) (fun h => ez (h.mp (mem a)))
  have clash : Meeting G Sᶜ f a b y z [y,x] [z,x] 1 1 :=
    ⟨cyc,eq,out,mem_compl.mpr ey,mem_compl.mpr ez,ay,bz,one a e,one b g,rfl⟩
  have := clash.girth col no
  have := clash.swap.girth col no
  have := Grove.gaps a b eq
  omega
lemma leaves (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (no : long G 4) (anc : Anchored G S 5)
    (sub : S ⊆ B) (incl : R ⊆ B) (rs : R ⊆ roots G col i S)
    (rmin : 3 ≤ R.card) (small : B.card ≤ 14) (cost : boundary G B ≤ 12) : False := by
  have hi : 5 ≤ 5 := le_rfl
  let Z := B \ (S ∪ R)
  have size := anc.size
  have off : Disjoint S R := disjoint_left.mpr fun _ m h => (root_mem (rs h)).1 m
  have sr := card_union_of_disjoint off
  have total := card_sdiff_add_card_eq_card (union_subset sub incl)
  change Z.card + (S ∪ R).card = B.card at total
  let L := R.filter fun v => (nbr G Z v).card = 0
  have lr : L ⊆ R := filter_subset _ _
  have missing : R.card ≤ L.card + Z.card := by
    have e : (R \ L).card ≤ cross G R Z := by
      have id : R \ L = R.filter fun v => (nbr G Z v).card ≠ 0 := by ext; simp [L];tauto
      rw [id,card_filter]
      exact sum_le_sum (fun x _ => by split <;> omega)
    rw [swapCross] at e
    have bound : cross G Z R ≤ Z.card := by
      have := sum_le_sum (s:=Z) (fun x h => single col no anc hi
        (fun m => (mem_sdiff.mp h).2 (mem_union_left R m)) rs)
      simpa [cross] using this
    have := card_sdiff_add_card_eq_card lr
    omega
  have low : ∀ x ∈ L, (nbr G B x).card ≤ 1 := by
    intro x hx
    obtain ⟨rx,empty⟩ := mem_filter.mp hx
    have xs := (root_mem (rs rx)).1
    have h {y} (m : y ∈ nbr G B x) : y ∈ S := by
      obtain ⟨yb,e⟩ := mem_filter.mp m
      by_contra ys
      have yr : y ∉ R := fun a => col.valid e ((root_mem (rs rx)).2.1.trans (root_mem (rs a)).2.1.symm)
      have yz : y ∈ Z := mem_sdiff.mpr ⟨yb,fun t => (mem_union.mp t).elim ys yr⟩
      exact (card_pos.mpr ⟨y,mem_filter.mpr ⟨yz,e⟩⟩ : 0 < (nbr G Z x).card).ne' empty
    apply card_le_one.mpr
    intro y ym z zm
    exact anc.indep (mem_filter.mp ym).2 (mem_filter.mp zm).2
      (fun a => xs (a.mpr (h ym))) (fun a => xs (a.mpr (h zm)))
  have diff := card_sdiff_add_card_eq_card (lr.trans incl)
  have cut := peel reg (lr.trans incl) low
  have de : (fun a b : Fin n => Classical.propDecidable (a = b)) = instDecidableEqFin n := Subsingleton.elim _ _
  rw [de] at cut
  have len := card_le_card lr
  have := (gap col reg no (B:=B \ L) (by omega) (by omega)).2.2 (by omega) (by omega)
  omega
end Ten
end

-- Clear10
noncomputable section
namespace Ten
open Finset SimpleGraph Classical Grove Alpine Canopy
variable {n : ℕ} {G : SimpleGraph (Fin n)} {D S T X Y R : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i : Fin 2}
lemma big (col : G.Coloring (Fin 2)) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (no : long G 4) (x : Narrow G D 12 X) : 42 ≤ X.card := by
  by_contra! h
  have := (gap col reg no x.2.2 (by omega)).1
  have := x.2.1;omega
end Ten
end

-- Exits10
noncomputable section
namespace Ten
open Finset SimpleGraph Classical Grove Alpine
variable {n : ℕ} {G : SimpleGraph (Fin n)} {D X A N Z : Finset (Fin n)} {x y : Fin n}
def exits (G : SimpleGraph (Fin n)) (X : Finset (Fin n)) :=
  X.filter (fun v => 0 < (nbr G Xᶜ v).card)
structure Min (G : SimpleGraph (Fin n)) (X : Finset (Fin n)) : Prop where
  size : 42 ≤ X.card
  cut : boundary G X ≤ 12
  least : ∀ A ⊆ X, 15 ≤ A.card → boundary G A ≤ 12 → X.card ≤ A.card
lemma Min.strict (h : Min G X) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (sub : A ⊆ X) (pos : 0 < A.card) (sm : A.card ≤ 27) :
    cross G A Xᶜ < cross G A (X \ A) := by
  have := h.size
  have := h.cut
  have := card_sdiff_add_card_eq_card sub
  have higher : 12 < boundary G (X \ A) := lt_of_not_ge
    (fun c => by have := h.least _ sdiff_subset (by omega) c;omega)
  have := splitCut reg sub
  have e : Aᶜ = X \ A ∪ Xᶜ := by ext x; simp; specialize @sub x; tauto
  have a : boundary G A = cross G A (X \ A) + cross G A Xᶜ := by
    rw [outsideEdges,e,splitCross G A (disjoint_compl_right.mono_left sdiff_subset)]
  omega
lemma degreeOut (reg : ∀ x, (G.neighborSet x).ncard = 3) (m : x ∈ exits G X) :
    (nbr G X x).card ≤ 2 := by
  have := (mem_filter.mp m).2
  have := degreeSplit reg X x
  omega
lemma Min.two (h : Min G X) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (m : x ∈ exits G X) : (nbr G X x).card = 2 := by
  have s := h.strict reg (singleton_subset_iff.mpr (mem_filter.mp m).1) (by simp) (by simp)
  have l := card_le_card (filter_subset_filter (G.Adj x) (show X \ {x} ⊆ X from sdiff_subset))
  simp only [cross,sum_singleton] at s
  change (nbr G _ x).card ≤ (nbr G X x).card at l
  have := degreeOut reg m
  have := degreeSplit reg X x
  omega
lemma countOut (X : Finset (Fin n)) : (exits G X).card ≤ boundary G X := by
  rw [outsideEdges,exits,card_filter]
  exact sum_le_sum (fun x _ => by split <;> omega)
lemma Min.sep (h : Min G X) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (m : x ∈ exits G X) (e : G.Adj x y) : y ∉ exits G X := by
  intro l
  obtain ⟨a,b⟩ := mem_filter.mp m
  obtain ⟨c,d⟩ := mem_filter.mp l
  exact d.ne' (independentExits reg a c e
    (h.strict reg (insert_subset a (singleton_subset_iff.mpr c)) (by simp [e.ne]) (by simp [e.ne])) b)
lemma Min.sparse (h : Min G X) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (z : Z ⊆ exits G X) (s : N ⊆ X) (dj : Disjoint Z N) (pos : 0 < Z.card)
    (sm : N.card ≤ 15) : 2*cross G Z N < Z.card + 3*N.card := by
  have cap := (card_le_card z).trans ((countOut X).trans h.cut)
  have sub : Z ∪ N ⊆ X := union_subset (z.trans (filter_subset _ _)) s
  have num := card_union_of_disjoint dj
  have high := h.strict reg sub (by omega) (by omega)
  have a : Z.card ≤ cross G (Z ∪ N) Xᶜ := by
    refine le_trans ?_ (crossSub G (show Z ⊆ Z ∪ N from subset_union_left) Subset.rfl)
    rw [show Z.card = ∑ _v ∈ Z, (1:ℕ) by simp]
    exact sum_le_sum (fun _ m => (mem_filter.mp (z m)).2)
  have all := splitCross G (Z ∪ N) (T:=X) (R:=Xᶜ) disjoint_compl_right
  rw [union_compl,show cross G (Z ∪ N) univ = (Z ∪ N).card * 3 by simp [cross,degree reg]] at all
  have part := splitCross G (Z ∪ N) (T:=Z ∪ N) (R:=X \ (Z ∪ N)) disjoint_sdiff_self_right
  rw [union_sdiff_of_subset sub] at part
  have b : 2*cross G Z N ≤ cross G (Z ∪ N) (Z ∪ N) := by
    rw [splitCross G _ dj,splitLeft _ _ dj,splitLeft _ _ dj,swapCross G N Z]
    omega
  omega
lemma Min.limit (h : Min G X) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (z : Z ⊆ exits G X) (m : x ∈ X) : (nbr G Z x).card ≤ 2 := by
  by_contra! hi
  have dj : Disjoint (nbr G Z x) {x} :=
    disjoint_left.mpr fun _ l b => (mem_filter.mp l).2.ne (mem_singleton.mp b).symm
  have t := h.sparse (Z:=nbr G Z x) reg ((filter_subset _ Z).trans z) (singleton_subset_iff.mpr m) dj (by omega) (by simp)
  rw [swapCross,cross,sum_singleton,card_singleton,
      show nbr G (nbr G Z x) x = nbr G Z x by ext; simp [nbr]] at t
  omega
end Ten
end

-- Retain10
noncomputable section
namespace Ten
open Finset SimpleGraph Classical Grove Alpine
variable {n : ℕ} {G : SimpleGraph (Fin n)} {X Z : Finset (Fin n)}
lemma Min.endPoint (h : Min G X) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (z : Z ⊆ exits G X) (pos : 0 < Z.card) :
    ∃ x ∈ Z, ∃ y ∈ X, G.Adj x y ∧ nbr G Z y = {x} := by
  let N := X.filter fun y => 0 < (nbr G Z y).card
  have dj : Disjoint Z N := by
    refine disjoint_left.mpr fun x m l => ?_
    obtain ⟨y,a⟩ := card_pos.mp (mem_filter.mp l).2
    exact h.sep reg (z m) (mem_filter.mp a).2 (z (mem_filter.mp a).1)
  have size : cross G Z N = Z.card*2 := by
    apply sum_const_nat
    intro x m
    have eq : nbr G N x = nbr G X x := by
      refine Subset.antisymm (filter_subset_filter _ (filter_subset _ _)) ?_
      intro y a
      obtain ⟨b,e⟩ := mem_filter.mp a
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨b,card_pos.mpr ⟨x,mem_filter.mpr ⟨m,e.symm⟩⟩⟩,e⟩
    rw [eq]; exact h.two reg (z m)
  by_contra fail
  have low : N.card*2 ≤ cross G N Z := by
    rw [show N.card*2 = ∑ _v ∈ N, (2:ℕ) by simp]
    apply sum_le_sum
    intro y a
    obtain ⟨m,p⟩ := mem_filter.mp a
    by_contra! less
    obtain ⟨x,eq⟩ := card_eq_one.mp (show (nbr G Z y).card = 1 by omega)
    have b : x ∈ nbr G Z y := by rw [eq];simp
    exact fail ⟨x,(mem_filter.mp b).1,y,m,(mem_filter.mp b).2.symm,eq⟩
  rw [swapCross,size] at low
  have := (card_le_card z).trans ((countOut X).trans h.cut)
  have := h.sparse reg z (show N ⊆ X from filter_subset _ _) dj pos (by omega)
  omega
lemma Min.half (h : Min G X) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (z : Z ⊆ exits G X) :
    ∃ R ⊆ Z, Z.card ≤ 2*R.card ∧ ∀ y ∈ X, (nbr G R y).card ≤ 1 := by
  induction Z using Finset.strongInductionOn with
  | _ Z ih =>
    by_cases empty : Z = ∅
    · exact ⟨∅,empty_subset _,by simp [empty],by simp [nbr]⟩
    obtain ⟨x,m,y,a,e,b⟩ := h.endPoint reg z (card_pos.mpr (nonempty_iff_ne_empty.mpr empty))
    have ym : y ∈ nbr G X x := mem_filter.mpr ⟨a,e⟩
    have card := card_erase_add_one ym
    rw [h.two reg (z m)] at card
    obtain ⟨w,eq⟩ := card_eq_one.mp (show ((nbr G X x).erase y).card = 1 by omega)
    have wm : w ∈ (nbr G X x).erase y := by rw [eq];simp
    obtain ⟨wX,edge⟩ := mem_filter.mp (mem_erase.mp wm).2
    let B := nbr G Z w
    have xb : x ∈ B := mem_filter.mpr ⟨m,edge.symm⟩
    have bs : B ⊆ Z := filter_subset _ _
    have lt : Z \ B ⊂ Z := Finset.ssubset_iff_subset_ne.mpr
      ⟨sdiff_subset,fun t => (mem_sdiff.mp (show x ∈ Z \ B by rw [t];exact m)).2 xb⟩
    obtain ⟨R,sub,num,good⟩ := ih _ lt (lt.1.trans z)
    have out : x ∉ R := fun t => (mem_sdiff.mp (sub t)).2 xb
    refine ⟨insert x R,insert_subset m (sub.trans sdiff_subset),?_,?_⟩
    · rw [card_insert_of_notMem out]
      have := card_sdiff_add_card_eq_card bs
      have lim : B.card ≤ 2 := h.limit reg z wX
      omega
    intro t tm
    by_cases adj : G.Adj t x
    · have all (r) (mr : r ∈ R) (er : G.Adj t r) : False := by
        obtain ⟨rz,no⟩ := mem_sdiff.mp (sub mr)
        by_cases ty : t = y
        · subst t
          have u : r ∈ nbr G Z y := mem_filter.mpr ⟨rz,er⟩
          rw [b,mem_singleton] at u
          exact no (u.symm ▸ xb)
        have u : t ∈ (nbr G X x).erase y := mem_erase.mpr ⟨ty,mem_filter.mpr ⟨tm,adj.symm⟩⟩
        rw [eq,mem_singleton] at u
        exact no (mem_filter.mpr ⟨rz,u ▸ er⟩)
      have inc : nbr G (insert x R) t ⊆ {x} := by
        intro r l
        obtain ⟨v,g⟩ := mem_filter.mp l
        exact mem_singleton.mpr ((mem_insert.mp v).resolve_right (fun k => all _ k g))
      simpa using card_le_card inc
    simpa [nbr,Finset.filter_insert,adj] using good t tm
end Ten
end

-- Roots10
noncomputable section
namespace Ten
open Finset SimpleGraph Classical Grove Alpine Canopy
variable {n : ℕ} {G : SimpleGraph (Fin n)} {X W S : Finset (Fin n)}
lemma present (col : G.Coloring (Fin 2)) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (anc : Anchored G S 5) (sw : S ⊆ W) (wx : W ⊆ X)
    (keep : ∀ y ∈ X, (nbr G (W ∩ exits G X) y).card ≤ 1) (i : Fin 2) :
    3 ≤ (roots G col i S ∩ X).card := by
  let R := roots G col i S \ X
  let J := S.filter fun x => x ∈ exits G X ∧ col x ≠ i
  let I := S.filter fun x => col x = i
  have sx := sw.trans wx
  have js : J ⊆ S := filter_subset _ _
  have small : I.card = 5 := by
    have a := (Direct20.Force.exterior_count col i reg anc.out anc.indep).1
    have b := (Direct20.Force.exterior_count (S:=∅) col i reg (by simp) (by simp)).1
    simp only [compl_empty,card_empty,add_zero] at b
    have eq : I.card + (Sᶜ.filter fun z => col z = i).card =
        (univ.filter fun z => col z = i).card := by
      have := card_filter_add_card_filter_not (s:=univ.filter fun z => col z = i) (fun z => z ∈ S)
      have j (A : Finset (Fin n)) : ((univ.filter fun z => col z = i).filter (fun z => z ∈ A)) = A.filter (fun z => col z = i) := by ext;simp [and_comm]
      rw [j,show ((univ.filter fun z => col z = i).filter (fun z => z ∉ S)) = Sᶜ.filter (fun z => col z = i) by ext; simp [and_comm]] at this
      exact this
    have := anc.size
    omega
  have source : R.card ≤ J.card := by
    have low : R.card ≤ cross G R J := by
      rw [show R.card = ∑ _v ∈ R, (1:ℕ) by simp]
      apply sum_le_sum
      intro v m
      obtain ⟨r,out⟩ := mem_sdiff.mp m
      obtain ⟨_,vi,x,xs,e⟩ := root_mem r
      have xe : x ∈ exits G X := mem_filter.mpr
        ⟨sx xs,card_pos.mpr ⟨v,mem_filter.mpr ⟨mem_compl.mpr out,e.symm⟩⟩⟩
      exact card_pos.mpr ⟨x,mem_filter.mpr
        ⟨mem_filter.mpr ⟨xs,xe,fun h => col.valid e (vi.trans h.symm)⟩,e⟩⟩
    rw [swapCross] at low
    refine low.trans ?_
    rw [show J.card = ∑ _x ∈ J, (1:ℕ) by simp]
    apply sum_le_sum
    intro x m
    apply card_le_one.mpr
    intro v r w t
    obtain ⟨vr,e⟩ := mem_filter.mp r
    obtain ⟨wt,f⟩ := mem_filter.mp t
    exact anc.indep e f (fun h => (root_mem (mem_sdiff.mp vr).1).1 (h.mp (js m)))
      (fun h => (root_mem (mem_sdiff.mp wt).1).1 (h.mp (js m)))
  have count : cross G J I = J.card*2 := by
    apply sum_const_nat
    intro x m
    obtain ⟨xs,_,xi⟩ := mem_filter.mp m
    have eq : nbr G I x = nbr G S x := by
      refine Subset.antisymm (filter_subset_filter _ (filter_subset _ _)) ?_
      intro y a
      obtain ⟨b,e⟩ := mem_filter.mp a
      have := col.valid e
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨b,by omega⟩,e⟩
    have out : (nbr G Sᶜ x).card = 1 := by
      rw [← Set.ncard_coe_finset,show (↑(nbr G Sᶜ x) : Set (Fin n)) =
        G.neighborSet x \ (S : Set (Fin n)) by ext;simp [nbr,and_comm],anc.out _ xs]
    rw [eq];have := degreeSplit reg S x;omega
  have bound : cross G I J ≤ I.card := by
    rw [show I.card = ∑ _v ∈ I, (1:ℕ) by simp]
    apply sum_le_sum
    intro y m
    have sub : J ⊆ W ∩ exits G X := fun _ h => mem_inter.mpr ⟨sw (js h),(mem_filter.mp h).2.1⟩
    exact (card_le_card (filter_subset_filter _ sub)).trans (keep y (sx (mem_filter.mp m).1))
  rw [swapCross,count] at bound
  have eq := card_sdiff_add_card_inter (roots G col i S) X
  rw [Direct20.rootCount col i reg anc] at eq
  unfold R at source
  omega
end Ten
end

-- Region10
noncomputable section
namespace Ten
open Finset SimpleGraph Classical Grove Alpine Canopy
variable {n : ℕ} [NeZero n] {G : SimpleGraph (Fin n)} {D X W : Finset (Fin n)}
omit [NeZero n] in
lemma localOrder (col : G.Coloring (Fin 2)) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (free : ∀ i ≤ 10, ¬ ringIn G W i) (start : 36 ≤ W.card)
    (cut : boundary G W ≤ 18) : 90 ≤ W.card := by
  have step := @improve (Fin n) _ G W 5 col reg free 18 cut
  have h1 : 45 ≤ W.card := step start (by decide) (by decide)
  have h2 : 58 ≤ W.card := step h1 (by decide) (by decide)
  have h3 : 69 ≤ W.card := step h2 (by decide) (by decide)
  have h4 : 77 ≤ W.card := step h3 (by decide) (by decide)
  have h5 : 83 ≤ W.card := step h4 (by decide) (by decide)
  have h6 : 86 ≤ W.card := step h5 (by decide) (by decide)
  have h7 : 88 ≤ W.card := step h6 (by decide) (by decide)
  have h8 : 89 ≤ W.card := step h7 (by decide) (by decide)
  have := Fourteen.parity reg W
  by_contra! h
  have := @improve (Fin n) _ G W 5 col reg free 17 (by omega) 89 90 h8 (by decide) (by decide)
  omega
end Ten
end

-- Shores10
noncomputable section
namespace Ten
open Finset SimpleGraph Classical Grove Alpine Canopy
open Fourteen (Linked complement)
variable {n : ℕ} [NeZero n] {G : SimpleGraph (Fin n)} {A B : Finset (Fin n)}
omit [NeZero n] in
lemma linkedMin (sz : 15 ≤ A.card) (bigB : 42 ≤ Aᶜ.card)
    (minim : ∀ V : Finset (Fin n), 15 ≤ V.card → 15 ≤ Vᶜ.card → boundary G A ≤ boundary G V) :
    Linked G A := by
  intro Y
  have u : Aᶜ = (A ∪ Y)ᶜ ∪ (A ∪ Yᶜ)ᶜ := by ext; simp;tauto
  have both := card_union_le (A ∪ Y)ᶜ (A ∪ Yᶜ)ᶜ
  rw [← u] at both
  by_cases h : 15 ≤ (A ∪ Y)ᶜ.card
  · exact .inl (minim _ (sz.trans (card_le_card subset_union_left)) h)
  exact .inr (minim _ (sz.trans (card_le_card subset_union_left)) (by omega))
end Ten
end

-- Mixed
noncomputable section
namespace Mixed
open Finset SimpleGraph Classical Grove
open Fourteen (Linked posi)
variable {n : ℕ} {G : SimpleGraph (Fin n)} {D X Y : Finset (Fin n)}
def floorSize (b : ℕ) := if b ≤ 12 then 15 else if b = 13 then 18 else if b = 14 then 25
  else if b = 15 then 37 else if b = 16 then 38 else if b = 17 then 41 else 47
def fits (G : SimpleGraph (Fin n)) (X : Finset (Fin n)) :=
  floorSize (boundary G X) ≤ X.card
def Q (G : SimpleGraph (Fin n)) (D : Finset (Fin n)) (p : ℕ) (X : Finset (Fin n)) :=
  X ⊆ D ∧ boundary G X ≤ p ∧ fits G X
structure Top (G : SimpleGraph (Fin n)) (D : Finset (Fin n)) (P : ℕ) : Prop where
  good : Q G D P D
  linked : Linked G D
  least : ∀ X, Q G D P X → Linked G X → D.card ≤ X.card
lemma weaken {X Y : Finset (Fin n)} (a : fits G X)
    (b : boundary G Y ≤ boundary G X) (c : X ⊆ Y) : fits G Y := by
  have := card_le_card c
  unfold fits floorSize at *
  split_ifs at * <;> omega
def qualifies (G : SimpleGraph (Fin n)) (D : Finset (Fin n))
    (ok : Finset (Fin n) → Prop) (p : ℕ) (X : Finset (Fin n)) :=
  X ⊆ D ∧ boundary G X ≤ p ∧ ok X
theorem meetWith {P p r : ℕ} (ok : Finset (Fin n) → Prop)
    (base : ∀ {A}, ok A → fits G A)
    (grow : ∀ {A B}, ok A → boundary G B ≤ boundary G A → A ⊆ B → ok B)
    (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (top : Top G D P) (pp : p ≤ P) (rp : r ≤ p)
    (sep : ∀ B C A E : Finset (Fin n), qualifies G D ok p B → qualifies G D ok r C →
      boundary G C ≤ boundary G B →
      A ⊆ D → E ⊆ D → boundary G A < boundary G C → boundary G E < boundary G B →
      ¬ ok A → ¬ ok E → A.card + E.card < B.card)
    (x : qualifies G D ok p X) (y : qualifies G D ok r Y) : ¬ Disjoint X Y := by
  intro dj
  let pair (B C) := qualifies G D ok p B ∧ qualifies G D ok r C ∧ Disjoint B C
  let F := univ.filter (fun s : Finset (Fin n) × Finset (Fin n) => pair s.1 s.2)
  obtain ⟨⟨J,K⟩,m,best⟩ := exists_min_image F (fun s => boundary G s.1 + boundary G s.2)
    (show F.Nonempty from ⟨(X,Y),mem_filter.mpr ⟨mem_univ _,x,y,dj⟩⟩)
  have low (A R) (a : pair A R) : boundary G J + boundary G K ≤ boundary G A + boundary G R :=
    best (A,R) (mem_filter.mpr ⟨mem_univ _,a⟩)
  obtain ⟨j,k,dis⟩ : pair J K := (mem_filter.mp m).2
  obtain ⟨B,C,⟨b,c,h⟩,cmp,least⟩ : ∃ B C, pair B C ∧ boundary G C ≤ boundary G B ∧
      ∀ A R, pair A R → boundary G B + boundary G C ≤ boundary G A + boundary G R := by
    rcases le_total (boundary G K) (boundary G J) with a|a
    · exact ⟨J,K,⟨j,k,dis⟩,a,low⟩
    exact ⟨K,J,⟨⟨k.1,k.2.1.trans rp,k.2.2⟩,⟨j.1,a.trans k.2.1,j.2.2⟩,dis.symm⟩,a,
      fun A R z => by rw [add_comm];exact low A R z⟩
  have small : C.card < D.card := by
    refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨c.1,fun e => ?_⟩)
    have t := base b.2.2
    have pos : 0 < B.card := by unfold fits floorSize at t;split_ifs at t <;> omega
    obtain ⟨v,u⟩ := card_pos.mp pos
    exact disjoint_left.mp h u (e.symm ▸ b.1 u)
  obtain ⟨A,s,a,g⟩ := top.linked.localize reg c.1
    (fun z => small.not_ge (top.least C ⟨c.1,c.2.1.trans (rp.trans pp),base c.2.2⟩ z))
  have sub : A ⊆ D := s.trans sdiff_subset
  have no : ¬ ok A := by
    intro t
    have := least A C ⟨⟨sub,(a.le.trans cmp).trans b.2.1,t⟩,c,
      disjoint_left.mpr fun _ l => (mem_sdiff.mp (s l)).2⟩
    omega
  have up : boundary G B ≤ boundary G (B \ (C ∪ A)) := by
    by_contra! less
    have o : B \ (C ∪ A) ⊆ D := sdiff_subset.trans b.1
    have large : ok (B \ (C ∪ A)) := by
      by_contra bad
      have z := sep B C A _ b c cmp sub o a less no bad
      have u : B ⊆ A ∪ (B \ (C ∪ A)) := by
        intro w i
        by_cases f : w ∈ A
        · exact mem_union_left _ f
        exact mem_union_right _ (mem_sdiff.mpr ⟨i,fun v =>
          (mem_union.mp v).elim (disjoint_left.mp h i) f⟩)
      exact z.not_ge ((card_le_card u).trans (card_union_le _ _))
    exact less.not_ge (Nat.le_of_add_le_add_right
      (least _ C ⟨⟨o,less.le.trans b.2.1,large⟩,c,h.mono_left sdiff_subset⟩))
  have l := posi reg B (C ∪ A)
  have inc : C ⊆ (C ∪ A) \ B := fun _ u =>
    mem_sdiff.mpr ⟨mem_union_left _ u,disjoint_left.mp h.symm u⟩
  have drop : boundary G ((C ∪ A) \ B) < boundary G C := by omega
  have := least B _ ⟨b,⟨sdiff_subset.trans (union_subset c.1 sub),drop.le.trans c.2.1,
    grow c.2.2 drop.le inc⟩,disjoint_left.mpr fun _ u v => (mem_sdiff.mp v).2 u⟩
  omega
theorem meet {P p r : ℕ} (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (top : Top G D P) (pp : p ≤ P) (rp : r ≤ p)
    (sep : ∀ B C A E : Finset (Fin n), Q G D p B → Q G D r C →
      boundary G C ≤ boundary G B →
      A ⊆ D → E ⊆ D → boundary G A < boundary G C → boundary G E < boundary G B →
      ¬ fits G A → ¬ fits G E → A.card + E.card < B.card)
    (x : Q G D p X) (y : Q G D r Y) : ¬ Disjoint X Y :=
  meetWith (fits G) (fun h => h) weaken reg top pp rp sep x y
end Mixed
end

-- Induction15
noncomputable section
namespace Mixed
open Finset SimpleGraph Classical Grove Alpine Canopy Ten
variable {n P p : ℕ} {G : SimpleGraph (Fin n)} {D X Y : Finset (Fin n)}
def regionMin (G : SimpleGraph (Fin n)) (D : Finset (Fin n)) (p m : ℕ) :=
  ∀ A, Q G D p A → m ≤ A.card
def Light (G : SimpleGraph (Fin n)) (col : G.Coloring (Fin 2)) (X : Finset (Fin n)) :=
  ∃ S, Anchored G S 5 ∧ S ⊆ X ∧ ∀ i, 3 ≤ (roots G col i S ∩ X).card
structure Density (G : SimpleGraph (Fin n)) (col : G.Coloring (Fin 2)) : Prop where
  few : ∀ A, ¬ fits G A →
    (boundary G A ≤ 11 → A.card ≤ 11) ∧ (boundary G A ≤ 12 → A.card ≤ 14) ∧
    (boundary G A ≤ 13 → A.card ≤ 15) ∧ (boundary G A ≤ 14 → A.card ≤ 20)
  many : ∀ A, fits G A → (boundary G A = 13 → 37 ≤ A.card) ∧
    (boundary G A = 14 → 32 ≤ A.card) ∧ (boundary G A = 15 → 37 ≤ A.card)
  marked : ∀ A, fits G A → 13 ≤ boundary G A → boundary G A ≤ 15 → A.card ≤ 83 →
    (∀ v ∈ A, 2 ≤ (nbr G A v).card) → Light G col A
set_option maxHeartbeats 1800000 in
lemma smallFloor {b : ℕ} (a : b ≤ 12) : floorSize b = 15 := by simp [floorSize,a]
set_option maxHeartbeats 1800000 in
lemma midFloor {b : ℕ} (a : b ≤ 14) : floorSize b ≤ 25 := by
  unfold floorSize;split_ifs <;> omega
set_option maxHeartbeats 1800000 in
lemma bigFloor {b : ℕ} (a : b ≤ 15) : floorSize b ≤ 37 := by
  unfold floorSize;split_ifs <;> omega
set_option maxHeartbeats 1800000 in
lemma overlap (col : G.Coloring (Fin 2)) (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (top : Top G D P) (pp : 15 ≤ P) (den : Density G col)
    (lo : 13 ≤ p) (hi : p ≤ 15) (prev : regionMin G D (p-1) 84)
    (x : Q G D p X) (y : Q G D (p-1) Y) : ¬ Disjoint X Y := by
  refine meet reg top (hi.trans pp) (by omega) ?_ x y
  intro B C A E b c cmp _ _ a e na ne
  obtain ⟨a1,a2,a3,a4⟩ := den.few A na
  obtain ⟨e1,e2,e3,e4⟩ := den.few E ne
  obtain ⟨h1,h2,h3⟩ := den.many B b.2.2
  have z := b.2.1
  have w := c.2.1
  by_cases u : boundary G B ≤ p-1
  · have := prev B ⟨b.1,u,b.2.2⟩
    omega
  omega
set_option maxHeartbeats 1800000 in
lemma largeCross (col : G.Coloring (Fin 2)) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (no : long G 4) (bad : ¬ SplitFactor G) (top : Top G D P)
    (sub : X ⊆ D) (light : Light G col X)
    (meet12 : ∀ A B, Q G D 12 A → Q G D 12 B → ¬ Disjoint A B) :
    ∃ Y, Q G D 12 Y ∧ 13 ≤ (X \ Y).card ∧ 13 ≤ boundary G (X \ Y) := by
  obtain ⟨S,anc,sx,many⟩ := light
  have sd := sx.trans sub
  obtain ⟨T,U,i,j,r,a,b,dj,good⟩ := chooseSide col reg anc le_rfl bad sd top.linked
  have u := cutSubmod reg D T
  have v := a.edge
  have rr := a.surplus
  have aug : boundary G ((D ∩ T) ∪ S) ≤ 12 := by
    have eq : D ∩ (T ∪ S) = (D ∩ T) ∪ S := by ext y; simp;have := @sd y;tauto
    have eq' : D ∪ (T ∪ S) = D ∪ T := by ext y;simp;have := @sd y;tauto
    have sc := cutSubmod reg D (T ∪ S)
    rw [eq,eq'] at sc
    have := anchorCut16 anc
    have := joinCut16 reg a.off
    have := a.number
    have := (rootCut16 (col:=col) (i:=i) (S:=S) (G:=G) Subset.rfl).trans (crossSub G a.contains Subset.rfl)
    omega
  have off : Disjoint (D ∩ T) S := a.off.mono_left inter_subset_right
  have left : roots G col i S ∩ X ⊆ D ∩ T :=
    subset_inter (inter_subset_right.trans sub) (inter_subset_left.trans a.contains)
  have y : 15 ≤ (D ∩ T).card := by
    by_contra! h
    have := card_union_of_disjoint off
    have := anc.size
    exact leaves reg no anc subset_union_right (left.trans subset_union_left) inter_subset_left
      (many i) (gap col reg no aug (by omega)).1 aug
  have other : roots G col j S ∩ X ⊆ X \ (D ∩ T) := fun _ h => mem_sdiff.mpr
    ⟨(mem_inter.mp h).2,fun m => disjoint_left.mp dj (mem_inter.mp m).2 (b.contains (mem_inter.mp h).1)⟩
  have cheap : boundary G (D ∩ T) ≤ 12 := by omega
  have q : Q G D 12 (D ∩ T) := ⟨inter_subset_left,cheap,by
    unfold fits; rwa [smallFloor cheap]⟩
  have ss : S ⊆ X \ (D ∩ T) := fun _ h => mem_sdiff.mpr ⟨sx h,disjoint_left.mp off.symm h⟩
  have dis : Disjoint S (roots G col j S ∩ X) :=
    disjoint_left.mpr fun _ m h => (root_mem (mem_inter.mp h).1).1 m
  have tot := card_le_card (union_subset ss other)
  rw [card_union_of_disjoint dis,anc.size] at tot
  have := many j
  refine ⟨_,q,by omega,?_⟩
  by_contra! h
  have cost : boundary G (X \ (D ∩ T)) ≤ 12 := by omega
  have sm : (X \ (D ∩ T)).card ≤ 14 := by
    by_contra! hi
    exact meet12 _ _ ⟨sdiff_subset.trans sub,cost,by unfold fits; rwa [smallFloor cost]⟩ q
      (disjoint_left.mpr fun _ m => (mem_sdiff.mp m).2)
  exact leaves reg no anc ss other inter_subset_left (many j) sm cost
set_option maxHeartbeats 1800000 in
lemma step (col : G.Coloring (Fin 2)) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (no : long G 4) (bad : ¬ SplitFactor G) (top : Top G D P)
    (pp : 15 ≤ P) (den : Density G col)
    (old : regionMin G D 12 96) (lo : 13 ≤ p) (hi : p ≤ 15)
    (prev : regionMin G D (p-1) 84) : regionMin G D p 84 := by
  intro A a
  by_contra! sm
  have c := a.2.1
  have b : boundary G A = p := by
    by_contra h
    have := prev A ⟨a.1,by omega,a.2.2⟩
    omega
  have size : 32 ≤ A.card := by
    obtain ⟨t,u,v⟩ := den.many A a.2.2
    omega
  have deg : ∀ v ∈ A, 2 ≤ (nbr G A v).card := by
    intro v m
    by_contra! h
    have s := singleton_subset_iff.mpr m
    have z := splitCut reg s
    have y : boundary G {v} = 3 := by
      have u := boundary_eq reg {v}
      have empty : nbr G {v} v = ∅ := by ext w; simp [nbr]; rintro rfl; simp
      simpa [darts,empty] using u
    have edge : cross G {v} (A \ {v}) ≤ (nbr G A v).card := by
      simp only [cross,sum_singleton]
      exact card_le_card (filter_subset_filter _ sdiff_subset)
    have cheap : boundary G (A \ {v}) ≤ p-1 := by omega
    have u := card_sdiff_add_card_eq_card s
    rw [card_singleton] at u
    have := prev _ ⟨sdiff_subset.trans a.1,cheap,
      (midFloor (show boundary G (A \ {v}) ≤ 14 by omega)).trans (by omega)⟩
    omega
  have nonsep {J K : Finset (Fin n)} := overlap (X:=J) (Y:=K) col reg top pp den lo hi prev
  obtain ⟨B,q,sz,cut⟩ := largeCross col reg no bad top a.1
    (den.marked A a.2.2 (by omega) (by omega) (by omega) deg) (by
      intro U V u v
      exact nonsep (J:=U) (K:=V) ⟨u.1,u.2.1.trans (by omega),u.2.2⟩ ⟨v.1,v.2.1.trans (by omega),v.2.2⟩)
  have := Fourteen.posi reg A B
  have mb := old B q
  have cb := q.2.1
  have t : boundary G (B \ A) ≤ p-1 := by omega
  have big : 25 ≤ (B \ A).card := by
    have r := card_sdiff_add_card_inter B A
    have s := card_sdiff_add_card_inter A B
    rw [inter_comm] at r
    omega
  exact nonsep (K:=B \ A) a ⟨sdiff_subset.trans q.1,t,(midFloor (by omega)).trans big⟩
    (disjoint_left.mpr fun _ m h => (mem_sdiff.mp h).2 m)
set_option maxHeartbeats 1800000 in
theorem through15 (col : G.Coloring (Fin 2)) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (no : long G 4) (bad : ¬ SplitFactor G) (top : Top G D P)
    (pp : 15 ≤ P) (den : Density G col) (old : regionMin G D 12 96) :
    regionMin G D 15 84 := by
  have f := fun p => @step n P p G D col reg no bad top pp den old
  exact f 15 (by decide) (by decide) (f 14 (by decide) (by decide)
    (f 13 (by decide) (by decide) (fun A a => (by decide : 84 ≤ 96).trans (old A a))))
end Mixed
end

-- Bounds15
noncomputable section
namespace Mixed
open Finset SimpleGraph Classical Grove Alpine Canopy Ten
variable {n : ℕ} {G : SimpleGraph (Fin n)} {A : Finset (Fin n)}
def PathBounds (G : SimpleGraph (Fin n)) (col : G.Coloring (Fin 2)) : Prop :=
  ∀ A : Finset (Fin n), (∀ v ∈ A, 2 ≤ (nbr G A v).card) →
    48 * A.card ≤ A.card * A.card + 40 * boundary G A ∧
    (¬ Light G col A → 630 * A.card ≤ 5 * A.card * A.card + 1026 * boundary G A)
lemma middle (col : G.Coloring (Fin 2)) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (no : long G 4) (cap : boundary G A ≤ 14) (sz : A.card ≤ 36) :
    (boundary G A = 13 → A.card ≤ 17) ∧ (boundary G A = 14 → A.card ≤ 24 ∨ 32 ≤ A.card) := by
  have check : ∀ t : Fin 37, ∀ b : Fin 15, t.val % 2 = b.val % 2 →
      ((b.val = 13 ∧ 18 ≤ t.val) ∨ (b.val = 14 ∧ 25 ≤ t.val ∧ t.val < 32)) →
      Fourteen.rulesOut 4 t.val b.val := by decide +kernel
  have h := check ⟨A.card,by omega⟩ ⟨boundary G A,by omega⟩ (Fourteen.parity reg A)
  have f : ¬ Fourteen.rulesOut 4 A.card (boundary G A) :=
    fun r => lt_irrefl _ (Fourteen.improveCut (S:=A) col reg no r)
  have never := mt h f
  simp only at never
  omega
lemma gaps (col : G.Coloring (Fin 2)) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (no : long G 4) (pb : PathBounds G col) (cap : boundary G A ≤ 14) (sz : A.card ≤ 24) :
    (boundary G A ≤ 13 → A.card ≤ 15) ∧ A.card ≤ 20 := by
  by_cases a : boundary G A ≤ 12
  · have := (gap col reg no a (by omega)).1
    omega
  have p := Fourteen.parity reg A
  have u := middle col reg no cap (by omega : A.card ≤ 36)
  by_contra! h
  have s : A.card = 17 ∧ boundary G A = 13 ∨ (A.card = 22 ∨ A.card = 24) ∧ boundary G A = 14 := by omega
  have deg : ∀ v ∈ A, 2 ≤ (nbr G A v).card := by
    intro v m
    by_contra! l
    have q := singleton_subset_iff.mpr m
    have z := splitCut reg q
    have y : boundary G {v} = 3 := by
      have u := boundary_eq reg {v}
      have empty : nbr G {v} v = ∅ := by ext w; simp [nbr]; rintro rfl; simp
      simpa [darts,empty] using u
    have edge : cross G {v} (A \ {v}) ≤ (nbr G A v).card := by
      simp only [cross,sum_singleton]
      exact card_le_card (filter_subset_filter _ sdiff_subset)
    have cheap : boundary G (A \ {v}) < boundary G A := by omega
    have w := card_sdiff_add_card_eq_card q
    rw [card_singleton] at w
    by_cases b : boundary G (A \ {v}) ≤ 12
    · have := (gap col reg no b (by omega)).1
      omega
    have := middle col reg no (by omega : boundary G (A \ {v}) ≤ 14) (by omega)
    omega
  have := (pb A deg).1
  rcases s with ⟨e,_⟩ | ⟨e|e,_⟩ <;> rw [e] at this <;> omega
theorem density_of_paths (col : G.Coloring (Fin 2)) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (no : long G 4) (pb : PathBounds G col) : Density G col := by
  constructor
  · intro B sm
    by_cases c : boundary G B ≤ 14
    · have s : B.card ≤ 24 := by
        unfold fits floorSize at sm
        split_ifs at sm <;> omega
      have := gaps col reg no pb c s
      by_cases d : boundary G B ≤ 12
      · have := gap col reg no d (by omega)
        omega
      omega
    omega
  · intro B h
    unfold fits floorSize at h
    by_cases t : B.card ≤ 36 ∧ boundary G B ≤ 14
    · have := middle col reg no t.2 t.1
      split_ifs at h <;> omega
    split_ifs at h <;> omega
  · intro B h lo hi sz deg
    by_contra b
    have a := (pb B deg).2 b
    have low : 32 ≤ B.card := by
      unfold fits floorSize at h
      by_cases t : B.card ≤ 36 ∧ boundary G B ≤ 14
      · have := middle col reg no t.2 t.1
        split_ifs at h <;> omega
      split_ifs at h <;> omega
    have check : ∀ v : Fin 84, 32 ≤ v.val →
        5*v.val*v.val + 1026*14 < 630*v.val ∧
        (37 ≤ v.val → 5*v.val*v.val + 1026*15 < 630*v.val) := by decide +kernel
    have t := check ⟨B.card,by omega⟩ low
    simp only at t
    unfold fits floorSize at h
    split_ifs at h <;> omega
end Mixed
end

-- TrailCore
noncomputable section
namespace Path15
open Finset SimpleGraph Classical Grove
variable {n k : ℕ} {G : SimpleGraph (Fin n)} {A : Finset (Fin n)}
abbrev Seq (V : Type) (k : ℕ) := Fin (k+1) → V
abbrev Route (n k : ℕ) := Seq (Fin n) k
def rev {V : Type} (f : Seq V k) : Seq V k := fun i => f i.rev
def trim {V : Type} (f : Seq V (k+1)) : Seq V k := fun i => f i.castSucc
def tip {V : Type} (f : Seq V k) := f (Fin.last k)
def ends (f : Route n k) := (f 0, tip f)
structure Walks (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (f : Route n k) : Prop where
  mem : ∀ i, f i ∈ A
  edge : ∀ i j, i.val+1=j.val → G.Adj (f i) (f j)
  step : ∀ i j, i.val+2=j.val → f i ≠ f j
def paths (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (k : ℕ) :=
  univ.filter (Walks G A (k:=k))
@[simp] lemma mem_paths {f : Route n k} : f ∈ paths G A k ↔ Walks G A f := by simp [paths]
variable {f : Route n k}
lemma Walks.reverse (w : Walks G A f) : Walks G A (rev f) :=
  ⟨fun _ => w.mem _,fun i j e => (w.edge j.rev i.rev (by simp only [Fin.val_rev];omega)).symm,
    fun i j e => (w.step j.rev i.rev (by simp only [Fin.val_rev];omega)).symm⟩
lemma rev_rev {V : Type} (g : Seq V k) : rev (rev g) = g := by ext i; simp [rev]
lemma sum_rev (F : Route n k → ℤ) :
    ∑ f ∈ paths G A k, F (rev f) = ∑ f ∈ paths G A k, F f :=
  sum_bij' (fun f _ => rev f) (fun f _ => rev f)
    (fun _ m => mem_paths.mpr (mem_paths.mp m).reverse)
    (fun _ m => mem_paths.mpr (mem_paths.mp m).reverse)
    (fun f _ => rev_rev f) (fun f _ => rev_rev f) (fun _ _ => rfl)
def nexts (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (f : Route n k) :=
  if h : k=0 then nbr G A (tip f)
  else (nbr G A (tip f)).erase (f ⟨k-1, by omega⟩)
lemma cutWalk {u : Route n (k+1)} (w : Walks G A u) : Walks G A (trim u) :=
  ⟨fun _ => w.mem _,fun i j => w.edge i.castSucc j.castSucc,
    fun i j => w.step i.castSucc j.castSucc⟩
lemma closeWalk {u : Route n (k+1)} (w : Walks G A u) : tip u ∈ nexts G A (trim u) := by
  have nh : tip u ∈ nbr G A (tip (trim u)) :=
    mem_filter.mpr ⟨w.mem _,w.edge _ _ rfl⟩
  unfold nexts
  split
  · exact nh
  · exact mem_erase.mpr ⟨(w.step _ _ (by simp;omega)).symm,nh⟩
def append (f : Route n k) (v : Fin n) : Route n (k+1) := Fin.snoc f v
@[simp] lemma trim_append (u : Route n k) (v : Fin n) : trim (append u v) = u := by
  funext i; simp [trim,append]
@[simp] lemma tip_append (u : Route n k) (v : Fin n) : tip (append u v) = v := by
  simp [tip,append]
lemma extend {v : Fin n} (w : Walks G A f) (m : v ∈ nexts G A f) :
    Walks G A (append f v) := by
  have ne : v ∈ nbr G A (tip f) := by
    unfold nexts at m
    split at m
    · exact m
    · exact (mem_erase.mp m).2
  obtain ⟨av,ev⟩ := mem_filter.mp ne
  constructor
  · intro i
    cases i using Fin.lastCases with
    | last => simpa [append]
    | cast j => simpa [append] using w.mem j
  · intro i j h
    cases i using Fin.lastCases with
    | last => simp at h;omega
    | cast i =>
      cases j using Fin.lastCases with
      | last =>
        have a : i = Fin.last k := Fin.ext (by simp at h ⊢;omega)
        simpa [append,a,tip] using ev
      | cast j => simpa [append] using w.edge i j h
  · intro i j h
    cases i using Fin.lastCases with
    | last => simp at h;omega
    | cast i =>
      cases j using Fin.lastCases with
      | last =>
        simp at h
        unfold nexts at m
        split at m
        · omega
        · have e := (mem_erase.mp m).1
          have a : i = (⟨k-1,by omega⟩ : Fin (k+1)) := Fin.ext (by simp;omega)
          simp only [append, Fin.snoc_castSucc,Fin.snoc_last];rw [a];exact e.symm
      | cast j => simpa [append] using w.step i j h
lemma grow (F : Route n k → ℤ) :
    (∑ u ∈ paths G A (k+1), F (trim u)) =
      ∑ u ∈ paths G A k, (nexts G A u).card * F u := by
  have h : (∑ u ∈ paths G A (k+1), F (trim u)) =
      ∑ u ∈ paths G A k, ∑ _v ∈ nexts G A u, F u := by
    rw [sum_sigma']
    refine sum_bij' (fun u _ => ⟨trim u,tip u⟩) (fun u _ => append u.1 u.2) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    · intro u m
      exact mem_sigma.mpr ⟨mem_paths.mpr (cutWalk (mem_paths.mp m)),closeWalk (mem_paths.mp m)⟩
    · intro u m
      exact mem_paths.mpr (extend (mem_paths.mp (mem_sigma.mp m).1) (mem_sigma.mp m).2)
    · intro u _
      exact Fin.snoc_init_self u
    · rintro ⟨u,v⟩ _
      simp
  simpa using h
end Path15
end

-- TrailUnique
noncomputable section
namespace Path15
open Finset SimpleGraph Classical Grove
variable {n k j : ℕ} {G : SimpleGraph (Fin n)} {A B : Finset (Fin n)}
variable {f : Route n k} {g : Route n j}
lemma insidePath (w : Walks G A f) (s : ∀ i, f i ∈ B) (acy : (inside G B).IsAcyclic) :
    ∃ p : (inside G B).Walk (f 0) (tip f), p.IsPath ∧ p.support = List.ofFn f := by
  induction k with
  | zero =>
    have eq : tip f = f 0 := rfl
    rw [eq]
    exact ⟨.nil,.nil,by simp [List.ofFn_succ]⟩
  | succ k ih =>
    let t : Route n k := fun i => f i.succ
    have tw : Walks G A t := ⟨fun _ => w.mem _,fun i j e =>
      w.edge i.succ j.succ (by simp;omega),fun i j e => w.step i.succ j.succ (by simp;omega)⟩
    obtain ⟨p,h,supp⟩ := ih tw (fun _ => s _)
    have edge : (inside G B).Adj (f 0) (t 0) := ⟨w.edge _ _ rfl,s _,s _⟩
    have fresh : f 0 ∉ p.support := by
      intro m
      have z := acy.eq_snd_of_adj_start h edge.symm m
      cases k with
      | zero => rw [supp,List.ofFn_succ] at m; simp at m;exact edge.ne m
      | succ k =>
        have a : p.snd = t (Fin.succ 0) := by
          have b : p.support[1]? = some (t (Fin.succ 0)) := by
            rw [supp,List.ofFn_succ,List.ofFn_succ];rfl
          have aux {a b c : Fin n} (r : (inside G B).Walk a b)
              (e : r.support[1]? = some c) : r.snd = c := by
            cases r with
            | nil => simp at e
            | cons e1 r => cases r <;> simpa [SimpleGraph.Walk.snd] using e
          exact aux p b
        exact w.step 0 (Fin.succ (Fin.succ 0)) rfl (z.trans a)
    exact ⟨.cons edge p,h.cons fresh,by change f 0 :: p.support = _;rw [supp,List.ofFn_succ (f:=f)]⟩
lemma insideEq (a : Walks G A f) (b : Walks G A g)
    (s : ∀ i, f i ∈ B) (u : ∀ i, g i ∈ B) (acy : (inside G B).IsAcyclic)
    (e : ends f = ends g) : List.ofFn f = List.ofFn g := by
  obtain ⟨p,hp,pf⟩ := insidePath a s acy
  obtain ⟨q,hq,qg⟩ := insidePath b u acy
  have aux {x y z t : Fin n} (p : (inside G B).Walk x y) (q : (inside G B).Walk z t)
      (hp : p.IsPath) (hq : q.IsPath) (e : (x,y) = (z,t)) : p.support = q.support := by
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact congrArg (fun r : (inside G B).Path x y => r.val.support)
      ((acy.subsingleton_path x y).elim ⟨p,hp⟩ ⟨q,hq⟩)
  exact pf.symm.trans ((aux p q hp hq e).trans qg)
lemma smallEnds (col : G.Coloring (Fin 2)) (no : long G 4)
    (a : Walks G A f) (b : Walks G A g)
    (e : ends f = ends g) (small : k+j≤8) (kp : 0<k) :
    List.ofFn f = List.ofFn g := by
  let F := univ.image f
  let U := univ.image g
  have sf (i) : f i ∈ F := mem_image_of_mem f (mem_univ i)
  have ug (i) : g i ∈ U := mem_image_of_mem g (mem_univ i)
  have inter : (F ∩ U).Nonempty :=
    ⟨_,mem_inter.mpr ⟨sf 0,(Prod.mk.inj e).1.symm ▸ ug 0⟩⟩
  have count : (F ∪ U).card ≤ 2*4+1 := by
    have ca : F.card≤k+1 := by simpa using (card_image_le (s:=univ) (f:=f))
    have cb : U.card≤j+1 := by simpa using (card_image_le (s:=univ) (f:=g))
    have d : 2 ≤ (F ∩ U).card := by
      have ne : f 0 ≠ tip f := by
        intro bad
        let r : Route n 0 := fun _ => f 0
        have wr : Walks G A r := ⟨fun _ => a.mem _, fun i j h => by omega,fun i j h => by omega⟩
        have eq : ends f = ends r := Prod.ext rfl bad.symm
        have ac : (inside G F).IsAcyclic :=
          forest_of_no_ring col (k:=4) (no F) _ Subset.rfl (by omega)
        have len := congrArg List.length (insideEq a wr sf (fun _ => sf 0) ac eq)
        simp at len;omega
      exact one_lt_card.mpr ⟨f 0,mem_inter.mpr ⟨sf 0,(Prod.mk.inj e).1.symm ▸ ug 0⟩,tip f,by
          exact mem_inter.mpr ⟨sf (Fin.last k),show tip f ∈ U by rw [(Prod.mk.inj e).2];exact ug _⟩,
          ne⟩
    have := card_union_add_card_inter F U
    omega
  apply insideEq a b (fun i => mem_union_left U (sf i)) (fun i => mem_union_right F (ug i)) _ e
  exact forest_of_no_ring col (k:=4) (no (F∪U)) _ Subset.rfl count
end Path15
end

-- TrailRound
noncomputable section
namespace Path15
open Finset SimpleGraph Classical Grove
variable {n : ℕ} {G : SimpleGraph (Fin n)} {A : Finset (Fin n)} {V : Type}
abbrev Wheel (V : Type) := Fin 10 → V
def fw (i : Fin 6) : Fin 10 := ⟨i.val,by omega⟩
def bw (i : Fin 6) : Fin 10 := -(fw i)
def forth (z : Wheel V) : Seq V 5 := fun i => z (fw i)
def back (z : Wheel V) : Seq V 5 := fun i => z (bw i)
def arc (p q : Seq V 5) : Wheel V :=
  fun i => if h : i.val ≤ 5 then p ⟨i.val,by omega⟩ else q ⟨10-i.val,by omega⟩
lemma forth_arc (p q : Seq V 5) : forth (arc p q) = p := by
  funext i;fin_cases i <;> rfl
lemma back_arc {p q : Route n 5} (e : ends p = ends q) : back (arc p q) = q := by
  funext i;fin_cases i
  · exact (Prod.mk.inj e).1
  all_goals first | rfl | exact (Prod.mk.inj e).2
lemma arc_self (z : Wheel V) : arc (forth z) (back z) = z := by
  funext i;fin_cases i <;> rfl
structure Around (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (z : Wheel (Fin n)) : Prop where
  mem : ∀ i, z i ∈ A
  edge : ∀ i, G.Adj (z i) (z (i+1))
  inj : Function.Injective z
variable {z : Wheel (Fin n)} {p q : Route n 5}
lemma Around.first (a : Around G A z) : Walks G A (forth z) := by
  refine ⟨fun _ => a.mem _,?_,?_⟩
  · intro i j e
    have eq : fw j = fw i+1 := Fin.ext (by simp [fw, Fin.val_add];omega)
    unfold forth;rw [eq]; exact a.edge _
  intro i j h e
  have := congrArg Fin.val (a.inj e)
  simp [fw] at this;omega
lemma Around.second (a : Around G A z) : Walks G A (back z) := by
  refine ⟨fun _ => a.mem _,?_,?_⟩
  · intro i j e
    have eq : bw i = bw j+1 := by
      have h : fw j = fw i+1 := Fin.ext (by simp [fw, Fin.val_add];omega)
      unfold bw;rw [h]; exact (show ∀ x : Fin 10, -x = -(x+1)+1 by decide) _
    unfold back;rw [eq]; exact (a.edge _).symm
  intro i j h e
  have eq : fw i = fw j := neg_injective (a.inj e)
  have := congrArg Fin.val eq
  simp [fw] at this;omega
lemma Around.different (a : Around G A z) : forth z ≠ back z :=
  fun e => (show fw 1 ≠ bw 1 by decide) (a.inj (congrFun e 1))
lemma paired (col : G.Coloring (Fin 2)) (no : long G 4)
    (a : Walks G A p) (b : Walks G A q) (e : ends p = ends q) (ne : p ≠ q) :
    Around G A (arc p q) := by
  let z := arc p q
  have f : forth z = p := forth_arc p q
  have g : back z = q := back_arc e
  have i : Function.Injective z := by
    by_contra h
    let B := univ.image z
    have m : ∀ u, z u ∈ B := fun u => mem_image_of_mem z (mem_univ u)
    have sz : B.card ≤ 2*4+1 := by
      have hi : B.card ≤ 10 := by simpa using (card_image_le (s:=univ) (f:=z))
      by_contra! h'
      have h'' : (univ.image z).card = (univ : Finset (Fin 10)).card := by simpa using (show B.card = 10 by omega)
      exact h (fun _ _ => card_image_iff.mp h'' (mem_univ _) (mem_univ _))
    exact ne (List.ofFn_injective (insideEq a b (fun u => by rw [←f];exact m _)
      (fun u => by rw [←g];exact m _) (forest_of_no_ring col (k:=4) (no B) _ Subset.rfl sz) e))
  have a' : Walks G A (forth z) := f.symm ▸ a
  have b' : Walks G A (back z) := g.symm ▸ b
  refine ⟨?_,?_,i⟩
  · intro u;change z u ∈ A
    fin_cases u
    · exact a'.mem 0
    · exact a'.mem 1
    · exact a'.mem 2
    · exact a'.mem 3
    · exact a'.mem 4
    · exact a'.mem 5
    · exact b'.mem 4
    · exact b'.mem 3
    · exact b'.mem 2
    · exact b'.mem 1
  intro u;change G.Adj (z u) (z (u+1))
  fin_cases u
  · exact a'.edge 0 1 rfl
  · exact a'.edge 1 2 rfl
  · exact a'.edge 2 3 rfl
  · exact a'.edge 3 4 rfl
  · exact a'.edge 4 5 rfl
  · exact (b'.edge 4 5 rfl).symm
  · exact (b'.edge 3 4 rfl).symm
  · exact (b'.edge 2 3 rfl).symm
  · exact (b'.edge 1 2 rfl).symm
  · exact (b'.edge 0 1 rfl).symm
end Path15
end

-- TrailCharge
noncomputable section
namespace Path15
open Finset SimpleGraph Classical Grove
variable {n k : ℕ} {G : SimpleGraph (Fin n)} {A B : Finset (Fin n)} {V : Type}
def mark (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (v : Fin n) : Bool :=
  decide ((nbr G A v).card = 2)
def heavy (w : Wheel Bool) : Prop :=
  3 ≤ (univ.filter fun i : Fin 10 => i.val%2=0 ∧ w i=true).card ∨
  3 ≤ (univ.filter fun i : Fin 10 => i.val%2=1 ∧ w i=true).card
def rot (z : Wheel V) (i : Fin 10) : Wheel V := fun j => z (i+j)
def degreeB (v : Bool) : ℤ := if v then 2 else 3
def potential (k : ℕ) (f : Seq Bool k → ℤ) (w : Seq Bool k) : ℤ :=
  (degreeB (tip w) - (if k=0 then 0 else 1)) * f w
def arrive (k : ℕ) (f : Seq Bool k → ℤ) (w : Seq Bool (k+1)) : ℤ :=
  2 * (f (trim w) + f (trim (rev w)))
def agree (w u : Seq Bool 5) : Prop := w 0 = u 0 ∧ tip w = tip u
structure Price (light : Bool) (x y s : ℤ) where
  cost : (k : ℕ) → Seq Bool k → ℤ
  extra : Seq Bool 5 → Seq Bool 5 → ℤ
  scale : 0 ≤ s
  base : ∀ w : Seq Bool 0, (if w 0 then y else x) ≤ potential 0 (cost 0) w
  step : ∀ k ≤ 3, ∀ w : Seq Bool (k+1),
    arrive k (cost k) w ≤ 2*(potential (k+1) (cost (k+1)) w +
      potential (k+1) (cost (k+1)) (rev w)) + (if k%2=0 then 4*s else 0)
  one : ∀ w, arrive 4 (cost 4) w ≤ 4*s
  two : ∀ w u, agree w u → arrive 4 (cost 4) w + arrive 4 (cost 4) u +
    extra w u + extra u w ≤ 4*s
  three : ∀ w u v, agree w u → agree w v → w 0 = false → tip w = false →
    arrive 4 (cost 4) w + arrive 4 (cost 4) u + arrive 4 (cost 4) v +
    extra w u + extra u w + extra w v + extra v w + extra u v + extra v u ≤ 4*s
  rotation : ∀ z : Wheel Bool, (light = true → heavy z) →
    0 ≤ ∑ i : Fin 10, extra (forth (rot z i)) (back (rot z i))
lemma markCost (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (deg : ∀ v ∈ A, 2 ≤ (nbr G A v).card) {v : Fin n} (m : v ∈ A) :
    degreeB (mark G A v) = ((nbr G A v).card : ℤ) := by
  have a := degreeSplit reg A v
  have h := deg v m
  simp [degreeB,mark]
  split <;> omega
lemma growCost (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (deg : ∀ v ∈ A, 2 ≤ (nbr G A v).card) (f : Seq Bool k → ℤ) :
    (∑ u ∈ paths G A (k+1), arrive k f (mark G A ∘ u)) =
      4 * ∑ u ∈ paths G A k, potential k f (mark G A ∘ u) := by
  let F (u : Route n (k+1)) := f (mark G A ∘ trim u)
  change (∑ u ∈ paths G A (k+1), 2*(F u + F (rev u))) = _
  rw [←mul_sum,sum_add_distrib,sum_rev,←two_mul,←mul_assoc]
  have e : (∑ u ∈ paths G A (k+1), F u) = ∑ u ∈ paths G A k, potential k f (mark G A ∘ u) := by
    refine (grow (G:=G) (A:=A) (k:=k) (fun u => f (mark G A ∘ u))).trans ?_
    apply sum_congr rfl
    intro u m
    have a := mem_paths.mp m
    unfold potential
    change _ = (degreeB (mark G A (tip u)) - _) * _
    rw [markCost reg deg (v:=tip u) (a.mem _)]
    congr 1
    unfold nexts
    split
    · simp
    next h =>
      have y : u ⟨k-1,by omega⟩ ∈ nbr G A (tip u) :=
        mem_filter.mpr ⟨a.mem _,(a.edge _ _ (by simp;omega)).symm⟩
      rw [card_erase_of_mem y]
      have := deg _ (a.mem (Fin.last k))
      unfold tip;omega
  rw [e];norm_num
end Path15
end

-- TrailLight
noncomputable section
namespace Path15
open Finset SimpleGraph Classical Grove
variable {n : ℕ} {G : SimpleGraph (Fin n)} {A : Finset (Fin n)} {z : Wheel (Fin n)}
lemma Around.spin (a : Around G A z) (i : Fin 10) : Around G A (rot z i) :=
  ⟨fun _ => a.mem _,fun j => by simpa [rot,add_assoc] using a.edge (i+j),
    fun _ _ e => add_left_cancel (a.inj e)⟩
lemma Around.colour (a : Around G A z) (col : G.Coloring (Fin 2)) (i : Fin 10) :
    col (z i) = col (z 0) ↔ i.val%2=0 := by
  have h (m : ℕ) (u : m<10) : col (z ⟨m,u⟩) = col (z 0) ↔ m%2=0 := by
    induction m with
    | zero => simp
    | succ m ih =>
      have t := ih (by omega)
      have e := col.valid (a.edge ⟨m,by omega⟩)
      rw [show (⟨m,by omega⟩ : Fin 10)+1 = ⟨m+1,u⟩ from Fin.ext (by simp [Fin.val_add];omega)] at e
      omega
  exact h i i.isLt
lemma Around.heavy (a : Around G A z) (col : G.Coloring (Fin 2))
    (reg : ∀ x, (G.neighborSet x).ncard = 3) (no : long G 4)
    (deg : ∀ v ∈ A, 2 ≤ (nbr G A v).card)
    (bad : ¬ Mixed.Light G col A) : heavy (mark G A ∘ z) := by
  let S := univ.image z
  let f : Fin 10 ↪ Fin n := ⟨z,a.inj⟩
  have anchor : Anchored G S 5 := by
    obtain ⟨l,r⟩ := clean (f:=f) (S:=S) (by decide) reg a.edge
      (fun i h => by by_contra! p;exact no _ _ (by omega) h) rfl
    exact ⟨by simp [S,card_image_of_injective _ a.inj],⟨inferInstance,f,rfl,a.edge⟩,l,r⟩
  have sub : S ⊆ A := image_subset_iff.mpr (fun _ _ => a.mem _)
  by_contra few
  apply bad
  refine ⟨S,anchor,sub,?_⟩
  intro i
  let R := roots G col i S \ A
  have miss (r) (m : r ∈ R) :
      ∃ j, col (z j) ≠ i ∧ mark G A (z j) = true ∧ G.Adj (z j) r := by
    obtain ⟨root,out⟩ := mem_sdiff.mp m
    obtain ⟨_,ri,x,xs,e⟩ := root_mem root
    obtain ⟨j,_,rfl⟩ := mem_image.mp xs
    refine ⟨j,fun h => col.valid e (ri.trans h.symm),?_,e.symm⟩
    have low : 1 ≤ (nbr G Aᶜ (z j)).card := card_pos.mpr
      ⟨r,mem_filter.mpr ⟨mem_compl.mpr out,e.symm⟩⟩
    have := degreeSplit reg A (z j)
    have := deg _ (a.mem j)
    simp [mark];omega
  let idx (r) := if h : r ∈ R then (miss r h).choose else 0
  have hi {r} (m : r ∈ R) :
      col (z (idx r)) ≠ i ∧ mark G A (z (idx r)) = true ∧ G.Adj (z (idx r)) r := by
    simpa [idx,m] using (miss r m).choose_spec
  let p := if col (z 0) = i then 1 else 0
  have h : R.card ≤ (univ.filter fun j : Fin 10 => j.val%2=p ∧ (mark G A ∘ z) j=true).card := by
    apply card_le_card_of_injOn idx
    · intro r m
      have g := hi m
      refine mem_filter.mpr ⟨mem_univ _,?_,g.2.1⟩
      have := a.colour col (idx r)
      unfold p;split <;> omega
    intro u hu v hv eq
    have e := (hi hu).2.2
    rw [eq] at e
    have x : z (idx v) ∈ S := mem_image_of_mem _ (mem_univ _)
    exact anchor.indep e (hi hv).2.2
      (fun h => (root_mem (mem_sdiff.mp hu).1).1 (h.mp x))
      (fun h => (root_mem (mem_sdiff.mp hv).1).1 (h.mp x))
  have card : R.card ≤ 2 := by
    by_contra! ge
    apply few
    unfold p at h
    split at h
    · exact Or.inr (le_trans (show 3 ≤ R.card by omega) h)
    · exact Or.inl (le_trans (show 3 ≤ R.card by omega) h)
  have := card_sdiff_add_card_inter (roots G col i S) A
  rw [Direct20.rootCount col i reg anchor] at this
  unfold R at card;omega
end Path15
end

-- TrailRotate
noncomputable section
namespace Path15
open Finset SimpleGraph Classical Grove
variable {n : ℕ} {G : SimpleGraph (Fin n)} {A : Finset (Fin n)}
variable {z : Wheel (Fin n)} {b : Bool} {x y s : ℤ}
def circles (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) : Finset (Wheel (Fin n)) :=
  univ.filter (Around G A)
@[simp] lemma mem_circles : z ∈ circles G A ↔ Around G A z := by simp [circles]
lemma rotate_sum (F : Wheel (Fin n) → ℤ) (i : Fin 10) :
    (∑ z ∈ circles G A, F (rot z i)) = ∑ z ∈ circles G A, F z := by
  refine sum_bij' (fun z _ => rot z i) (fun z _ => rot z (-i))
    (fun z m => mem_circles.mpr ((mem_circles.mp m).spin i))
    (fun z m => mem_circles.mpr ((mem_circles.mp m).spin (-i))) ?_ ?_ (fun _ _ => rfl)
  · intro v _; funext j; simp [rot]
  · intro v _; funext j; simp [rot]
def pairedCost (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (P : Price b x y s) (p q : Route n 5) :=
    P.extra (mark G A ∘ p) (mark G A ∘ q)
lemma rotates (P : Price b x y s) (col : G.Coloring (Fin 2))
    (reg : ∀ x, (G.neighborSet x).ncard = 3) (no : long G 4)
    (deg : ∀ v ∈ A, 2 ≤ (nbr G A v).card)
    (bad : b=true → ¬ Mixed.Light G col A) :
    0 ≤ ∑ z ∈ circles G A, pairedCost G A P (forth z) (back z) := by
  let F (z : Wheel (Fin n)) := pairedCost G A P (forth z) (back z)
  have h : 0 ≤ ∑ z ∈ circles G A, ∑ i : Fin 10, F (rot z i) :=
    sum_nonneg fun z m => P.rotation (mark G A ∘ z)
      (fun hb => (mem_circles.mp m).heavy col reg no deg (bad hb))
  rw [sum_comm] at h
  simp_rw [rotate_sum] at h
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  change 0 ≤ ∑ z ∈ circles G A, F z
  omega
def others (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (p : Route n 5) :=
  (paths G A 5).filter (fun q => ends p = ends q ∧ p ≠ q)
lemma correction (P : Price b x y s) (col : G.Coloring (Fin 2))
    (reg : ∀ x, (G.neighborSet x).ncard = 3) (no : long G 4)
    (deg : ∀ v ∈ A, 2 ≤ (nbr G A v).card)
    (bad : b=true → ¬ Mixed.Light G col A) :
    0 ≤ ∑ p ∈ paths G A 5, ∑ q ∈ others G A p, pairedCost G A P p q := by
  refine (rotates P col reg no deg bad).trans (le_of_eq ?_)
  rw [sum_sigma']
  refine sum_bij (fun z _ => ⟨forth z,back z⟩) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro z hz
    have a := mem_circles.mp hz
    exact mem_sigma.mpr ⟨mem_paths.mpr a.first, mem_filter.mpr
      ⟨mem_paths.mpr a.second,rfl,a.different⟩⟩
  · intro z _ w _ h
    have l := congrArg Sigma.fst h
    have r := congrArg (fun u : Sigma fun _ : Route n 5 => Route n 5 => u.snd) h
    exact (arc_self z).symm.trans ((congrArg₂ arc l r).trans (arc_self w))
  rintro ⟨p,q⟩ m
  obtain ⟨a,c⟩ := mem_sigma.mp m
  obtain ⟨d,e,f⟩ := mem_filter.mp c
  refine ⟨arc p q,mem_circles.mpr (paired col no (mem_paths.mp a) (mem_paths.mp d) e f),?_⟩
  simp only [forth_arc,back_arc (p:=p) (q:=q) e]
end Path15
end

-- TrailBins
noncomputable section
namespace Path15
open Finset SimpleGraph Classical Grove
variable {n k : ℕ} {G : SimpleGraph (Fin n)} {A : Finset (Fin n)} {b : Bool} {x y s : ℤ}
def bin (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (k : ℕ) (u : Fin n × Fin n) :=
  (paths G A k).filter (fun p => ends p = u)
variable {u : Fin n × Fin n} {p q : Route n 5}
lemma monoEnds (col : G.Coloring (Fin 2)) (no : long G 4)
    (S : Finset (Route n 5)) (w : ∀ p ∈ S, Walks G A p ∧ ends p=u) :
    S.card ≤ (nbr G A u.1).card := by
  apply card_le_card_of_injOn (fun p => p 1)
  · intro p a
    obtain ⟨wp,e⟩ := w p a
    rw [←e]
    exact mem_filter.mpr ⟨wp.mem 1,wp.edge 0 1 rfl⟩
  intro p a q h e
  obtain ⟨wp,ep⟩ := w p a
  obtain ⟨wq,eq⟩ := w q h
  by_contra ne
  exact (show (1:Fin 10)≠9 by decide)
    ((paired col no wp wq (ep.trans eq.symm) ne).inj (a₁:=1) (a₂:=9) e)
lemma capEnds (col : G.Coloring (Fin 2)) (no : long G 4) :
    (bin G A 5 u).card ≤ (nbr G A u.1).card ∧ (bin G A 5 u).card ≤ (nbr G A u.2).card := by
  have a (p) (m : p ∈ bin G A 5 u) := mem_filter.mp m
  refine ⟨monoEnds col no _ (fun p m => ⟨mem_paths.mp (a p m).1,(a p m).2⟩),?_⟩
  let S := (bin G A 5 u).image rev
  have size : S.card = (bin G A 5 u).card := card_image_of_injective _ fun _ _ e =>
    (rev_rev _).symm.trans ((congrArg rev e).trans (rev_rev _))
  rw [←size]
  apply monoEnds (u:=(u.2,u.1)) col no
  intro p m
  obtain ⟨q,h,rfl⟩ := mem_image.mp m
  exact ⟨(mem_paths.mp (a q h).1).reverse,by rw [←(a q h).2];simp [ends,tip,rev]⟩
def due (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (P : Price b x y s) (p : Route n 5) :=
    arrive 4 (P.cost 4) (mark G A ∘ p) + ∑ q ∈ others G A p, pairedCost G A P p q
set_option maxHeartbeats 1300000 in
lemma chargeBound (P : Price b x y s) (col : G.Coloring (Fin 2))
    (no : long G 4) (reg : ∀ x, (G.neighborSet x).ncard = 3) :
    ∑ p ∈ bin G A 5 u, due G A P p ≤ 4*s := by
  let B := bin G A 5 u
  let w (p : Route n 5) := mark G A ∘ p
  let E (p q : Route n 5) := P.extra (w p) (w q)
  let W (p : Route n 5) := arrive 4 (P.cost 4) (w p)
  have ex (p) (m : p ∈ B) : ends p = u := (mem_filter.mp m).2
  have co (p q) (mp : p ∈ B) (mq : q ∈ B) : agree (w p) (w q) := by
    obtain ⟨a,c⟩ := Prod.mk.inj ((ex p mp).trans (ex q mq).symm)
    exact ⟨congrArg (mark G A) a,congrArg (mark G A) c⟩
  have eq (p) (m : p ∈ B) : others G A p = B.erase p := by
    ext q
    simp [others,B,bin,ex p m,eq_comm,and_comm,and_assoc]
  have rewrite : (∑ p ∈ B, due G A P p) = ∑ p ∈ B, (W p + ∑ q ∈ B.erase p, E p q) :=
    sum_congr rfl fun p m => by unfold due;rw [eq p m];rfl
  change (∑ p ∈ B, due G A P p) ≤ _
  rw [rewrite]
  have r (v) : (nbr G A v).card ≤ 3 := by have := degreeSplit reg A v;omega
  have c := capEnds (A:=A) (u:=u) col no
  change B.card ≤ _ ∧ B.card ≤ _ at c
  have cases : B.card=0 ∨ B.card=1 ∨ B.card=2 ∨ B.card=3 := by have := r u.1;omega
  rcases cases with h|h|h|h
  · rw [card_eq_zero.mp h,sum_empty];have := P.scale;omega
  · obtain ⟨p,hp⟩ := card_eq_one.mp h
    simpa [hp,W] using P.one (w p)
  · obtain ⟨p,q,d,e⟩ := card_eq_two.mp h
    have z := P.two (w p) (w q) (co p q (by simp [e]) (by simp [e]))
    rw [e]
    simp [d,d.symm]
    change W p+W q+E p q+E q p≤_ at z
    omega
  · obtain ⟨p,q,t,d,f,g,e⟩ := card_eq_three.mp h
    have mp : p ∈ B := by simp [e]
    have a : w p 0 = false ∧ tip (w p) = false := by
      have l := congrArg Prod.fst (ex p mp)
      have v := congrArg Prod.snd (ex p mp)
      change p 0 = _ at l
      change tip p = _ at v
      change mark G A (p 0) = _ ∧ mark G A (tip p) = _
      rw [l,v];simp [mark];omega
    have z := P.three (w p) (w q) (w t) (co p q mp (by simp [e])) (co p t mp (by simp [e])) a.1 a.2
    rw [e]
    simp [d,d.symm,f,f.symm,g,g.symm]
    change W p+W q+W t+E p q+E q p+E p t+E t p+E q t+E t q ≤ _ at z
    omega
end Path15
end

-- TrailPack
noncomputable section
namespace Path15
open Finset SimpleGraph Classical Grove
variable {n k : ℕ} {G : SimpleGraph (Fin n)} {A : Finset (Fin n)} {b : Bool} {x y s : ℤ}
def targets (G : SimpleGraph (Fin n)) (col : G.Coloring (Fin 2)) (A : Finset (Fin n)) :=
  (A ×ˢ A).filter (fun u => col u.1 ≠ col u.2)
lemma targetCount (col : G.Coloring (Fin 2)) :
    2*(targets G col A).card ≤ A.card*A.card := by
  let L := A.filter (fun v => col v = 0)
  let R := A.filter (fun v => ¬ col v = 0)
  have size : L.card+R.card=A.card := card_filter_add_card_filter_not _
  have split : targets G col A ⊆ (L ×ˢ R) ∪ (R ×ˢ L) := by
    rintro ⟨i,j⟩ h
    obtain ⟨m,e⟩ := mem_filter.mp h
    obtain ⟨l,r⟩ := mem_product.mp m
    change col i ≠ col j at e
    simp [L,R,l,r]
    omega
  have cmp := (card_le_card split).trans (card_union_le _ _)
  rw [card_product,card_product] at cmp
  nlinarith [sq_nonneg ((L.card:ℤ)-R.card)]
lemma reaches (col : G.Coloring (Fin 2)) (odd : k%2=1)
    (p : Route n k) (m : p ∈ paths G A k) : ends p ∈ targets G col A := by
  have w := mem_paths.mp m
  have h (i : ℕ) (u : i<k+1) : col (p ⟨i,u⟩) = col (p 0) ↔ i%2=0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      have t := ih (by omega)
      have e := col.valid (w.edge ⟨i,by omega⟩ ⟨i+1,u⟩ rfl)
      omega
  refine mem_filter.mpr ⟨mem_product.mpr ⟨w.mem _,w.mem _⟩,?_⟩
  exact fun e => (show k%2≠0 by omega) ((h k (by omega)).mp e.symm)
lemma mass (col : G.Coloring (Fin 2)) (odd : k%2=1) (F : Route n k → ℤ) :
    (∑ u ∈ targets G col A, ∑ p ∈ bin G A k u, F p) = ∑ p ∈ paths G A k, F p :=
  sum_fiberwise_of_maps_to (g:=ends) (reaches col odd) F
lemma target_bound (P : Price b x y s) (col : G.Coloring (Fin 2))
    (no : long G 4) (reg : ∀ x, (G.neighborSet x).ncard = 3) (u : Fin n × Fin n) :
    (∑ _p ∈ bin G A 1 u, 4*s) + (∑ _p ∈ bin G A 3 u, 4*s) +
    (∑ p ∈ bin G A 5 u, due G A P p) ≤ 4*s := by
  have vanish {k j : ℕ} (p : Route n k) (m : p ∈ bin G A k u)
      (less : k < j) (sum : k+j≤8) (kp : 0<k) : bin G A j u = ∅ := by
    apply eq_empty_of_forall_notMem
    intro q r
    obtain ⟨a,e⟩ := mem_filter.mp m
    obtain ⟨b,t⟩ := mem_filter.mp r
    have := congrArg List.length (smallEnds col no (mem_paths.mp a) (mem_paths.mp b)
      (e.trans t.symm) sum kp)
    simp at this;omega
  have low {k : ℕ} (kp : 0<k) (sum : k+k≤8) : (bin G A k u).card ≤ 1 := by
    apply card_le_one.mpr
    intro p m q r
    obtain ⟨a,e⟩ := mem_filter.mp m
    obtain ⟨b,t⟩ := mem_filter.mp r
    exact List.ofFn_injective (smallEnds col no (mem_paths.mp a) (mem_paths.mp b)
      (e.trans t.symm) sum kp)
  rcases (bin G A 1 u).eq_empty_or_nonempty with h|⟨p,h⟩
  · rw [h,sum_empty,zero_add]
    rcases (bin G A 3 u).eq_empty_or_nonempty with h|⟨p,h⟩
    · rw [h,sum_empty,zero_add]
      exact chargeBound P col no reg
    rw [vanish (j:=5) p h (by decide) (by decide) (by decide),sum_empty,add_zero]
    have m : (bin G A 3 u).card=1 := le_antisymm (low (by decide) (by decide)) (card_pos.mpr ⟨p,h⟩)
    simp [m]
  rw [vanish (j:=5) p h (by decide) (by decide) (by decide),
    vanish (j:=3) p h (by decide) (by decide) (by decide)]
  have m : (bin G A 1 u).card=1 := le_antisymm (low (by decide) (by decide)) (card_pos.mpr ⟨p,h⟩)
  simp [m]
lemma upper (P : Price b x y s) (col : G.Coloring (Fin 2))
    (reg : ∀ x, (G.neighborSet x).ncard = 3) (no : long G 4)
    (deg : ∀ v ∈ A, 2 ≤ (nbr G A v).card)
    (bad : b=true → ¬ Mixed.Light G col A) :
    (∑ _p ∈ paths G A 1, 4*s) + (∑ _p ∈ paths G A 3, 4*s) +
    (∑ p ∈ paths G A 5, arrive 4 (P.cost 4) (mark G A ∘ p)) ≤ 2*s*A.card*A.card := by
  have q := sum_le_sum (s:=targets G col A) (fun u _ => target_bound (A:=A) P col no reg u)
  rw [sum_add_distrib,sum_add_distrib,mass col (by decide),mass col (by decide),mass col (by decide)] at q
  simp only [due,sum_add_distrib] at q
  have z := correction P col reg no deg bad
  have cap := targetCount (A:=A) col
  have t : 2*(targets G col A).card*(2*s) ≤ (A.card:ℤ)*A.card*(2*s) := by
    apply mul_le_mul_of_nonneg_right _ (by have := P.scale;omega)
    exact_mod_cast cap
  simp only [sum_const,nsmul_eq_mul] at q ⊢
  linarith only [q,t,z]
end Path15
end

-- TrailTotal
noncomputable section
namespace Path15
open Finset SimpleGraph Classical Grove
variable {n k : ℕ} {G : SimpleGraph (Fin n)} {A : Finset (Fin n)} {b : Bool} {x y s : ℤ}
def potentialSum (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (P : Price b x y s) (k : ℕ) :=
  ∑ p ∈ paths G A k, potential k (P.cost k) (mark G A ∘ p)
lemma step_bound (P : Price b x y s)
    (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (deg : ∀ v ∈ A, 2 ≤ (nbr G A v).card) (h : k≤3) :
    4*potentialSum G A P k ≤ 4*potentialSum G A P (k+1) +
    ∑ _p ∈ paths G A (k+1), (if k%2=0 then 4*s else 0) := by
  let F (u : Route n (k+1)) := potential (k+1) (P.cost (k+1)) (mark G A ∘ u)
  have a : (∑ u ∈ paths G A (k+1), arrive k (P.cost k) (mark G A ∘ u)) ≤
      ∑ u ∈ paths G A (k+1), (2*(F u + F (rev u)) + (if k%2=0 then 4*s else 0)) :=
    sum_le_sum fun u _ => P.step _ h (mark G A ∘ u)
  rw [growCost reg deg, sum_add_distrib,←mul_sum,sum_add_distrib,sum_rev,←two_mul,←mul_assoc] at a
  exact a
lemma start_bound (P : Price b x y s)
    (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (deg : ∀ v ∈ A, 2 ≤ (nbr G A v).card) :
    x*A.card + (y-x)*boundary G A ≤ potentialSum G A P 0 := by
  let val (a : Fin n) : ℤ := if mark G A a then y else x
  have t : x*A.card + (y-x)*boundary G A = ∑ a ∈ A, val a := by
    have e (a) (m : a ∈ A) :
        val a = x + (y-x)*(((nbr G univ a) \ A).card:ℤ) := by
      have split : ((nbr G univ a) \ A).card + (nbr G A a).card = 3 := by
        have h : nbr G univ a ∩ A = nbr G A a := by ext; simp [nbr,and_comm]
        rw [←h,card_sdiff_add_card_inter,degree reg]
      have d := deg a m
      simp [val,mark]
      split
      · rw [show ((nbr G univ a) \ A).card=1 by omega];simp
      · rw [show ((nbr G univ a) \ A).card=0 by omega];simp
    rw [sum_congr rfl e,sum_add_distrib,sum_const,←mul_sum]
    simp [boundary,mul_comm];left;apply sum_congr rfl;intro i _;congr 2;ext;simp
  rw [t]
  have z : (∑ a ∈ A, val a) = ∑ p ∈ paths G A 0, val (p 0) := by
    refine sum_bij' (fun a _ => fun _ : Fin 1 => a) (fun p _ => p 0) ?_ ?_ (fun _ _ => rfl) ?_ (fun _ _ => rfl)
    · intro a m
      exact mem_paths.mpr ⟨fun _ => m,fun i j e => by omega,fun i j e => by omega⟩
    · exact fun _ m => (mem_paths.mp m).mem _
    intro p _;funext i; exact congrArg p (Fin.ext (by omega))
  rw [z]
  exact sum_le_sum fun p _ => P.base (mark G A ∘ p)
lemma bound (P : Price b x y s) (col : G.Coloring (Fin 2))
    (reg : ∀ x, (G.neighborSet x).ncard = 3) (no : long G 4)
    (deg : ∀ v ∈ A, 2 ≤ (nbr G A v).card)
    (bad : b=true → ¬ Mixed.Light G col A) :
    4 * (x*A.card + (y-x)*boundary G A) ≤ 2*s*A.card*A.card := by
  have a := start_bound P reg deg
  have c := step_bound P reg deg (k:=0) (by decide)
  have d := step_bound P reg deg (k:=1) (by decide)
  have e := step_bound P reg deg (k:=2) (by decide)
  have f := step_bound P reg deg (k:=3) (by decide)
  have g := upper P col reg no deg bad
  rw [growCost reg deg] at g
  change _ + 4*potentialSum G A P 4 ≤ _ at g
  simp only [show 0%2=0 by decide,show 1%2≠0 by decide,
    if_true,if_false,sum_const_zero,add_zero] at c d e f
  linarith only [a,c,d,e,f,g]
end Path15
end

-- TrailPrices
noncomputable section
namespace Path15
def b01 (x : Bool) : ℕ := if x then 1 else 0
def bits (k : ℕ) (f : Seq Bool k) : ℕ :=
  match k with
  | 0 => 2+b01 (f 0)
  | j+1 => 2*bits j (trim f) + b01 (tip f)
def ofCode (j : ℕ) (i : Fin (2^j)) : Fin j → Bool := fun l => i.val.testBit (j-1-l.val)
lemma all_words (j) (f : Fin j → Bool) : ∃ i, ofCode j i = f := by
  induction j with
  | zero => exact ⟨⟨0,by decide⟩,funext (fun i => Fin.elim0 i)⟩
  | succ j ih =>
    obtain ⟨i,e⟩ := ih (Fin.init f)
    let t : Fin (2^(j+1)) := ⟨2*i.val+b01 (f (Fin.last j)),by
      have := i.isLt
      rw [pow_succ]; unfold b01;split <;> omega⟩
    refine ⟨t,?_⟩
    funext l
    cases l using Fin.lastCases with
    | last =>
      simp [ofCode,t,b01]
      split <;> simp_all
    | cast l =>
      have h := congrFun e l
      change i.val.testBit (j-1-l.val) = f l.castSucc at h
      unfold ofCode
      rw [show j+1-1-l.castSucc.val = j-1-l.val+1 by simp;omega]
      change (2*i.val+b01 (f (Fin.last j))).testBit _ = _
      rw [Nat.testBit_succ]
      have r : (2*i.val+b01 (f (Fin.last j))) / 2 = i.val := by unfold b01;split <;> omega
      rw [r,h]
def packed (p : ℕ) (i : ℕ) : ℤ := ((p >>> (18*i))%262144 : ℕ) - (131072 : ℤ)
def inside4 (w : Seq Bool 5) : ℕ :=
  8*b01 (w 1) + 4*b01 (w 2) + 2*b01 (w 3) + b01 (w 4)
def num (w v : Seq Bool 5) : ℕ :=
  512*b01 (w 0) + 256*b01 (w 5) + 16*inside4 w + inside4 v
def price (p : ℕ) (k : ℕ) (w : Seq Bool k) := packed p (bits k w)
def fee (p : ℕ) (w v : Seq Bool 5) := packed p (num w v)
def fill (a b : Bool) (i : Fin 16) : Seq Bool 5 :=
  ![a,ofCode 4 i 0,ofCode 4 i 1,ofCode 4 i 2,ofCode 4 i 3,b]
lemma fill_eq (w : Seq Bool 5) : ∃ i, fill (w 0) (tip w) i = w := by
  obtain ⟨i,e⟩ := all_words 4 (fun j => w ⟨j.val+1,by omega⟩)
  refine ⟨i,?_⟩
  unfold fill
  rw [e]
  funext j;fin_cases j <;>rfl
lemma batches {a b : ℕ} (p : Fin (a*b) → Prop)
    (test : ∀ i : Fin a, ∀ j : Fin b, p (finProdFinEquiv (i,j))) : ∀ x, p x :=
  fun x => (finProdFinEquiv.surjective x).elim fun ⟨i,j⟩ h => h ▸ test i j
end Path15
end

-- Rate0
noncomputable section
namespace Path15.Rate0
open Finset
def f := price 0x80002000080481ffda8000200908024200b680002009080002004480242006680002004880002000080001ffac800020090800c2009e8001200307fde200008015200307fe9a001b80001ffb8800020000805a2000080482000080001ffb880481ffdc8000200008070200368024202888000201b08000202407fa6200fc8024200008120201f8804820480800020000
def q := fee 0x8000201208000200b680002009080002006a804820000802420076802da0076801aa00908048201208000200b680002009080002006a804820000802420076802da0076801aa00908000200007fb81ff967fb81ff707fb81ff4a80001fee07fdc1ff567fe59ff567fd29ff70802da00b67fe5a004c7fe5a00267fe5a0000802d9ff968009a000c80132000c8000200268000200007fb81ff967fb81ff707fb81ff4a80001fee07fdc1ff567fe59ff567fd29ff708024200907fdc200267fdc200007fdc1ffda80241ff7080001ffe680099ffe67ff6a00008000200007fb81ff967fb81ff707fb81ff4a80001fee07fdc1ff567fe59ff567fd29ff70801aa006a7fd2a00007fd29ffda7fd29ffb4801a9ff4a7ff69ffc080001ffc07fed1ffda8048201208000200b680002009080002006a804820000802420076802da0076801aa00908000200007fb81ff967fb81ff707fb81ff4a80001fee07fdc1ff567fe59ff567fd29ff708024200907fdc200267fdc200007fdc1ffda80241ff7080001ffe680099ffe67ff6a0000801da00767fd5a000c7fd59ffe67fd59ffc0801d9ff567ff99ffcc80031ffcc7ff01ffe6802da00b67fe5a004c7fe5a00267fe5a0000802d9ff968009a000c80132000c800020026801da00767fd5a000c7fd59ffe67fd59ffc0801d9ff567ff99ffcc80031ffcc7ff01ffe6801aa006a7fd2a00007fd29ffda7fd29ffb4801a9ff4a7ff69ffc080001ffc07fed1ffda8024200907fdc200267fdc200007fdc1ffda80241ff7080001ffe680099ffe67ff6a000080482011c8000200f28048201188018200c48048200608024200ac8039200ba8020a00bd8047201187fff200ee8047201148017200c080472005c8023200a88038200b6801fa00b980001fffc7fb81ffd280001fff87fd01ffa480001ff407fdc1ff8c7ff11ff9a7fd89ff9d803ca00ee7ff4a00c4803ca00ea800ca0096803ca00328018a007e802da008c80152008f80482011c8000200f28048201188018200c48048200608024200ac8039200ba8020a00bd8046201147ffe200ea8046201108016200bc8046200588022200a48037200b2801ea00b580182005c7fd0200328018200587fe82000480181ffa07ff41ffec80091fffa7ff09fffd8031200c07fe9200968031200bc800120068803120004800d2005080222005e8009a006180482011c8000200f28048201188018200c48048200608024200ac8039200ba8020a00bd80182005c7fd0200328018200587fe82000480181ffa07ff41ffec80091fffa7ff09fffd80242008c7fdc200628024200887ff42003480241ffd080002001c80152002a7ffca002d802b200a87fe32007e802b200a47ffb20050802b1ffec800720038801c200468003a00498039200e07ff1200b68039200dc800920088803920024801520070802a2007e8011a0081802ea00b67fe6a008c802ea00b27ffea005e802e9fffa800aa0046801fa00548007200578020a007e7fd8a00548020a007a7ff0a002680209ffc27ffca000e8011a001c7ff92001f802f600b97fe76008f802f600b57fff60061802f5fffd800b600498020600578007e005a8048201208048200e48000200908018200828047200608046200ba803ca00ac8031200bd8048201208048200e48000200908018200828047200608046200ba803ca00ac8031200bd8048201208048200e48000200908018200828047200608046200ba803ca00ac8031200bd8039200e48039200a87ff12005480092004680382002480372007e802da007080222008180002000080001ffc47fb81ff707fd01ff627fff1ff407ffe1ff9a7ff49ff8c7fe91ff9d8024200908024200547fdc200007ff41fff280231ffd080222002a8018a001c800d2002d8018200608018200247fd01ffd07fe81ffc280171ffa080161fffa800c9ffec80011fffd8020a00828020a00467fd89fff27ff09ffe4801f9ffc2801ea001c80152000e8009a001f80472011c8047200e07fff2008c80172007e80462005c8045200b6803ba00a88030200b98018200608018200247fd01ffd07fe81ffc280171ffa080161fffa800c9ffec80011fffd8046201188046200dc7ffe2008880162007a8045200588044200b2803aa00a4802f200b5802ea00ba802ea007e7fe6a002a7ffea001c802d9fffa802ca00548023200468017a0057803ca00f2803ca00b67ff4a0062800ca0054803ba0032803aa008c80312007e8025a008f802b200ac802b200707fe32001c7ffb2000e802a1ffec802920046801fa00388014200498031200c48031200887fe920034800120026803020004802f2005e8025a0050801a20061802f600bd802f600817fe76002d7fff6001f802e5fffd802d600578023e004980186005a8000200008000200008000200008000200008000200008000200008000200008000200008000200008000200008011a00008000200008011200008009200008000200008000200008000200008000200008024200248006200008011a00008009a00008015a00008000200008000200008000200008015a00008000200008000200008003a00008013200008000200008000200468024200568000200268006200008000200008009200008000200008000200008000200008009200008009a00007ffc20000800920000800d200008003a000080002000080002000080062000080061fff08000200008000200007ffc200008000200008000200008000200008000200008000200008000200008000200008000200008000200008000200008000200448011a00008000200248000200008000200008000200008000200008000200008000200008000200008000200008000200008000200008000200008000200008000200008000200248009a000e8009200347ffc200008000200008000200008000200008000200008000200008000200008000200008000200008000200008000200008000200008000200008000200008015a004c80002000e800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma step1 : ∀ i : Fin 4,
  let w := ofCode 2 i
  arrive 0 (f 0) w ≤ 2*(potential 1 (f 1) w + potential 1 (f 1) (rev w)) + 576 :=
  by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma step2 : ∀ i : Fin 8,
  let w := ofCode 3 i
  arrive 1 (f 1) w ≤ 2*(potential 2 (f 2) w + potential 2 (f 2) (rev w)) + 0 :=
  by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma step3 : ∀ i : Fin 16,
  let w := ofCode 4 i
  arrive 2 (f 2) w ≤ 2*(potential 3 (f 3) w + potential 3 (f 3) (rev w)) + 576 :=
  by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma step4 : ∀ i : Fin 32,
  let w := ofCode 5 i
  arrive 3 (f 3) w ≤ 2*(potential 4 (f 4) w + potential 4 (f 4) (rev w)) + 0 :=
  by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma single : ∀ i : Fin 64, arrive 4 (f 4) (ofCode 6 i) ≤ 576 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma double : ∀ a b : Bool, ∀ i j : Fin 16,
  let w := fill a b i
  let u := fill a b j
  arrive 4 (f 4) w + arrive 4 (f 4) u + q w u + q u w ≤ 576 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma triple : ∀ i j k : Fin 16,
  let w := fill false false i
  let u := fill false false j
  let v := fill false false k
  arrive 4 (f 4) w + arrive 4 (f 4) u + arrive 4 (f 4) v +
    q w u + q u w + q w v + q v w + q u v + q v u ≤ 576 := by
  intro i
  fin_cases i <;> decide +kernel
instance (z : Wheel Bool) : Decidable (heavy z) := by unfold heavy;infer_instance
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma cycle : ∀ k : Fin 1024, let z := ofCode 10 k
  (false = true → heavy z) → 0 ≤ ∑ i : Fin 10, q (forth (rot z i)) (back (rot z i)) := by
  apply batches (a:=8) (b:=128)
  intro i
  fin_cases i <;> decide +kernel
end Path15.Rate0
end

-- Rate3
noncomputable section
namespace Path15.Rate3
open Finset
def f := price 0x7d721fae480001ffe28000201207fce1fff18000200007fdc200488007a006c8026e007880002000080001ffe2800020000801e200558000200007fb8200008007a00a88026e00787d721ffc4800020000800f1ff707fd5a009b80001ffc48000201fa8000200008000200f07d901faf080001ffce80001ffd08145202587d90200007fe8204b07dae209d8800020000
def q := fee 0x8000215608558215608558214d085bc214d48558215608534214ac8558214ac8535214708558200f0803c200f0803c2006080a0200647fc4200f080182003c803c2003c8019200008558200f0803c200f0803c2006080a020064803c200f080182003c803c2003c8019200008558200f0803c200f0803c2006080a020064803c200f080182003c7f7e2003c8019079608558200f0803c200f0803c2006080a020064803c200f080182003c803c2003c80192000085342006080182006080181ffd0807c1ffd48018200607fe21ffac80181ffac7ff51ff7085bc2028080a02028080a0201f08104201f480a020280807c201cc80a0201cc807d0796085352006480192006480191ffd4807d1ffd88019200647ff50796080191ffb01e580796085581ff10803c200f0803c2006080a020064803c200f080182003c803c2003c8019200008558200f0803c200f0803c2006080a020064803c200f080182003c803c2003c80190796085342006080182006080181ff88807c1ffd48018200607ff41ffac80181ffac7ff51ff70852b2003c800f2003c800f1ffac807307960800f2003c7feb1ff88800f079607fec079608558200f0803c1fdf8803c2006080a020064803c200f080182003c803c2003c801907960852b2003c800f2003c800f1ffac80731ffb0800f2003c7feb07960800f1ff881e580796085352006480192006480191ffd4807d079608019200647ff51ffb08019079607ff607960851c2000080000796080001ff701e58079608000079607fdc079601e58079601e5807960803c200f0803c200f0803c200f0805020064803c200f0804720000803c20084800020000803c200f0803c200f0803c200f0805020064803c200f0804720000803c20084800007960803c200f0803c200f0803c200f0805020064803c200f0804720000803c20084800020000803c200f0803c200f0803c200f0805007960803c200f0804720000803c07960800007960803c200f0803c200f0803c200f0805020064803c200f0804720000803c20084800007960803c200f0803c200f0803c200f0805020064803c200f0804707960803c200841e5807960805020140805020140805020140806407960805020140805b200508050079608014079608019200648019079608019200641e58079608019079608024079601e58079601e5807960803c200f0803c200f0803c200f0805020064803c200f0804720000803c20084800020000803c200f0803c200f0803c200f0805007960803c200f0804720000803c0796080000796080472011c80472011c80472011c805b2009080472011c80002002c8047200b0800b2002c800020000800020000800007960801407960800020000800b1ff108000079607fc407960803c200f0803c200f0803c200f0805007960803c200f0804720000803c079608000079608021200848021079608021200841e5807960802107960802c079601e58079601e5807960800020000800020000800007960801407960800020000800b1ff108000079607fc4079608000079608000079601e58079601e5807960800007960800b079601e58079601e5807960803c200f0803c200f0803c2011c805020000803c200f0803c20084803c20000801920000803c200f0803c200f0803c2011c805020000803c200f0803c20084803c20000801920000803c200f0803c200f0803c2011c805020000803c200f0803c20084803c20000801907960803c200f0803c200f0803c2011c805020000803c200f0803c07960803c200001e5807960803c200f0803c200f0803c2011c805020000803c200f0803c20084803c2000080192000080472011c80472011c804720000805b2002c80472011c8047200b080472002c80242002c80502014080502014080502016c8064200508050201408050079608050200501e580796080002000080002000080002002c80141ff108000200001e580796080001ff101e5807960803c200f0803c200f0803c2011c805020000803c200f0803c20084803c20000801907960803c200f0803c200f0803c2011c805020000803c200f0803c07960803c200001e5807960803c200f0803c200f0803c2011c805007960803c200f0803c20084803c079608019079608021200848021079608021200b01e58079608021079608021079601e58079601e5807960803c200f0803c200f0803c2011c805020000803c200f0803c07960803c200001e580796080002000080002000080002002c80141ff108000200001e580796080001ff101e58079608019200648019079608019200901e58079608019079608019079601e58079601e58079608000200001e580796080002002c1e58079601e58079601e58079601e58079601e580796080002000080002000080002000080002000080002000080002000080002000080000796080002000080002000080001ffec8000200008000200008000079608000200141e58079608000200008000200008000200008000079608000200008000200008000079608000079608000200008000079608000200001e58079608000079608000079601e58079601e58079608000200008000200008000200008000200008000200008000079608000200001e580796080001ffec80002000080001ffb880002004c8000200001e58079608000201681e58079608000200008000079608000200001e58079608000079608000079601e58079601e58079608000200001e580796080002004c1e58079601e58079601e58079601e58079601e58079608000200008000200008000200008000079608000200007ffb200148000079608000079608000200008000079608000200001e58079608000079608000079601e58079601e58079608000200008000200008000079608000079607ffb200007fee201688000079608013079608000079608000079601e58079601e5807960800507960805a079601e58079601e58079608000200008000079608000200001e58079608000079608000079601e58079601e58079608000200141e58079608000201681e58079601e58079601e58079601e58079601e58079608000079608000079601e58079601e58079608000079608013079601e58079601e58079601e58079601e58079601e58079601e58079601e58079601e58079601e58079601e5807960
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma step1 : ∀ i : Fin 4,
  let w := ofCode 2 i
  arrive 0 (f 0) w ≤ 2*(potential 1 (f 1) w + potential 1 (f 1) (rev w)) + 480 :=
  by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma step2 : ∀ i : Fin 8,
  let w := ofCode 3 i
  arrive 1 (f 1) w ≤ 2*(potential 2 (f 2) w + potential 2 (f 2) (rev w)) + 0 :=
  by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma step3 : ∀ i : Fin 16,
  let w := ofCode 4 i
  arrive 2 (f 2) w ≤ 2*(potential 3 (f 3) w + potential 3 (f 3) (rev w)) + 480 :=
  by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma step4 : ∀ i : Fin 32,
  let w := ofCode 5 i
  arrive 3 (f 3) w ≤ 2*(potential 4 (f 4) w + potential 4 (f 4) (rev w)) + 0 :=
  by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma single : ∀ i : Fin 64, arrive 4 (f 4) (ofCode 6 i) ≤ 480 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma double : ∀ a b : Bool, ∀ i j : Fin 16,
  let w := fill a b i
  let u := fill a b j
  arrive 4 (f 4) w + arrive 4 (f 4) u + q w u + q u w ≤ 480 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma triple : ∀ i j k : Fin 16,
  let w := fill false false i
  let u := fill false false j
  let v := fill false false k
  arrive 4 (f 4) w + arrive 4 (f 4) u + arrive 4 (f 4) v +
    q w u + q u w + q w v + q v w + q u v + q v u ≤ 480 := by
  intro i
  fin_cases i <;> decide +kernel
instance (z : Wheel Bool) : Decidable (heavy z) := by unfold heavy;infer_instance
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma cycle : ∀ k : Fin 1024, let z := ofCode 10 k
  (true = true → heavy z) → 0 ≤ ∑ i : Fin 10, q (forth (rot z i)) (back (rot z i)) := by
  apply batches (a:=8) (b:=128)
  intro i
  fin_cases i <;> decide +kernel
end Path15.Rate3
end

-- Activate
noncomputable section
namespace Path15
namespace Rate0
def certificate : Price false 3456 (576) 144 where
  cost := f
  extra := q
  scale := by decide
  base := by
    intro w
    obtain ⟨i,rfl⟩ := all_words 1 w
    exact (show ∀ j : Fin 2, (if ofCode 1 j 0 then (576:ℤ) else 3456) ≤
      potential 0 (f 0) (ofCode 1 j) by decide +kernel) i
  step := by
    intro t h w
    obtain ⟨i,rfl⟩ := all_words (t+1+1) w
    have d : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
    rcases d with d|d|d|d <;> subst t
    · exact step1 i
    · exact step2 i
    · exact step3 i
    · exact step4 i
  one := by
    intro w
    obtain ⟨i,rfl⟩ := all_words 6 w
    exact single i
  two := by
    intro w u h
    obtain ⟨i,e⟩ := fill_eq w
    obtain ⟨j,t⟩ := fill_eq u
    rw [← h.1,← h.2] at t
    have ok := double (w 0) (tip w) i j
    dsimp only at ok
    rw [e,t] at ok
    exact ok
  three := by
    intro w u v h g a b
    obtain ⟨i,e⟩ := fill_eq w
    obtain ⟨j,t⟩ := fill_eq u
    obtain ⟨k,d⟩ := fill_eq v
    rw [← h.1,← h.2,a,b] at t
    rw [← g.1,← g.2,a,b] at d
    rw [a,b] at e
    have ok := triple i j k
    dsimp only at ok
    rw [e,t,d] at ok
    exact ok
  rotation := by
    intro z h
    obtain ⟨i,rfl⟩ := all_words 10 z
    exact cycle i h
end Rate0
namespace Rate3
def certificate : Price true 7560 (-4752) 120 where
  cost := f
  extra := q
  scale := by decide
  base := by
    intro w
    obtain ⟨i,rfl⟩ := all_words 1 w
    exact (show ∀ j : Fin 2, (if ofCode 1 j 0 then (-4752:ℤ) else 7560) ≤
      potential 0 (f 0) (ofCode 1 j) by decide +kernel) i
  step := by
    intro t h w
    obtain ⟨i,rfl⟩ := all_words (t+1+1) w
    have d : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
    rcases d with d|d|d|d <;> subst t
    · exact step1 i
    · exact step2 i
    · exact step3 i
    · exact step4 i
  one := by
    intro w
    obtain ⟨i,rfl⟩ := all_words 6 w
    exact single i
  two := by
    intro w u h
    obtain ⟨i,e⟩ := fill_eq w
    obtain ⟨j,t⟩ := fill_eq u
    rw [← h.1,← h.2] at t
    have ok := double (w 0) (tip w) i j
    dsimp only at ok
    rw [e,t] at ok
    exact ok
  three := by
    intro w u v h g a b
    obtain ⟨i,e⟩ := fill_eq w
    obtain ⟨j,t⟩ := fill_eq u
    obtain ⟨k,d⟩ := fill_eq v
    rw [← h.1,← h.2,a,b] at t
    rw [← g.1,← g.2,a,b] at d
    rw [a,b] at e
    have ok := triple i j k
    dsimp only at ok
    rw [e,t,d] at ok
    exact ok
  rotation := by
    intro z h
    obtain ⟨i,rfl⟩ := all_words 10 z
    exact cycle i h
end Rate3
end Path15
end

-- PathBounds15
namespace Mixed
open Finset SimpleGraph Grove
theorem paths_valid {n : ℕ} {G : SimpleGraph (Fin n)} (col : G.Coloring (Fin 2))
    (reg : ∀ x, (G.neighborSet x).ncard = 3) (no : long G 4) :
    PathBounds G col := by
  intro A deg
  constructor
  · have h := Path15.bound Path15.Rate0.certificate col reg no deg (by simp)
    exact_mod_cast (show 48*(A.card:ℤ) ≤ A.card*(A.card:ℤ) + 40*boundary G A by linarith only [h])
  intro bad
  have h := Path15.bound Path15.Rate3.certificate col reg no deg (fun _ => bad)
  exact_mod_cast (show 630*(A.card:ℤ) ≤ 5*A.card*(A.card:ℤ) + 1026*boundary G A by linarith only [h])
end Mixed

-- TagCost
noncomputable section
namespace Path18
open Finset SimpleGraph Classical Grove Path15
variable {n k : ℕ} {G : SimpleGraph (Fin n)} {A X : Finset (Fin n)} {x y z s : ℤ}
def tag (G : SimpleGraph (Fin n)) (A X : Finset (Fin n)) (v : Fin n) : Fin 3 :=
  if mark G X v then 2 else if mark G A v then 1 else 0
def flag (i : Fin 3) : Bool := decide (i = 2)
lemma flag_tag (v : Fin n) : flag (tag G A X v) = mark G X v := by
  unfold tag flag;split_ifs <;> simp_all
def valence (i : Fin 3) : ℤ := if i=0 then 3 else 2
def value (x y z : ℤ) (i : Fin 3) := if i=0 then x else if i=1 then y else z
def credit (k : ℕ) (f : Seq (Fin 3) k → ℤ) (w : Seq (Fin 3) k) : ℤ :=
  (valence (tip w) - (if k=0 then 0 else 1)) * f w
def input (k : ℕ) (f : Seq (Fin 3) k → ℤ) (w : Seq (Fin 3) (k+1)) : ℤ :=
  2 * (f (trim w) + f (trim (rev w)))
def same (w u : Seq (Fin 3) 5) : Prop := w 0 = u 0 ∧ tip w = tip u
structure Rate (x y z s : ℤ) where
  cost : (k : ℕ) → Seq (Fin 3) k → ℤ
  extra : Seq Bool 5 → Seq Bool 5 → ℤ
  scale : 0 ≤ s
  base : ∀ w : Seq (Fin 3) 0, value x y z (w 0) ≤ credit 0 (cost 0) w
  step : ∀ k ≤ 3, ∀ w : Seq (Fin 3) (k+1),
    input k (cost k) w ≤ 2*(credit (k+1) (cost (k+1)) w +
      credit (k+1) (cost (k+1)) (rev w)) + (if k%2=0 then 4*s else 0)
  one : ∀ w, input 4 (cost 4) w ≤ 4*s
  two : ∀ w u, same w u → input 4 (cost 4) w + input 4 (cost 4) u +
    extra (flag ∘ w) (flag ∘ u) + extra (flag ∘ u) (flag ∘ w) ≤ 4*s
  three : ∀ w u v, same w u → same w v → w 0 = 0 → tip w = 0 →
    input 4 (cost 4) w + input 4 (cost 4) u + input 4 (cost 4) v +
    extra (flag ∘ w) (flag ∘ u) + extra (flag ∘ u) (flag ∘ w) + extra (flag ∘ w) (flag ∘ v) + extra (flag ∘ v) (flag ∘ w) + extra (flag ∘ u) (flag ∘ v) + extra (flag ∘ v) (flag ∘ u) ≤ 4*s
  rotation : ∀ z : Wheel Bool, heavy z →
    0 ≤ ∑ i : Fin 10, extra (forth (rot z i)) (back (rot z i))
lemma tagCost (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (sub : A ⊆ X) (deg : ∀ v ∈ A, 2 ≤ (nbr G A v).card) {v : Fin n} (m : v ∈ A) :
    valence (tag G A X v) = ((nbr G A v).card : ℤ) := by
  have a := degreeSplit reg A v
  have h := deg v m
  have hi : (nbr G A v).card ≤ (nbr G X v).card :=
    card_le_card (filter_subset_filter _ sub)
  simp [valence,tag,mark]
  split_ifs <;> omega
lemma growCost (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (sub : A ⊆ X) (deg : ∀ v ∈ A, 2 ≤ (nbr G A v).card) (f : Seq (Fin 3) k → ℤ) :
    (∑ u ∈ paths G A (k+1), input k f (tag G A X ∘ u)) =
      4 * ∑ u ∈ paths G A k, credit k f (tag G A X ∘ u) := by
  let F (u : Route n (k+1)) := f (tag G A X ∘ trim u)
  change (∑ u ∈ paths G A (k+1), 2*(F u + F (rev u))) = _
  rw [←mul_sum,sum_add_distrib,sum_rev,←two_mul,←mul_assoc]
  have e : (∑ u ∈ paths G A (k+1), F u) = ∑ u ∈ paths G A k, credit k f (tag G A X ∘ u) := by
    refine (grow (G:=G) (A:=A) (k:=k) (fun u => f (tag G A X ∘ u))).trans ?_
    apply sum_congr rfl
    intro u m
    have a := mem_paths.mp m
    unfold credit
    change _ = (valence (tag G A X (tip u)) - _) * _
    rw [tagCost reg sub deg (v:=tip u) (a.mem _)]
    congr 1
    unfold nexts
    split
    · simp
    next h =>
      have y : u ⟨k-1,by omega⟩ ∈ nbr G A (tip u) :=
        mem_filter.mpr ⟨a.mem _,(a.edge _ _ (by simp;omega)).symm⟩
      rw [card_erase_of_mem y]
      have := deg _ (a.mem (Fin.last k))
      unfold Path15.tip;omega
  rw [e];norm_num
end Path18
end

-- TagRotate
noncomputable section
namespace Path18
open Finset SimpleGraph Classical Grove Path15
variable {n k : ℕ} {G : SimpleGraph (Fin n)} {A X : Finset (Fin n)} {x y z s : ℤ}
variable {w : Wheel (Fin n)}
lemma heavyWing (a : Around G A w) (col : G.Coloring (Fin 2))
    (reg : ∀ x, (G.neighborSet x).ncard = 3) (no : long G 4)
    (sub : A ⊆ X) (deg : ∀ v ∈ A, 2 ≤ (nbr G A v).card)
    (bad : ¬ Mixed.Light G col X) : heavy (mark G X ∘ w) := by
  let S := univ.image w
  let f : Fin 10 ↪ Fin n := ⟨w,a.inj⟩
  have anchor : Anchored G S 5 := by
    obtain ⟨l,r⟩ := clean (f:=f) (S:=S) (by decide) reg a.edge
      (fun i h => by by_contra! p;exact no _ _ (by omega) h) rfl
    exact ⟨by simp [S,card_image_of_injective _ a.inj],⟨inferInstance,f,rfl,a.edge⟩,l,r⟩
  have inc : S ⊆ X := image_subset_iff.mpr (fun _ _ => sub (a.mem _))
  by_contra few
  apply bad
  refine ⟨S,anchor,inc,?_⟩
  intro i
  let R := roots G col i S \ X
  have miss (r) (m : r ∈ R) :
      ∃ j, col (w j) ≠ i ∧ mark G X (w j) = true ∧ G.Adj (w j) r := by
    obtain ⟨root,out⟩ := mem_sdiff.mp m
    obtain ⟨_,ri,x,xs,e⟩ := root_mem root
    obtain ⟨j,_,rfl⟩ := mem_image.mp xs
    refine ⟨j,fun h => col.valid e (ri.trans h.symm),?_,e.symm⟩
    have low : 1 ≤ (nbr G Xᶜ (w j)).card := card_pos.mpr
      ⟨r,mem_filter.mpr ⟨mem_compl.mpr out,e.symm⟩⟩
    have := degreeSplit reg X (w j)
    have h := (deg _ (a.mem j)).trans (show (nbr G A (w j)).card ≤ (nbr G X (w j)).card from
      card_le_card (filter_subset_filter _ sub))
    simp [mark];omega
  let idx (r) := if h : r ∈ R then (miss r h).choose else 0
  have hi {r} (m : r ∈ R) :
      col (w (idx r)) ≠ i ∧ mark G X (w (idx r)) = true ∧ G.Adj (w (idx r)) r := by
    simpa [idx,m] using (miss r m).choose_spec
  let p := if col (w 0) = i then 1 else 0
  have h : R.card ≤ (univ.filter fun j : Fin 10 => j.val%2=p ∧ (mark G X ∘ w) j=true).card := by
    apply card_le_card_of_injOn idx
    · intro r m
      have g := hi m
      refine mem_filter.mpr ⟨mem_univ _,?_,g.2.1⟩
      have := a.colour col (idx r)
      unfold p;split <;> omega
    intro u hu v hv eq
    have e := (hi hu).2.2
    rw [eq] at e
    have x : w (idx v) ∈ S := mem_image_of_mem _ (mem_univ _)
    exact anchor.indep e (hi hv).2.2
      (fun h => (root_mem (mem_sdiff.mp hu).1).1 (h.mp x))
      (fun h => (root_mem (mem_sdiff.mp hv).1).1 (h.mp x))
  have card : R.card ≤ 2 := by
    by_contra! ge
    apply few
    unfold p at h
    split at h
    · exact Or.inr (le_trans (show 3 ≤ R.card by omega) h)
    · exact Or.inl (le_trans (show 3 ≤ R.card by omega) h)
  have := card_sdiff_add_card_inter (roots G col i S) X
  rw [Direct20.rootCount col i reg anchor] at this
  unfold R at card;omega
def pairedCost (G : SimpleGraph (Fin n)) (_A X : Finset (Fin n)) (P : Rate x y z s) (p q : Route n 5) :=
    P.extra (mark G X ∘ p) (mark G X ∘ q)
lemma rotates (P : Rate x y z s) (col : G.Coloring (Fin 2))
    (reg : ∀ x, (G.neighborSet x).ncard = 3) (no : long G 4)
    (sub : A ⊆ X) (deg : ∀ v ∈ A, 2 ≤ (nbr G A v).card)
    (bad : ¬ Mixed.Light G col X) :
    0 ≤ ∑ z ∈ circles G A, pairedCost G A X P (forth z) (back z) := by
  let F (z : Wheel (Fin n)) := pairedCost G A X P (forth z) (back z)
  have h : 0 ≤ ∑ z ∈ circles G A, ∑ i : Fin 10, F (rot z i) :=
    sum_nonneg fun z m => P.rotation (mark G X ∘ z)
      (heavyWing (mem_circles.mp m) col reg no sub deg bad)
  rw [sum_comm] at h
  simp_rw [rotate_sum] at h
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  change 0 ≤ ∑ z ∈ circles G A, F z
  omega
lemma correction (P : Rate x y z s) (col : G.Coloring (Fin 2))
    (reg : ∀ x, (G.neighborSet x).ncard = 3) (no : long G 4)
    (sub : A ⊆ X) (deg : ∀ v ∈ A, 2 ≤ (nbr G A v).card)
    (bad : ¬ Mixed.Light G col X) :
    0 ≤ ∑ p ∈ paths G A 5, ∑ q ∈ others G A p, pairedCost G A X P p q := by
  refine (rotates P col reg no sub deg bad).trans (le_of_eq ?_)
  rw [sum_sigma']
  refine sum_bij (fun z _ => ⟨forth z,back z⟩) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro z hz
    have a := mem_circles.mp hz
    exact mem_sigma.mpr ⟨mem_paths.mpr a.first, mem_filter.mpr
      ⟨mem_paths.mpr a.second,rfl,a.different⟩⟩
  · intro z _ w _ h
    have l := congrArg Sigma.fst h
    have r := congrArg (fun u : Sigma fun _ : Route n 5 => Route n 5 => u.snd) h
    exact (arc_self z).symm.trans ((congrArg₂ arc l r).trans (arc_self w))
  rintro ⟨p,q⟩ m
  obtain ⟨a,c⟩ := mem_sigma.mp m
  obtain ⟨d,e,f⟩ := mem_filter.mp c
  refine ⟨arc p q,mem_circles.mpr (paired col no (mem_paths.mp a) (mem_paths.mp d) e f),?_⟩
  simp only [forth_arc,back_arc (p:=p) (q:=q) e]
end Path18
end

-- TagBins
noncomputable section
namespace Path18
open Finset SimpleGraph Classical Grove Path15
variable {n k : ℕ} {G : SimpleGraph (Fin n)} {A X : Finset (Fin n)} {x y z s : ℤ}
variable {u : Fin n × Fin n}
def due (G : SimpleGraph (Fin n)) (A X : Finset (Fin n)) (P : Rate x y z s) (p : Route n 5) :=
    input 4 (P.cost 4) (tag G A X ∘ p) + ∑ q ∈ others G A p, pairedCost G A X P p q
set_option maxHeartbeats 1300000 in
lemma chargeBound (P : Rate x y z s) (col : G.Coloring (Fin 2))
    (no : long G 4) (reg : ∀ x, (G.neighborSet x).ncard = 3) (sub : A ⊆ X) :
    ∑ p ∈ bin G A 5 u, due G A X P p ≤ 4*s := by
  let B := bin G A 5 u
  let w (p : Route n 5) := tag G A X ∘ p
  let E (p q : Route n 5) := P.extra (flag ∘ w p) (flag ∘ w q)
  let W (p : Route n 5) := input 4 (P.cost 4) (w p)
  have ex (p) (m : p ∈ B) : ends p = u := (mem_filter.mp m).2
  have co (p q) (mp : p ∈ B) (mq : q ∈ B) : same (w p) (w q) := by
    obtain ⟨a,c⟩ := Prod.mk.inj ((ex p mp).trans (ex q mq).symm)
    exact ⟨congrArg (tag G A X) a,congrArg (tag G A X) c⟩
  have eq (p) (m : p ∈ B) : others G A p = B.erase p := by
    ext q
    simp [others,B,bin,ex p m,eq_comm,and_comm,and_assoc]
  have rewrite : (∑ p ∈ B, due G A X P p) = ∑ p ∈ B, (W p + ∑ q ∈ B.erase p, E p q) :=
    by
    have eqw (p) : flag ∘ w p = mark G X ∘ p := funext fun i => flag_tag (p i)
    apply sum_congr rfl;intro p m
    unfold due;rw [eq p m]
    simp only [E,eqw,pairedCost];rfl
  change (∑ p ∈ B, due G A X P p) ≤ _
  rw [rewrite]
  have r (v) : (nbr G A v).card ≤ 3 := by have := degreeSplit reg A v;omega
  have c := capEnds (A:=A) (u:=u) col no
  change B.card ≤ _ ∧ B.card ≤ _ at c
  have cases : B.card=0 ∨ B.card=1 ∨ B.card=2 ∨ B.card=3 := by have := r u.1;omega
  rcases cases with h|h|h|h
  · rw [card_eq_zero.mp h,sum_empty];have := P.scale;omega
  · obtain ⟨p,hp⟩ := card_eq_one.mp h
    simpa [hp,W] using P.one (w p)
  · obtain ⟨p,q,d,e⟩ := card_eq_two.mp h
    have z := P.two (w p) (w q) (co p q (by simp [e]) (by simp [e]))
    rw [e]
    simp [d,d.symm]
    change W p+W q+E p q+E q p≤_ at z
    omega
  · obtain ⟨p,q,t,d,f,g,e⟩ := card_eq_three.mp h
    have mp : p ∈ B := by simp [e]
    have a : w p 0 = 0 ∧ tip (w p) = 0 := by
      have l := congrArg Prod.fst (ex p mp)
      have v := congrArg Prod.snd (ex p mp)
      change p 0 = _ at l
      change tip p = _ at v
      change tag G A X (p 0) = _ ∧ tag G A X (tip p) = _
      rw [l,v]
      have r₁ : (nbr G A u.1).card ≤ (nbr G X u.1).card := card_le_card (filter_subset_filter _ sub)
      have r₂ : (nbr G A u.2).card ≤ (nbr G X u.2).card := card_le_card (filter_subset_filter _ sub)
      simp [tag,mark];split_ifs <;> omega
    have z := P.three (w p) (w q) (w t) (co p q mp (by simp [e])) (co p t mp (by simp [e])) a.1 a.2
    rw [e]
    simp [d,d.symm,f,f.symm,g,g.symm]
    change W p+W q+W t+E p q+E q p+E p t+E t p+E q t+E t q ≤ _ at z
    omega
end Path18
end

-- TagPack
noncomputable section
namespace Path18
open Finset SimpleGraph Classical Grove Path15
variable {n k : ℕ} {G : SimpleGraph (Fin n)} {A X : Finset (Fin n)} {x y z s : ℤ}
lemma target_bound (P : Rate x y z s) (col : G.Coloring (Fin 2))
    (no : long G 4) (reg : ∀ x, (G.neighborSet x).ncard = 3) (sub : A ⊆ X) (u : Fin n × Fin n) :
    (∑ _p ∈ bin G A 1 u, 4*s) + (∑ _p ∈ bin G A 3 u, 4*s) +
    (∑ p ∈ bin G A 5 u, due G A X P p) ≤ 4*s := by
  have vanish {k j : ℕ} (p : Route n k) (m : p ∈ bin G A k u)
      (less : k < j) (sum : k+j≤8) (kp : 0<k) : bin G A j u = ∅ := by
    apply eq_empty_of_forall_notMem
    intro q r
    obtain ⟨a,e⟩ := mem_filter.mp m
    obtain ⟨b,t⟩ := mem_filter.mp r
    have := congrArg List.length (smallEnds col no (mem_paths.mp a) (mem_paths.mp b)
      (e.trans t.symm) sum kp)
    simp at this;omega
  have low {k : ℕ} (kp : 0<k) (sum : k+k≤8) : (bin G A k u).card ≤ 1 := by
    apply card_le_one.mpr
    intro p m q r
    obtain ⟨a,e⟩ := mem_filter.mp m
    obtain ⟨b,t⟩ := mem_filter.mp r
    exact List.ofFn_injective (smallEnds col no (mem_paths.mp a) (mem_paths.mp b)
      (e.trans t.symm) sum kp)
  rcases (bin G A 1 u).eq_empty_or_nonempty with h|⟨p,h⟩
  · rw [h,sum_empty,zero_add]
    rcases (bin G A 3 u).eq_empty_or_nonempty with h|⟨p,h⟩
    · rw [h,sum_empty,zero_add]
      exact chargeBound P col no reg sub
    rw [vanish (j:=5) p h (by decide) (by decide) (by decide),sum_empty,add_zero]
    have m : (bin G A 3 u).card=1 := le_antisymm (low (by decide) (by decide)) (card_pos.mpr ⟨p,h⟩)
    simp [m]
  rw [vanish (j:=5) p h (by decide) (by decide) (by decide),
    vanish (j:=3) p h (by decide) (by decide) (by decide)]
  have m : (bin G A 1 u).card=1 := le_antisymm (low (by decide) (by decide)) (card_pos.mpr ⟨p,h⟩)
  simp [m]
lemma upper (P : Rate x y z s) (col : G.Coloring (Fin 2))
    (reg : ∀ x, (G.neighborSet x).ncard = 3) (no : long G 4)
    (sub : A ⊆ X) (deg : ∀ v ∈ A, 2 ≤ (nbr G A v).card)
    (bad : ¬ Mixed.Light G col X) :
    (∑ _p ∈ paths G A 1, 4*s) + (∑ _p ∈ paths G A 3, 4*s) +
    (∑ p ∈ paths G A 5, input 4 (P.cost 4) (tag G A X ∘ p)) ≤ 2*s*A.card*A.card := by
  have q := sum_le_sum (s:=targets G col A) (fun u _ => target_bound (A:=A) P col no reg sub u)
  rw [sum_add_distrib,sum_add_distrib,mass col (by decide),mass col (by decide),mass col (by decide)] at q
  simp only [due,sum_add_distrib] at q
  have z := correction P col reg no sub deg bad
  have cap := targetCount (A:=A) col
  have t : 2*(targets G col A).card*(2*s) ≤ (A.card:ℤ)*A.card*(2*s) := by
    apply mul_le_mul_of_nonneg_right _ (by have := P.scale;omega)
    exact_mod_cast cap
  simp only [sum_const,nsmul_eq_mul] at q ⊢
  linarith only [q,t,z]
end Path18
end

-- TagTotal
noncomputable section
namespace Path18
open Finset SimpleGraph Classical Grove Path15
variable {n k : ℕ} {G : SimpleGraph (Fin n)} {A X : Finset (Fin n)} {x y z s : ℤ}
def creditSum (G : SimpleGraph (Fin n)) (A X : Finset (Fin n)) (P : Rate x y z s) (k : ℕ) :=
  ∑ p ∈ paths G A k, credit k (P.cost k) (tag G A X ∘ p)
lemma step_bound (P : Rate x y z s)
    (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (sub : A ⊆ X) (deg : ∀ v ∈ A, 2 ≤ (nbr G A v).card) (h : k≤3) :
    4*creditSum G A X P k ≤ 4*creditSum G A X P (k+1) +
    ∑ _p ∈ paths G A (k+1), (if k%2=0 then 4*s else 0) := by
  let F (u : Route n (k+1)) := credit (k+1) (P.cost (k+1)) (tag G A X ∘ u)
  have a : (∑ u ∈ paths G A (k+1), input k (P.cost k) (tag G A X ∘ u)) ≤
      ∑ u ∈ paths G A (k+1), (2*(F u + F (rev u)) + (if k%2=0 then 4*s else 0)) :=
    sum_le_sum fun u _ => P.step _ h (tag G A X ∘ u)
  rw [growCost reg sub deg, sum_add_distrib,←mul_sum,sum_add_distrib,sum_rev,←two_mul,←mul_assoc] at a
  exact a
lemma start_bound (P : Rate x y z s)
    (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (sub : A ⊆ X) (deg : ∀ v ∈ A, 2 ≤ (nbr G A v).card) :
    x*A.card + (y-x)*boundary G A + (z-y)*cross G A Xᶜ ≤ creditSum G A X P 0 := by
  let val (a : Fin n) : ℤ := value x y z (tag G A X a)
  have t : x*A.card + (y-x)*boundary G A + (z-y)*cross G A Xᶜ = ∑ a ∈ A, val a := by
    have e (a) (m : a ∈ A) :
        val a = x + (y-x)*((nbr G Aᶜ a).card:ℤ) + (z-y)*((nbr G Xᶜ a).card:ℤ) := by
      have u := degreeSplit reg A a
      have v := degreeSplit reg X a
      have d := deg a m
      have h : (nbr G A a).card ≤ (nbr G X a).card := card_le_card (filter_subset_filter _ sub)
      suffices (nbr G Aᶜ a).card = 0 ∧ (nbr G Xᶜ a).card = 0 ∧ tag G A X a = 0 ∨
          (nbr G Aᶜ a).card = 1 ∧ (nbr G Xᶜ a).card = 0 ∧ tag G A X a = 1 ∨
          (nbr G Aᶜ a).card = 1 ∧ (nbr G Xᶜ a).card = 1 ∧ tag G A X a = 2 by
        rcases this with ⟨p,q,r⟩|⟨p,q,r⟩|⟨p,q,r⟩ <;> simp [val,r,p,q,value]
      rcases (show (nbr G A a).card = 3 ∧ (nbr G X a).card = 3 ∨
          (nbr G A a).card = 2 ∧ (nbr G X a).card = 3 ∨
          (nbr G A a).card = 2 ∧ (nbr G X a).card = 2 by omega) with ⟨p,q⟩|⟨p,q⟩|⟨p,q⟩
      · exact Or.inl ⟨by omega,by omega,by simp [tag,mark,p,q]⟩
      · exact Or.inr (Or.inl ⟨by omega,by omega,by simp [tag,mark,p,q]⟩)
      · exact Or.inr (Or.inr ⟨by omega,by omega,by simp [tag,mark,q]⟩)
    rw [sum_congr rfl e,sum_add_distrib,sum_add_distrib,sum_const,←mul_sum,←mul_sum]
    simp [boundary,cross,mul_comm]
    left;apply sum_congr rfl;intro i _;congr 2;ext;simp [nbr,and_comm]
  rw [t]
  have z : (∑ a ∈ A, val a) = ∑ p ∈ paths G A 0, val (p 0) := by
    refine sum_bij' (fun a _ => fun _ : Fin 1 => a) (fun p _ => p 0) ?_ ?_ (fun _ _ => rfl) ?_ (fun _ _ => rfl)
    · intro a m
      exact mem_paths.mpr ⟨fun _ => m,fun i j e => by omega,fun i j e => by omega⟩
    · exact fun _ m => (mem_paths.mp m).mem _
    intro p _;funext i; exact congrArg p (Fin.ext (by omega))
  rw [z]
  exact sum_le_sum fun p _ => P.base (tag G A X ∘ p)
lemma bound (P : Rate x y z s) (col : G.Coloring (Fin 2))
    (reg : ∀ x, (G.neighborSet x).ncard = 3) (no : long G 4)
    (sub : A ⊆ X) (deg : ∀ v ∈ A, 2 ≤ (nbr G A v).card)
    (bad : ¬ Mixed.Light G col X) :
    4 * (x*A.card + (y-x)*boundary G A + (z-y)*cross G A Xᶜ) ≤ 2*s*A.card*A.card := by
  have a := start_bound P reg sub deg
  have c := step_bound P reg sub deg (k:=0) (by decide)
  have d := step_bound P reg sub deg (k:=1) (by decide)
  have e := step_bound P reg sub deg (k:=2) (by decide)
  have f := step_bound P reg sub deg (k:=3) (by decide)
  have g := upper P col reg no sub deg bad
  rw [growCost reg sub deg] at g
  change _ + 4*creditSum G A X P 4 ≤ _ at g
  simp only [show 0%2=0 by decide,show 1%2≠0 by decide,
    if_true,if_false,sum_const_zero,add_zero] at c d e f
  linarith only [a,c,d,e,f,g]
end Path18
end

-- Base15
noncomputable section
namespace Mixed
open Finset SimpleGraph Classical Grove Alpine Canopy Ten
variable {n P p : ℕ} {G : SimpleGraph (Fin n)} {D X Y : Finset (Fin n)}
set_option maxHeartbeats 1300000 in
lemma leastQ (x : Q G D p X) : ∃ Z, Q G D p Z ∧ ∀ A, Q G D p A → Z.card ≤ A.card := by
  let F := univ.filter (Q G D p)
  obtain ⟨Z,m,l⟩ := exists_min_image F Finset.card (show F.Nonempty from
    ⟨X,mem_filter.mpr ⟨mem_univ _,x⟩⟩)
  exact ⟨Z,(mem_filter.mp m).2,fun A a => l A (mem_filter.mpr ⟨mem_univ _,a⟩)⟩
set_option maxHeartbeats 1300000 in
lemma min12 (col : G.Coloring (Fin 2)) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (no : long G 4) (bad : ¬ SplitFactor G) (top : Top G D P) (pp : 12 ≤ P) :
    regionMin G D 12 96 := by
  intro F f
  obtain ⟨X,x,least⟩ := leastQ f
  refine le_trans ?_ (least F f)
  have old {A} (u : Q G D 12 A) : Narrow G D 12 A := by
    obtain ⟨s,c,t⟩ := u
    unfold fits at t
    rw [smallFloor c] at t
    exact ⟨s,t,c⟩
  have meet12 (A B) (a : Q G D 12 A) (b : Q G D 12 B) : ¬ Disjoint A B := by
    apply meet reg top pp le_rfl _ a b
    intro J K L R j k _ _ _ l r t v
    have := big col reg no (old j)
    unfold fits at t v
    rw [smallFloor (l.le.trans k.2.1)] at t
    rw [smallFloor (r.le.trans j.2.1)] at v
    omega
  have ex : ¬ Light G col X := by
    intro h
    obtain ⟨Y,y,sz,c⟩ := largeCross col reg no bad top x.1 h meet12
    have u := Fourteen.posi reg X Y
    have cost : boundary G (Y \ X) ≤ 11 := by have := x.2.1;have := y.2.1;omega
    have bigV : 13 ≤ (Y \ X).card := by
      have := least Y y
      have t := card_sdiff_add_card_inter X Y
      have s := card_sdiff_add_card_inter Y X
      rw [inter_comm] at t
      omega
    have sm : (Y \ X).card ≤ 14 := by
      by_contra! hi
      exact meet12 _ _ ⟨sdiff_subset.trans y.1,by omega,by
        unfold fits; rwa [smallFloor (by omega : boundary G (Y \ X) ≤ 12)]⟩ x
        (disjoint_left.mpr fun _ m => (mem_sdiff.mp m).2)
    have := (gap col reg no (B:=Y \ X) (by omega) (by omega)).2.1 cost
    omega
  have size := big col reg no (old x)
  have cut := x.2.1
  have mn : Ten.Min G X := ⟨size,cut,fun A s u b => least A ⟨s.trans x.1,b,by
    unfold fits; rwa [smallFloor b]⟩⟩
  let E := exits G X
  obtain ⟨R,r,num,sep⟩ := mn.half reg (Z:=E) Subset.rfl
  let L := E \ R
  let W := X \ L
  have es : E ⊆ X := filter_subset _ _
  have sub : L ⊆ X := sdiff_subset.trans es
  have len : L.card ≤ 6 := by
    have := card_sdiff_add_card_eq_card r
    have cap : E.card ≤ 12 := (countOut X).trans cut
    unfold L;omega
  have sz : W.card + L.card = X.card := card_sdiff_add_card_eq_card sub
  have budget : boundary G W + W.card ≤ 12 + X.card := by
    have drop := strip reg sub (fun _ m => degreeOut reg (mem_sdiff.mp m).1)
    have de : (fun a b : Fin n => Classical.propDecidable (a = b)) = instDecidableEqFin n := Subsingleton.elim _ _
    rw [de] at drop
    change boundary G W + W.card ≤ _ at drop
    omega
  have cost : boundary G W ≤ 18 := by omega
  have keep (y) (m : y ∈ X) : (nbr G (W ∩ exits G X) y).card ≤ 1 := by
    have inc : W ∩ E ⊆ R := by
      intro v a
      obtain ⟨w,e⟩ := mem_inter.mp a
      exact Classical.byContradiction fun b => (mem_sdiff.mp w).2 (mem_sdiff.mpr ⟨e,b⟩)
    exact (card_le_card (filter_subset_filter _ inc)).trans (sep _ m)
  have free : ∀ i ≤ 10, ¬ ringIn G W i := by
    intro i le ring
    obtain ⟨k,e⟩ := evenRing col ring
    have min : 8 < i := lt_of_not_ge (fun a => no _ i a ring)
    rw [show i = 2*5 by omega] at ring
    obtain ⟨S,ss,anc⟩ := anchor reg (by omega) ring
      (fun l h => by by_contra! p; exact no _ _ (by omega : l ≤ 8) h)
    exact ex ⟨S,anc,ss.trans sdiff_subset,
      (present col reg anc ss sdiff_subset keep)⟩
  have order := localOrder col reg free (by omega) cost
  by_contra! h
  have step := @improve (Fin n) _ G W 5 col reg free
  have h1 : 92 ≤ W.card := step (b:=17) (by omega) order (by decide) (by decide)
  have h2 : 96 ≤ W.card := step (b:=15) (by omega) h1 (by decide) (by decide)
  omega
set_option maxHeartbeats 1300000 in
theorem initial15 (col : G.Coloring (Fin 2)) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (no : long G 4) (bad : ¬ SplitFactor G) (top : Top G D P)
    (pp : 15 ≤ P) (den : Density G col) :
    regionMin G D 15 84 ∧ ∀ J K, Q G D 15 J → Q G D 15 K → ¬ Disjoint J K := by
  have wide := through15 col reg no bad top pp den (min12 col reg no bad top (by omega))
  refine ⟨wide,fun J K j k => meet reg top pp le_rfl ?_ j k⟩
  intro B C A E b c cmp _ _ a e na ne
  have := wide B b
  have u := (den.few A na).2.2.2 (by have := c.2.1;omega)
  have v := (den.few E ne).2.2.2 (by have := b.2.1;omega)
  omega
end Mixed
end

-- Hall10
noncomputable section
namespace Ten
open Finset SimpleGraph Classical Grove Alpine Canopy
variable {n k d : ℕ} {G : SimpleGraph (Fin n)} {X T S U : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i j : Fin 2}
structure Pair (G : SimpleGraph (Fin n)) (col : G.Coloring (Fin 2))
    (S T U : Finset (Fin n)) (k d : ℕ) : Prop where
  shores : ∃ i j, i ≠ j ∧ Shore G col ∅ S T i k d ∧ Shore G col ∅ S U j k d
  dis : Disjoint T U
  cover : T ∪ U = Sᶜ
lemma Pair.flip (p : Pair G col S T U k d) : Pair G col S U T k d := by
  obtain ⟨i,j,ne,a,b⟩ := p.shores
  exact ⟨⟨j,i,ne.symm,b,a⟩,p.dis.symm,(union_comm _ _).trans p.cover⟩
lemma Pair.remaining (p : Pair G col S T U k d) (sx : S ⊆ X) :
    X \ T = (X ∩ U) ∪ S := by
  ext v
  have a : v ∈ T ∨ v ∈ U ↔ v ∉ S := by rw [← mem_union,p.cover,mem_compl]
  have b : v ∈ T → v ∈ U → False := fun t u => disjoint_left.mp p.dis t u
  have := @sx v
  simp only [mem_sdiff,mem_union,mem_inter]
  tauto
end Ten
end

-- Last14
noncomputable section
namespace Mixed
open Finset SimpleGraph Classical Grove Alpine Canopy Direct20
variable {n : ℕ} [NeZero n] {G : SimpleGraph (Fin n)} {X : Finset (Fin n)}
def Clear (G : SimpleGraph (Fin n)) (X : Finset (Fin n)) :=
  ∀ m ≤ 12, ¬ ringIn G (Grove.inner G X) m
omit [NeZero n] in
lemma erosion (col : G.Coloring (Fin 2)) (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (lo : 84 ≤ X.card) (free : Clear G X) :
    (boundary G X ≤ 15 → 193 ≤ X.card) ∧ (boundary G X ≤ 12 → 213 ≤ X.card) := by
  constructor
  · intro cost
    by_contra! h
    have test : checkRange 84 192 1 6 15 :=
      checkedRange16 (seq:=[85,108,131,148,161,169,174,176,177,178,181,190,215])
        (by decide) (by decide +kernel)
    obtain ⟨i,b,r⟩ := interval col reg test lo (by omega) cost
    exact free i b r
  · intro cost
    by_contra! h
    have test : checkRange 84 212 1 6 12 :=
      checkedRange16 (seq:=[114,158,186,197,200,201,204,211,228])
        (by decide) (by decide +kernel)
    obtain ⟨i,b,r⟩ := interval col reg test lo (by omega) cost
    exact free i b r
end Mixed
end

-- Choose15
noncomputable section
namespace Mixed
open Finset SimpleGraph Classical Grove Alpine Canopy Ten
variable {n : ℕ} {G : SimpleGraph (Fin n)} {D X Y : Finset (Fin n)}
structure Choice (G : SimpleGraph (Fin n)) (D X : Finset (Fin n)) : Prop where
  q : Q G D 15 X
  min : (regionMin G D 15 X.card ∧ regionMin G D 12 (X.card+9)) ∨
    (boundary G X ≤ 12 ∧ regionMin G D 12 X.card ∧
      ∀ Y, Q G D 15 Y → X.card ≤ Y.card + 8)
set_option maxHeartbeats 1500000 in
lemma upgrade {p : ℕ} (a : Q G D 12 X) (hi : 12 ≤ p) :
    Q G D p X := ⟨a.1,a.2.1.trans hi,a.2.2⟩
set_option maxHeartbeats 1500000 in
theorem choose (top : Top G D 15) : ∃ X, Choice G D X := by
  obtain ⟨A,a,l⟩ := leastQ top.good
  by_cases large : regionMin G D 12 (A.card+9)
  · exact ⟨A,a,.inl ⟨l,large⟩⟩
  unfold regionMin at large
  push Not at large
  obtain ⟨B,b,sz⟩ := large
  obtain ⟨C,c,k⟩ := leastQ b
  refine ⟨C,upgrade c (by decide),.inr ⟨c.2.1,k,?_⟩⟩
  intro Y y
  have := l Y y
  have := k B b
  omega
structure Ready (G : SimpleGraph (Fin n)) (col : G.Coloring (Fin 2))
    (D X : Finset (Fin n)) : Prop where
  top : Top G D 15
  pick : Choice G D X
  den : Density G col
  big : regionMin G D 15 84
  touch : ∀ J K, Q G D 15 J → Q G D 15 K → ¬ Disjoint J K
set_option maxHeartbeats 1500000 in
lemma Ready.fragment {col : G.Coloring (Fin 2)} (r : Ready G col D X)
    (b : boundary G Y ≤ 15) (s : Y ⊆ D) (dj : Disjoint Y X) : ¬ fits G Y :=
  fun t => r.touch Y X ⟨s,b,t⟩ r.pick.q dj
set_option maxHeartbeats 1500000 in
lemma Ready.reject {col : G.Coloring (Fin 2)} (r : Ready G col D X)
    (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (q : Q G D 12 Y) (sz : 13 ≤ (X \ Y).card)
    (exp : 13 ≤ boundary G (X \ Y)) : False := by
  have c := r.pick.q.2.1
  have b := q.2.1
  have p := Fourteen.posi reg X Y
  have sm := r.fragment (Y:=Y \ X) (by omega) (sdiff_subset.trans q.1)
    (disjoint_left.mpr fun _ m => (mem_sdiff.mp m).2)
  obtain ⟨s,_,_,t⟩ := r.den.few _ sm
  have e := card_sdiff_add_card_inter X Y
  have f := card_sdiff_add_card_inter Y X
  rw [inter_comm] at e
  rcases r.pick.min with ⟨_,l⟩|⟨a,l,_⟩
  · have := l _ q; omega
  · have := l _ q; omega
set_option maxHeartbeats 1500000 in
lemma Ready.dark {col : G.Coloring (Fin 2)} (r : Ready G col D X)
    (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (no : long G 4) (bad : ¬ SplitFactor G) : ¬ Light G col X := by
  intro h
  obtain ⟨Y,y,s,e⟩ := largeCross col reg no bad r.top r.pick.q.1 h
    (fun J K j k => r.touch J K (upgrade j (by decide)) (upgrade k (by decide)))
  exact r.reject reg y s e
def Geometry (G : SimpleGraph (Fin n)) (col : G.Coloring (Fin 2)) : Prop :=
  ∀ D X, Ready G col D X → ¬ Light G col X →
  ∀ k, 6 ≤ k → k ≤ 7 → ∀ S, Anchored G S k → S ⊆ Grove.inner G X →
  ∀ (i j : Fin 2), i ≠ j → ∀ B, B ⊆ D → S ⊆ B →
    roots G col i S ⊆ B → Disjoint B (roots G col j S) →
    (boundary G B ≤ 15 → 37 ≤ B.card) ∧ (B.card ≤ 20 → 18 ≤ boundary G B)
set_option maxHeartbeats 1500000 in
lemma Ready.sides {col : G.Coloring (Fin 2)} (r : Ready G col D X)
    (reg : ∀ x, (G.neighborSet x).ncard = 3) (no : long G 4)
    (bad : ¬ SplitFactor G) (geo : Geometry G col)
    {k d : ℕ} {S T U : Finset (Fin n)} (lo : 6 ≤ k) (hi : k ≤ 7)
    (anc : Anchored G S k) (sx : S ⊆ Grove.inner G X)
    (p : Pair G col S T U k d) (good : boundary G D ≤ boundary G (D ∪ T)) : 6 ≤ d := by
  by_contra! less
  obtain ⟨i,j,ne,a,b⟩ := p.shores
  have x := r.pick.q
  have sub := sx.trans (filter_subset _ _)
  have sd := sub.trans x.1
  have u := cutSubmod reg D T
  have v := a.edge
  have cy : boundary G (D ∩ T) ≤ 15 := by omega
  have off : Disjoint (D ∩ T) S := a.off.mono_left inter_subset_right
  have left : roots G col i S ⊆ D ∩ T := subset_inter ((roots_in reg sx).trans x.1) a.contains
  have right : roots G col j S ⊆ X \ (D ∩ T) := fun _ h => mem_sdiff.mpr
    ⟨roots_in reg sx h,fun m => disjoint_left.mp p.dis (mem_inter.mp m).2 (b.contains h)⟩
  have aug : boundary G ((D ∩ T) ∪ S) ≤ 15 := by
    have := anchorCut16 anc
    have := joinCut16 reg off
    have := a.number
    have := (rootCut16 (col:=col) (i:=i) (S:=S) (G:=G) Subset.rfl).trans (crossSub G left Subset.rfl)
    omega
  have g := geo D X r (r.dark reg no bad) k lo hi S anc sx
  have g₁ := g i j ne _ (union_subset inter_subset_left sd) subset_union_right
    (left.trans subset_union_left) (disjoint_left.mpr fun _ h m =>
      (mem_union.mp h).elim (fun l => (mem_sdiff.mp (right m)).2 l) (root_mem m).1)
  have wide := g₁.1 aug
  have q : Q G D 15 ((D ∩ T) ∪ S) := ⟨union_subset inter_subset_left sd,aug,
    (bigFloor aug).trans wide⟩
  have size := r.big _ q
  rw [card_union_of_disjoint off,anc.size] at size
  have y : Q G D 15 (D ∩ T) := ⟨inter_subset_left,cy,(bigFloor cy).trans (by omega)⟩
  have s : S ⊆ X \ (D ∩ T) := fun _ m => mem_sdiff.mpr ⟨sub m,disjoint_left.mp off.symm m⟩
  have g₂ := g j i ne.symm _ (sdiff_subset.trans x.1) s right
    (disjoint_left.mpr fun _ h m => (mem_sdiff.mp h).2 (left m))
  have minU : 18 ≤ (X \ (D ∩ T)).card := by
    have dis : Disjoint S (roots G col j S) := disjoint_left.mpr fun _ l h => (root_mem h).1 l
    have := card_le_card (union_subset s right)
    rw [card_union_of_disjoint dis,anc.size,b.number] at this
    omega
  have cost : 16 ≤ boundary G (X \ (D ∩ T)) := by
    by_contra! e
    have l : boundary G (X \ (D ∩ T)) ≤ 15 := by omega
    exact r.touch _ _ ⟨sdiff_subset.trans x.1,l,(bigFloor l).trans (g₂.1 l)⟩ y
      (disjoint_left.mpr fun _ m => (mem_sdiff.mp m).2)
  have pos := Fourteen.posi reg X (D ∩ T)
  have c := x.2.1
  have small := r.fragment (Y:=(D ∩ T) \ X) (by omega) (sdiff_subset.trans y.1)
    (disjoint_left.mpr fun _ m => (mem_sdiff.mp m).2)
  obtain ⟨s1,s2,_,s4⟩ := r.den.few _ small
  have e := card_sdiff_add_card_inter X (D ∩ T)
  have f := card_sdiff_add_card_inter (D ∩ T) X
  rw [inter_comm X (D ∩ T)] at e
  rcases r.pick.min with ⟨l,_⟩|⟨c12,_,l⟩
  · have := l _ y
    have high := g₂.2 (by omega)
    omega
  · have := l _ y
    have high := g₂.2 (by omega)
    have tiny : ((D ∩ T) \ X).card ≤ 9 := by
      have z := s1 (by omega)
      have := (Ten.gap col reg no (B:=(D ∩ T) \ X) (by omega) (by omega)).2.2
      omega
    omega
end Mixed
end

-- Select15
noncomputable section
namespace Mixed
open Finset SimpleGraph Classical Grove Alpine Canopy Ten Direct20
variable {n : ℕ} {G : SimpleGraph (Fin n)} {D X : Finset (Fin n)}
lemma orient {col : G.Coloring (Fin 2)} (linked : Fourteen.Linked G D) (xd : X ⊆ D) {k d : ℕ} {S T U : Finset (Fin n)}
    (sx : S ⊆ Grove.inner G X) (pair : Pair G col S T U k d) :
    ∃ V W, Pair G col S V W k d ∧ boundary G D ≤ boundary G (D ∪ V) := by
  rcases linked T with good | good
  · exact ⟨_,_,pair,good⟩
  have sd := sx.trans ((filter_subset _ _).trans xd)
  have eq : D ∪ Tᶜ = D ∪ U := by
    ext v
    have a : v ∈ T ∨ v ∈ U ↔ v ∉ S := by rw [← mem_union,pair.cover,mem_compl]
    have b : v ∈ T → v ∈ U → False := fun t u => disjoint_left.mp pair.dis t u
    have := @sd v
    simp only [mem_union,mem_compl]
    tauto
  rw [eq] at good
  exact ⟨_,_,pair.flip,good⟩
lemma Ready.bound {col : G.Coloring (Fin 2)} (r : Ready G col D X)
    (reg : ∀ x, (G.neighborSet x).ncard = 3) (no : long G 4)
    (bad : ¬ SplitFactor G) (geo : Geometry G col)
    {k d : ℕ} {S T U : Finset (Fin n)} (lo : 6 ≤ k) (hi : k ≤ 7)
    (anc : Anchored G S k) (sx : S ⊆ Grove.inner G X)
    (p : Pair G col S T U k d) : 6 ≤ d := by
  obtain ⟨_,_,w,g⟩ := orient r.top.linked r.pick.q.1 sx p
  exact r.sides reg no bad geo lo hi anc sx w g
lemma clearOf (col : G.Coloring (Fin 2))
    (reg : ∀ x, (G.neighborSet x).ncard = 3) (no : long G 4)
    (bad : ¬ SplitFactor G) (dark : ¬ Light G col X)
    (lower : ∀ {k d : ℕ} {S T U : Finset (Fin n)}, 6 ≤ k → k ≤ 7 →
      Anchored G S k → S ⊆ Grove.inner G X → Pair G col S T U k d → 6 ≤ d) :
    Clear G X := by
  intro m limit cy
  obtain ⟨k,e⟩ := evenRing col cy
  have hi : 8 < m := lt_of_not_ge (fun a => no _ m a cy)
  rw [show m = 2*k by omega] at cy
  obtain ⟨S,ss,anc⟩ := anchor reg (by omega) cy (fun l h => by
    by_contra! p
    obtain ⟨j,t⟩ := evenRing col h
    exact no _ _ (by omega : l ≤ 8) h)
  by_cases a : k = 5
  · subst k
    exact dark ⟨_,anc,ss.trans (filter_subset _ _),fun i => by
      have u := roots_in reg (col:=col) (i:=i) ss
      rw [inter_eq_left.mpr u, Direct20.rootCount col i reg anc]
      decide⟩
  have := anc.size
  obtain ⟨i,j,A,B,U,V,d,ne,s,t,dj,all,l,u,_⟩ :=
    Force.divide col reg (blocked14 col reg anc (by omega) bad) (by omega : 7 ≤ S.card) anc.out anc.indep
  have p : Pair G col S (A ∪ B) (U ∪ V) k d := ⟨⟨j,i,ne.symm,
    Canopy.toShore reg anc ne s t all ⟨l,by omega⟩ (by simp),
    Canopy.toShore reg anc ne.symm t s ((union_comm _ _).trans all) ⟨l,by omega⟩ (by simp)⟩,dj,all⟩
  have := lower (by omega) (by omega) anc ss p
  omega
lemma Ready.clear {col : G.Coloring (Fin 2)} (r : Ready G col D X)
    (reg : ∀ x, (G.neighborSet x).ncard = 3) (no : long G 4)
    (bad : ¬ SplitFactor G) (geo : Geometry G col) : Clear G X :=
  clearOf col reg no bad (r.dark reg no bad) (r.bound reg no bad geo)
end Mixed
end

-- Tier
noncomputable section
namespace Tier
open Finset SimpleGraph Classical Grove Alpine Canopy
variable {n : ℕ} {G : SimpleGraph (Fin n)} {D X Y : Finset (Fin n)}
def floorSize (b : ℕ) := if b ≤ 12 then 15 else if b = 13 then 18 else if b = 14 then 25
  else if b = 15 then 37 else if b = 16 then 56 else if b = 17 then 91 else 146
def fits (G : SimpleGraph (Fin n)) (X : Finset (Fin n)) :=
  floorSize (boundary G X) ≤ X.card
def Q (G : SimpleGraph (Fin n)) (D : Finset (Fin n)) (p : ℕ) (X : Finset (Fin n)) :=
  X ⊆ D ∧ boundary G X ≤ p ∧ fits G X
lemma baseFits (h : fits G X) : Mixed.fits G X := by
  unfold fits floorSize at h
  unfold Mixed.fits Mixed.floorSize
  split_ifs at * <;> omega
lemma down {p} (q : Q G D p X) : Mixed.Q G D p X := ⟨q.1,q.2.1,baseFits q.2.2⟩
lemma up {p} (q : Mixed.Q G D p X) (c : p ≤ 15) : Q G D p X := by
  refine ⟨q.1,q.2.1,?_⟩
  have t := q.2.2
  have := q.2.1
  unfold Mixed.fits Mixed.floorSize at t
  unfold fits floorSize
  split_ifs at * <;> omega
def Low (G : SimpleGraph (Fin n)) (D : Finset (Fin n)) (p m : ℕ) :=
  ∀ A, Q G D p A → m ≤ A.card
lemma weaken {X Y : Finset (Fin n)} (a : fits G X)
    (b : boundary G Y ≤ boundary G X) (c : X ⊆ Y) : fits G Y := by
  have := card_le_card c
  unfold fits floorSize at *
  split_ifs at * <;> omega
lemma lowerTop {p : ℕ} (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (top : Mixed.Top G D 18) (hp : p ≤ 18) {Z} (z : Mixed.Q G D p Z) :
    Mixed.Top G D p := by
  have h : boundary G D ≤ p := by
    let F := D.powerset.filter (Mixed.Q G D p)
    obtain ⟨J,m,j⟩ := exists_min_image F (boundary G)
      ⟨Z,mem_filter.mpr ⟨mem_powerset.mpr z.1,z⟩⟩
    have q := (mem_filter.mp m).2
    by_cases eq : J = D
    · exact eq ▸ q.2.1
    have strict := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨q.1,eq⟩)
    obtain ⟨R,s,_,cut⟩ := top.linked.localize reg q.1
      (fun linked => strict.not_ge (top.least J ⟨q.1,q.2.1.trans hp,q.2.2⟩ linked))
    have sub := union_subset q.1 (s.trans sdiff_subset)
    exact False.elim (cut.not_ge (j _ (mem_filter.mpr ⟨mem_powerset.mpr sub,sub,
      cut.le.trans q.2.1,Mixed.weaken q.2.2 cut.le subset_union_left⟩)))
  exact ⟨⟨Subset.rfl,h,top.good.2.2⟩,top.linked,fun J u => top.least J ⟨u.1,u.2.1.trans hp,u.2.2⟩⟩
lemma bases (col : G.Coloring (Fin 2)) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (no : long G 4) (bad : ¬ SplitFactor G) (top : Mixed.Top G D 18)
    (geo : Mixed.Geometry G col) :
    Mixed.regionMin G D 15 193 ∧ Mixed.regionMin G D 12 202 := by
  have den := Mixed.density_of_paths col reg no (Mixed.paths_valid col reg no)
  obtain ⟨big,touch⟩ := Mixed.initial15 col reg no bad top (by decide) den
  by_cases some : ∃ Z, Mixed.Q G D 15 Z
  · obtain ⟨Z,z⟩ := some
    have tt := lowerTop reg top (by decide) z
    obtain ⟨B,pick⟩ := Mixed.choose tt
    have r : Mixed.Ready G col D B := ⟨tt,pick,den,big,touch⟩
    have low := Mixed.erosion col reg (big B pick.q) (r.clear reg no bad geo)
    rcases pick.min with ⟨least,large⟩|⟨cut,least,near⟩
    · have h := low.1 pick.q.2.1
      exact ⟨fun Y y => h.trans (least Y y),fun Y y => le_trans (by omega) (large Y y)⟩
    have := low.2 cut
    exact ⟨fun Y y => by have := near Y y; omega, fun Y y => by have := least Y y; omega⟩
  exact ⟨fun Z z => False.elim (some ⟨Z,z⟩), fun Z z => False.elim (some ⟨Z,Mixed.upgrade z (by decide)⟩)⟩
end Tier
end

-- Cross17
noncomputable section
namespace Tier
open Finset SimpleGraph Classical Grove Alpine Canopy
variable {n p : ℕ} {G : SimpleGraph (Fin n)} {D X Y : Finset (Fin n)} {col : G.Coloring (Fin 2)}
structure Start (G : SimpleGraph (Fin n)) (col : G.Coloring (Fin 2)) (D : Finset (Fin n)) (p : ℕ) : Prop where
  top : Mixed.Top G D 18
  base : Mixed.regionMin G D 15 193
  long12 : Mixed.regionMin G D 12 202
  prev : Low G D (p-1) 161
  lo : 16 ≤ p
  hi : p ≤ 18
lemma lowcaps (den : Mixed.Density G col) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (sm : ¬ fits G X) :
    (boundary G X ≤ 14 → X.card ≤ 20) ∧ (boundary G X ≤ 15 → X.card ≤ 35) ∧
    (boundary G X ≤ 16 → X.card ≤ 54) ∧ (boundary G X ≤ 17 → X.card ≤ 89) := by
  have a : boundary G X ≤ 14 → X.card ≤ 20 := by
    intro b
    apply (den.few X ?_).2.2.2 b
    intro h
    exact sm (up (D:=X) ⟨Subset.rfl,b,h⟩ (by decide)).2.2
  have z := Fourteen.parity reg X
  refine ⟨a,?_⟩
  unfold fits floorSize at sm
  split_ifs at sm <;> omega
lemma Start.touch (r : Start G col D p) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (no : long G 4) (x : Q G D p X) (y : Q G D (p-1) Y) : ¬ Disjoint X Y := by
  refine Mixed.meetWith (fits G) baseFits weaken reg r.top r.hi (by omega) ?_ x y
  intro B C A E b c cmp _ _ a e na ne
  have den := Mixed.density_of_paths col reg no (Mixed.paths_valid col reg no)
  obtain ⟨a1,a2,a3,a4⟩ := lowcaps den reg na
  obtain ⟨e1,e2,e3,e4⟩ := lowcaps den reg ne
  have lo := r.lo
  have hi := r.hi
  have cb := b.2.1
  have cc := c.2.1
  by_cases z : boundary G B ≤ p-1
  · have := r.prev B ⟨b.1,z,b.2.2⟩
    omega
  have big := b.2.2
  unfold fits floorSize at big
  split_ifs at big <;> omega
lemma Start.small (r : Start G col D p) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (no : long G 4) (x : Q G D p X) (cap : boundary G Y ≤ p-1) (s : Y ⊆ D)
    (d : Disjoint Y X) :
    (boundary G Y ≤ 14 → Y.card ≤ 20) ∧ (boundary G Y ≤ 15 → Y.card ≤ 35) ∧
    (boundary G Y ≤ 16 → Y.card ≤ 54) ∧ (boundary G Y ≤ 17 → Y.card ≤ 89) := by
  apply lowcaps (Mixed.density_of_paths col reg no (Mixed.paths_valid col reg no)) reg
  exact fun h => r.touch reg no x ⟨s,cap,h⟩ d.symm
def Swell (G : SimpleGraph (Fin n)) (col : G.Coloring (Fin 2)) (D X : Finset (Fin n)) :=
  ∀ W, X ⊆ W → W ⊆ D → W.card ≤ X.card + 1 → boundary G W ≤ boundary G X → ¬ Mixed.Light G col W
lemma Start.swell (r : Start G col D p) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (no : long G 4) (bad : ¬ SplitFactor G) (x : Q G D p X)
    (sz : ((p = 16 ∧ X.card ≤ 178) ∨ (p = 17 ∧ X.card ≤ 159)) ∨
      (p = 18 ∧ Low G D 17 (X.card+90))) : Swell G col D X := by
  intro W sub wd mw cw h
  have z := r.lo
  have aux {J} (j : Mixed.Q G D 12 J) : Q G D (p-1) J :=
    ⟨j.1,j.2.1.trans (by omega),(up j (by decide)).2.2⟩
  obtain ⟨Y,y,s,u⟩ := Mixed.largeCross col reg no bad r.top wd h
    (fun J K j k => r.touch reg no ⟨j.1,j.2.1.trans (by omega),(aux j).2.2⟩ (aux k))
  have a := Fourteen.posi reg W Y
  have b := y.2.1
  have c := x.2.1
  obtain ⟨_,m,l,v⟩ := r.small reg no x (Y:=Y \ W) (by omega) (sdiff_subset.trans y.1)
    (disjoint_left.mpr fun _ v w => (mem_sdiff.mp v).2 (sub w))
  have left := card_sdiff_add_card_inter W Y
  have right := card_sdiff_add_card_inter Y W
  rw [inter_comm W Y] at left
  rcases sz with early|⟨eq,skip⟩
  · have := r.long12 Y y
    omega
  subst p
  have := skip Y (aux y)
  omega
end Tier
end

-- Swell
noncomputable section
namespace Mixed
open Finset SimpleGraph Classical Grove Alpine Canopy Ten
variable {n k : ℕ} {G : SimpleGraph (Fin n)} {D X W S : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i : Fin 2}
set_option maxHeartbeats 1300000 in
lemma Ready.swell (r : Ready G col D X)
    (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (no : long G 4) (bad : ¬ SplitFactor G)
    (xw : X ⊆ W) (wd : W ⊆ D) (size : W.card ≤ X.card + 1)
    (cheap : boundary G W ≤ boundary G X) : ¬ Light G col W := by
  intro h
  obtain ⟨Y,y,s,u⟩ := largeCross col reg no bad r.top wd h
    (fun J K j k => r.touch J K (upgrade j (by decide)) (upgrade k (by decide)))
  have c := r.pick.q.2.1
  have b := y.2.1
  have p := Fourteen.posi reg W Y
  have sm := r.fragment (Y:=Y \ W) (by omega) (sdiff_subset.trans y.1)
    (disjoint_left.mpr fun _ m l => (mem_sdiff.mp m).2 (xw l))
  obtain ⟨s1,_,_,s4⟩ := r.den.few _ sm
  have e := card_sdiff_add_card_inter W Y
  have f := card_sdiff_add_card_inter Y W
  rw [inter_comm] at e
  rcases r.pick.min with ⟨_,l⟩|⟨a,l,_⟩
  · have := l _ y; omega
  · have := l _ y; omega
set_option maxHeartbeats 1300000 in
lemma extend (reg : ∀ x, (G.neighborSet x).ncard = 3)
    {x y z : Fin n} (m : y ∈ X) (l : z ∈ X) (a : G.Adj x y)
    (b : G.Adj x z) (ne : y ≠ z) :
    boundary G (insert x X) ≤ boundary G X := by
  by_cases h : x ∈ X
  · rw [insert_eq_of_mem h]
  have low : 2 ≤ cross G {x} X := by
    rw [cross,sum_singleton]
    have sub : ({y,z} : Finset (Fin n)) ⊆ nbr G X x :=
      insert_subset (mem_filter.mpr ⟨m,a⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨l,b⟩))
    simpa [ne] using card_le_card sub
  have join := joinCut16 reg (disjoint_singleton_left.mpr h)
  rw [singleton_union] at join
  have c := boundary_eq reg {x}
  rw [card_singleton] at c
  omega
set_option maxHeartbeats 1300000 in
lemma fewmissing (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (col : G.Coloring (Fin 2)) (anc : Anchored G S 5)
    (sx : S ⊆ X) (few : ∀ i, (S.filter fun x => x ∈ exits G X ∧ col x ≠ i).card ≤ 2) (i : Fin 2) :
    3 ≤ (roots G col i S ∩ X).card := by
  let R := roots G col i S \ X
  let J := S.filter fun x => x ∈ exits G X ∧ col x ≠ i
  have js : J ⊆ S := filter_subset _ _
  have source : R.card ≤ J.card := by
    have low : R.card ≤ cross G R J := by
      rw [show R.card = ∑ _v ∈ R, (1:ℕ) by simp]
      apply sum_le_sum
      intro v m
      obtain ⟨r,out⟩ := mem_sdiff.mp m
      obtain ⟨_,vi,x,xs,e⟩ := root_mem r
      have xe : x ∈ exits G X := mem_filter.mpr
        ⟨sx xs,card_pos.mpr ⟨v,mem_filter.mpr ⟨mem_compl.mpr out,e.symm⟩⟩⟩
      exact card_pos.mpr ⟨x,mem_filter.mpr
        ⟨mem_filter.mpr ⟨xs,xe,fun h => col.valid e (vi.trans h.symm)⟩,e⟩⟩
    rw [swapCross] at low
    refine low.trans ?_
    rw [show J.card = ∑ _x ∈ J, (1:ℕ) by simp]
    apply sum_le_sum
    intro x m
    apply card_le_one.mpr
    intro v r w t
    obtain ⟨vr,e⟩ := mem_filter.mp r
    obtain ⟨wt,f⟩ := mem_filter.mp t
    exact anc.indep e f (fun h => (root_mem (mem_sdiff.mp vr).1).1 (h.mp (js m)))
      (fun h => (root_mem (mem_sdiff.mp wt).1).1 (h.mp (js m)))
  have eq := card_sdiff_add_card_inter (roots G col i S) X
  rw [Direct20.rootCount col i reg anc] at eq
  have : J.card ≤ 2 := few i
  unfold R at source
  omega
end Mixed
end

-- RootSeparation
noncomputable section
namespace Mixed
open Finset SimpleGraph Classical Grove Alpine Canopy Ten
variable {n k : ℕ} {G : SimpleGraph (Fin n)} {D X W S : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i : Fin 2}
set_option maxHeartbeats 1300000 in
lemma separate
    (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (no : long G 4) (subX : X ⊆ D)
    (swell : ∀ W, X ⊆ W → W ⊆ D → W.card ≤ X.card + 1 →
      boundary G W ≤ boundary G X → ¬ Light G col W)
    (hi : k ≤ 7) (anc : Anchored G S k) (sx : S ⊆ Grove.inner G X)
    {x : Fin n} (xd : x ∈ D) (out : x ∉ S) :
    (nbr G (roots G col i S) x).card ≤ 1 := by
  apply card_le_one.mpr
  intro y m z l
  obtain ⟨yr,a⟩ := mem_filter.mp m
  obtain ⟨zr,b⟩ := mem_filter.mp l
  by_contra ne
  let W := insert x X
  have xw : X ⊆ W := subset_insert _ _
  have wd : W ⊆ D := insert_subset xd subX
  have small : W.card ≤ X.card + 1 := card_insert_le _ _
  have yx := roots_in reg sx yr
  have zx := roots_in reg sx zr
  have dark := swell W xw wd small (extend reg yx zx a b ne)
  let B := insert x (insert y (insert z S))
  have sub : S ⊆ B := by intro w h; simp [B,h]
  have bw : B ⊆ W := insert_subset (mem_insert_self _ _)
    (insert_subset (xw yx) (insert_subset (xw zx) (sx.trans ((filter_subset _ _).trans xw))))
  have free : ∀ m ≤ 10, ¬ ringIn G B m := by
    intro m le ring
    obtain ⟨h,hh⟩ := evenRing col ring
    have min : 8 < m := lt_of_not_ge (fun e => no _ _ e ring)
    rw [show m = 2*5 by omega] at ring
    obtain ⟨C,c,d⟩ := anchor reg (by omega) ring
      (fun t w => by by_contra! p;exact no _ _ (by omega : t ≤ 2*4) w)
    have cw := c.trans bw
    refine dark ⟨C,d,cw,fewmissing reg col d cw ?_⟩
    intro j
    let J := C.filter fun v => v ∈ exits G W ∧ col v ≠ j
    have cover (v) (m : v ∈ J) : (v=x ∨ v=y ∨ v=z) ∧ col v ≠ j := by
      obtain ⟨cv,e,neq⟩ := mem_filter.mp m
      refine ⟨?_,neq⟩
      have bb := c cv
      simp only [B,mem_insert] at bb
      rcases bb with h|h|h|vs
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr h)
      have deg := (mem_filter.mp (sx vs)).2
      have high := card_le_card (filter_subset_filter (G.Adj v) xw)
      have low := degreeOut reg e
      change (nbr G X v).card ≤ (nbr G W v).card at high
      omega
    change J.card ≤ 2
    have yi := (root_mem yr).2.1
    have zi := (root_mem zr).2.1
    have xi := col.valid a
    by_cases jj : j = i
    · have h : J ⊆ {x} := by
        intro v m
        rw [mem_singleton]
        rcases cover _ m with ⟨h|h|h,f⟩
        · exact h
        · subst v;omega
        · subst v;omega
      simpa using (card_le_card h).trans (show ({x} : Finset (Fin n)).card ≤ 2 by simp)
    · have h : J ⊆ {y,z} := by
        intro v m
        simp only [mem_insert,mem_singleton]
        rcases cover _ m with ⟨h|h,f⟩
        · subst v;omega
        exact h
      simpa [ne] using card_le_card h
  have cap := LocalTen.single col free anc hi sub
    (show ({y,z} : Finset (Fin n)) ⊆ B from insert_subset (by simp [B]) (singleton_subset_iff.mpr (by simp [B]))) (show x ∈ B by simp [B]) out
    (insert_subset yr (singleton_subset_iff.mpr zr))
  exact ne (card_le_one.mp cap y (mem_filter.mpr ⟨by simp,a⟩) z (mem_filter.mpr ⟨by simp,b⟩))
end Mixed
end

-- Incidence
noncomputable section
namespace Mixed
open Finset SimpleGraph Classical Grove Alpine Canopy Ten
variable {n k : ℕ} {G : SimpleGraph (Fin n)} {D X W S : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i : Fin 2}
variable {B A R F : Finset (Fin n)} {j : Fin 2}
structure ShoreParts (G : SimpleGraph (Fin n)) (col : G.Coloring (Fin 2))
    (i j : Fin 2) (S R A F : Finset (Fin n)) (k : ℕ) : Prop where
  cycle : Anchored G S k
  eq : R = roots G col i S
  other : i ≠ j
  left : ∀ a ∈ A, col a = i
  right : ∀ b ∈ F, col b = j
  off : Disjoint S (R ∪ A ∪ F)
  adj : Disjoint R A
  few : ∀ x ∈ F, (nbr G R x).card ≤ 1
set_option maxHeartbeats 1300000 in
lemma monoCost (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (P : Finset (Fin n)) (h : ∀ p ∈ P, col p = i) : boundary G P = 3*P.card := by
  have empty (x) (m : x ∈ P) : nbr G P x = ∅ := by
    refine eq_empty_of_forall_notMem fun y l => ?_
    exact rootFree h m y (mem_filter.mp l).2 (mem_filter.mp l).1
  have := boundary_eq reg P
  have e : darts G P = 0 := sum_eq_zero fun x m => by rw [empty x m,card_empty]
  omega
set_option maxHeartbeats 1300000 in
lemma partitionPlus
    (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (anc : Anchored G S k)
    (ne : i ≠ j) (sb : S ⊆ B)
    (rb : roots G col i S ⊆ B) (off : Disjoint B (roots G col j S))
    (spread : ∀ x ∈ B, x ∉ S → (nbr G (roots G col i S) x).card ≤ 1) :
    ∃ R A F, ShoreParts G col i j S R A F k ∧ B.card = 3*k+A.card+F.card ∧
      boundary G B + 2*(cross G F R + cross G F A) = 3*k+3*(A.card+F.card) ∧ A ⊆ B ∧ F ⊆ B := by
  let R := roots G col i S
  let L := B \ (S ∪ R)
  let A := L.filter fun x => col x = i
  let F := L.filter fun x => col x ≠ i
  have base : S ∪ R ⊆ B := union_subset sb rb
  have dis : Disjoint S R := disjoint_left.mpr fun _ l h => (root_mem h).1 l
  have number : R.card = k := Direct20.rootCount col i reg anc
  have split : A ∪ F = L := filter_union_filter_not_eq _ _
  have al : A ⊆ L := filter_subset _ _
  have fl : F ⊆ L := filter_subset _ _
  have color (a) (h : a ∈ A) := (mem_filter.mp h).2
  have other (b) (h : b ∈ F) : col b = j := by have := (mem_filter.mp h).2;omega
  have rc : ∀ a ∈ R, col a = i := fun _ h => (root_mem h).2.1
  have af : Disjoint A F := disjoint_left.mpr fun _ a f => (mem_filter.mp f).2 (color _ a)
  have ra : Disjoint R A := disjoint_left.mpr fun _ h t =>
    (mem_sdiff.mp (al t)).2 (mem_union_right _ h)
  have rf : Disjoint R F := disjoint_left.mpr fun _ h t =>
    (mem_sdiff.mp (fl t)).2 (mem_union_right _ h)
  have sl : Disjoint S L := disjoint_left.mpr fun _ h t =>
    (mem_sdiff.mp t).2 (mem_union_left _ h)
  have few (x) (h : x ∈ F) : (nbr G R x).card ≤ 1 :=
    spread x (mem_sdiff.mp (fl h)).1
      (fun a => (mem_sdiff.mp (fl h)).2 (mem_union_left _ a))
  have o : Disjoint S (R ∪ A ∪ F) := by
    rw [union_assoc,split,disjoint_union_right]; exact ⟨dis,sl⟩
  have length := card_sdiff_add_card_eq_card base
  rw [card_union_of_disjoint dis,number,anc.size] at length
  have s : L.card = A.card + F.card := split ▸ card_union_of_disjoint af
  change L.card + _ = _ at length
  refine ⟨R,A,F,⟨anc,rfl,ne,color,other,o,ra,few⟩,by omega,?_,
    fun _ h => (mem_sdiff.mp (al h)).1,fun _ h => (mem_sdiff.mp (fl h)).1⟩
  have count : cross G R S = k := by
    have once (v) (h : v ∈ R) : (nbr G S v).card = 1 := by
      obtain ⟨e,_,w,u,f⟩ := root_mem h
      refine le_antisymm (card_le_one.mpr ?_) (card_pos.mpr ⟨w,mem_filter.mpr ⟨u,f⟩⟩)
      intro a m b n
      exact anc.indep (mem_filter.mp m).2 (mem_filter.mp n).2
        (fun z => e (z.mpr (mem_filter.mp m).1)) (fun z => e (z.mpr (mem_filter.mp n).1))
    rw [cross,sum_const_nat once,number,mul_one]
  have zero : cross G L S = 0 := by
    apply sum_eq_zero
    intro x h
    apply Finset.card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro y u
    obtain ⟨m,e⟩ := mem_filter.mp u
    obtain ⟨b,w⟩ := mem_sdiff.mp h
    have ns : x ∈ Sᶜ := mem_compl.mpr (fun z => w (mem_union_left _ z))
    by_cases q : col x = i
    · exact w (mem_union_right _ (show x ∈ R from mem_filter.mpr
        ⟨ns,q,fun z => mem_compl.mp (z y e) m⟩))
    · exact disjoint_left.mp off b (mem_filter.mpr ⟨ns,by omega,fun z => mem_compl.mp (z y e) m⟩)
  have cost := joinCut16 reg o
  rw [show S ∪ (R ∪ A ∪ F) = B by rw [union_assoc,split,← union_assoc,union_sdiff_of_subset base],
    swapCross,union_assoc R A F,split,swapCross,splitCross G S (T:=R) (R:=L) (disjoint_left.mpr fun _ h t => (mem_sdiff.mp t).2 (mem_union_right _ h)),swapCross G S R,swapCross G S L,
      count,zero,anchorCut16 anc,←split,←union_assoc R A F] at cost
  have second := joinCut16 reg (disjoint_union_left.mpr ⟨rf,af⟩)
  rw [swapCross,splitCross G F (T:=R) (R:=A) ra,monoCost reg F other,
    monoCost reg (R ∪ A) (i:=i) (col:=col) (fun v h => (mem_union.mp h).elim (rc _) (color _)),
    card_union_of_disjoint ra,number] at second
  omega
set_option maxHeartbeats 1300000 in
lemma partitionG
    (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (anc : Anchored G S k)
    (ne : i ≠ j) (sb : S ⊆ B)
    (rb : roots G col i S ⊆ B) (off : Disjoint B (roots G col j S))
    (spread : ∀ x ∈ B, x ∉ S → (nbr G (roots G col i S) x).card ≤ 1) :
    ∃ R A F, ShoreParts G col i j S R A F k ∧ B.card = 3*k+A.card+F.card ∧
      boundary G B + 2*(cross G F R + cross G F A) = 3*k+3*(A.card+F.card) := by
  obtain ⟨R,A,F,h,size,cut,_⟩ := partitionPlus reg anc ne sb rb off spread
  exact ⟨R,A,F,h,size,cut⟩
end Mixed
end

-- CasesG
noncomputable section
namespace Mixed
open Finset SimpleGraph Classical Grove Alpine Canopy Ten
variable {n k : ℕ} {G : SimpleGraph (Fin n)} {D X W S : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i : Fin 2}
variable {B A R F : Finset (Fin n)} {j : Fin 2}
set_option maxHeartbeats 1300000 in
lemma ShoreParts.tiny (s : ShoreParts G col i j S R A F k)
    (lo : 6 ≤ k) (sz : 3*k+A.card+F.card ≤ 20) :
    18 + 2*(cross G F R + cross G F A) ≤ 3*k+3*(A.card+F.card) := by
  have m : cross G F R ≤ F.card := by
    simpa [cross] using sum_le_sum (s:=F) (fun x h => s.few x h)
  have l : cross G F A ≤ F.card * A.card := by
    simpa [cross,nbr] using sum_le_sum (s:=F)
      (fun x _ => card_le_card (filter_subset (G.Adj x) A))
  have b : A.card ≤ 2 := by omega
  interval_cases h : A.card <;> omega
def Reject (k a b l m q t : ℕ) : Prop :=
  k = 6 ∧ t = 1 ∧
  ((a = 7 ∧ b = 10 ∧ l = 18 ∧ m = 9 ∧ q = 6) ∨
   (a = 8 ∧ b = 9 ∧ l = 19 ∧ m = 8 ∧ q = 8))
set_option maxHeartbeats 1300000 in
set_option maxHeartbeats 4000000 in
lemma casesG {a b l m q t : ℕ} (lo : 6 ≤ k) (hi : k ≤ 7)
    (small : 3*k+a+b ≤ 36) (cheap : 3*k+3*(a+b) ≤ 15+2*(m+l))
    (h : m+t ≤ b) (d : l ≤ 3*a) (r : l ≤ b+q+2*t)
    (cap : q+t ≤ b)
    (proj : 10*q+24*t ≤ a*a+5*a)
    (label : 4*(l+2*m)+3*k ≤ k*k+6*a+8*b+4*t) :
    Reject k a b l m q t := by
  have u : a ≤ 10 := by omega
  unfold Reject
  rcases (show k=6 ∨ k=7 by omega) with hk|hk <;>
    rw [hk] at label <;> interval_cases e : a <;> (first | omega | (have : t ≤ 6 := by omega); interval_cases t <;> omega)
def Pairs (G : SimpleGraph (Fin n)) (A F : Finset (Fin n)) (d : ℕ) :=
  (F.filter fun x => (nbr G A x).card = d).card
set_option maxHeartbeats 1300000 in
lemma ShoreParts.units (s : ShoreParts G col i j S R A F k)
    (reg : ∀ x, (G.neighborSet x).ncard = 3) :
    cross G F R + Pairs G A F 3 ≤ F.card ∧
    cross G F A ≤ 3*A.card ∧
    cross G F A ≤ F.card + Pairs G A F 2 + 2*Pairs G A F 3 ∧
    Pairs G A F 2 + Pairs G A F 3 ≤ F.card := by
  have d (x) : (nbr G A x).card + (nbr G R x).card ≤ 3 := by
    rw [← nb_union G x s.adj.symm]
    exact (card_le_card (filter_subset_filter _ (subset_univ _))).trans_eq (degree reg _)
  have l : cross G F A ≤ 3*A.card := by
    rw [swapCross,mul_comm]
    exact sum_le_card_nsmul _ _ _ (fun x _ =>
      (card_le_card (filter_subset_filter _ (subset_univ _))).trans_eq (degree reg _))
  refine ⟨?_,l,?_,?_⟩
  · rw [Pairs,card_filter,cross,←sum_add_distrib,show F.card = ∑ _x ∈ F, (1:ℕ) by simp]
    apply sum_le_sum
    intro x h
    have := s.few _ h
    have := d x
    split_ifs <;> omega
  · rw [Pairs,Pairs,card_filter,card_filter,cross,show F.card = ∑ _x ∈ F, (1:ℕ) by simp,
      mul_sum,←sum_add_distrib,←sum_add_distrib]
    apply sum_le_sum
    intro x _
    have := d x
    split_ifs <;> omega
  · rw [Pairs,Pairs,card_filter,card_filter,←sum_add_distrib,show F.card = ∑ _x ∈ F, (1:ℕ) by simp]
    apply sum_le_sum
    intro x _
    split_ifs <;> omega
end Mixed
end

-- PathsG
noncomputable section
namespace Mixed
open Finset SimpleGraph Classical Grove Alpine Canopy Ten
variable {n k : ℕ} {G : SimpleGraph (Fin n)} {D X W S : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i : Fin 2}
variable {x y u v z w a b : Fin n} {F A P : Finset (Fin n)}
def hop (G : SimpleGraph (Fin n)) (x y b : Fin n) : ℕ :=
  if G.Adj x b ∧ G.Adj y b ∧ x ≠ y then 1 else 0
def count2 (G : SimpleGraph (Fin n)) (F : Finset (Fin n)) (x y : Fin n) :=
  ∑ b ∈ F, hop G x y b
set_option maxHeartbeats 1300000 in
lemma hop_pos : 0 < hop G x y b ↔ G.Adj x b ∧ G.Adj y b ∧ x ≠ y := by
  unfold hop;split <;> simp_all
set_option maxHeartbeats 1300000 in
lemma hop_sym : hop G x y b = hop G y x b := by simp [hop,and_comm,and_left_comm,ne_comm,and_assoc]
set_option maxHeartbeats 1300000 in
lemma count_sym : count2 G F x y = count2 G F y x :=
  sum_congr rfl fun _ _ => hop_sym
set_option maxHeartbeats 1300000 in
lemma cpos : 0 < count2 G F x y ↔ ∃ b ∈ F, 0 < hop G x y b := by
  constructor
  · intro l; by_contra! h
    have e : count2 G F x y = 0 := sum_eq_zero fun b m => by have := h b m;omega
    omega
  · rintro ⟨b,h,l⟩
    exact l.trans_le (single_le_sum (f:=hop G x y) (fun _ _ => Nat.zero_le _) h)
structure Safe (G : SimpleGraph (Fin n)) : Prop where
  reg : ∀ x, (G.neighborSet x).ncard = 3
  clear : Grove.clear G univ 4
set_option maxHeartbeats 1300000 in
lemma Safe.pick (s : Safe G) (x u v : Fin n) :
    ∃ b, G.Adj b x ∧ u ≠ b ∧ v ≠ b := by
  by_contra! h
  have sub : nbr G univ x ⊆ {u,v} := by
    intro b m
    simp only [mem_insert,mem_singleton]
    have := h b (mem_filter.mp m).2.symm
    grind
  have := card_le_card sub
  have : ({u,v} : Finset (Fin n)).card ≤ 2 := card_le_two
  have := degree s.reg x
  omega
set_option maxHeartbeats 1300000 in
lemma two (h : 0 < hop G x y u) (ne : u ≠ b) :
    [x,u,y] ∈ ball G univ 4 b x := by
  obtain ⟨p,q,d⟩ := hop_pos.mp h
  exact toBall (prepend p (mem_univ _) ne
    (prepend (j:=0) q.symm (mem_univ _) d.symm (mem_singleton_self [y]))) (by decide)
set_option maxHeartbeats 1300000 in
lemma four (h : 0 < hop G x z u) (t : 0 < hop G y z v)
    (diff : u ≠ v) (ne : u ≠ b) :
    [x,u,z,v,y] ∈ ball G univ 4 b x := by
  obtain ⟨p,q,d⟩ := hop_pos.mp h
  obtain ⟨l,r,g⟩ := hop_pos.mp t
  exact toBall (prepend p (mem_univ _) ne
    (prepend q.symm (mem_univ _) d.symm (prepend r (mem_univ _) diff.symm
    (prepend (j:=0) l.symm (mem_univ _) g (mem_singleton_self [y]))))) (by decide)
set_option maxHeartbeats 1300000 in
lemma atMostOne {f : Fin n → ℕ} (u : ∀ x ∈ F, f x ≤ 1)
    (p : ∀ x ∈ F, ∀ y ∈ F, 0 < f x → 0 < f y → x = y) :
    ∑ x ∈ F, f x ≤ 1 := by
  by_cases e : ∃ x ∈ F, 0 < f x
  · obtain ⟨x,h,l⟩ := e
    rw [sum_eq_single_of_mem x h (fun y m ne => by by_contra! t; exact ne (p y m x h (by omega) l))]
    exact u x h
  push Not at e
  exact (sum_eq_zero (s:=F) (f:=f) fun x h => by have := e x h;omega).le.trans (by decide)
set_option maxHeartbeats 1300000 in
lemma Safe.one (s : Safe G) (F : Finset (Fin n)) (x y : Fin n) :
    count2 G F x y ≤ 1 := by
  refine atMostOne (fun _ _ => by unfold hop;split <;> decide) ?_
  intro u _ v _ h t
  obtain ⟨b,e,a,c⟩ := s.pick x u v
  have eq := same s.clear (mem_univ _) e (two h a) (two t c) rfl
  simpa using eq
def via (G : SimpleGraph (Fin n)) (F : Finset (Fin n)) (x y z : Fin n) :=
  count2 G F x z * count2 G F y z -
  ∑ b ∈ F, hop G x z b * hop G y z b
set_option maxHeartbeats 1300000 in
lemma viaPos (h : 0 < via G F x y z) :
    ∃ u v, 0 < hop G x z u ∧ 0 < hop G y z v ∧ u ≠ v := by
  unfold via at h
  have a : 0 < count2 G F x z := by by_contra! e; rw [show count2 G F x z=0 by omega,zero_mul] at h;omega
  have b : 0 < count2 G F y z := by by_contra! e; rw [show count2 G F y z=0 by omega,mul_zero] at h;omega
  obtain ⟨u,i,t⟩ := cpos.mp a
  obtain ⟨v,j,l⟩ := cpos.mp b
  by_cases r : u = v
  · subst v
    by_contra! bad
    have e : count2 G F x z = hop G x z u := sum_eq_single_of_mem _ i
      (fun w _ ne => by by_contra! k; exact ne (bad w u (by omega) l))
    have f : count2 G F y z = hop G y z u := sum_eq_single_of_mem _ i
      (fun w _ ne => by by_contra! k; exact ne (bad u w t (by omega)).symm)
    rw [e,f] at h
    have := single_le_sum (f:=fun b => hop G x z b * hop G y z b) (fun _ _ => Nat.zero_le _) i
    omega
  exact ⟨u,v,t,l,r⟩
set_option maxHeartbeats 1300000 in
lemma Safe.bound (s : Safe G) (x y : Fin n) (F A : Finset (Fin n)) :
    (if x=y then 1 else 0) + count2 G F x y +
    ∑ z ∈ A, count2 G F x z * count2 G F y z ≤
    1 + ∑ z ∈ A, ∑ b ∈ F, hop G x z b * hop G y z b := by
  have one : ∑ z ∈ A, via G F x y z ≤ 1 := by
    refine atMostOne (fun z _ => (Nat.sub_le _ _).trans ?_) ?_
    · simpa using Nat.mul_le_mul (s.one F x z) (s.one F y z)
    intro z _ w _ a c
    obtain ⟨u,v,p,q,d⟩ := viaPos a
    obtain ⟨r,t,l,j,i⟩ := viaPos c
    obtain ⟨b,e,m,n⟩ := s.pick x u r
    have := same s.clear (mem_univ _) e (four p q d m) (four l j i n) rfl
    simp at this;tauto
  have together : (if x=y then 1 else 0) + count2 G F x y +
      ∑ z ∈ A, via G F x y z ≤ 1 := by
    have cc := s.one F x y
    by_cases some : ∃ z ∈ A, 0 < via G F x y z
    · obtain ⟨z,_,p⟩ := some
      obtain ⟨u,v,h,l,d⟩ := viaPos p
      have ne : x ≠ y := by
        rintro rfl
        obtain ⟨b,e,m,n⟩ := s.pick x u v
        have := same s.clear (mem_univ _) e (two h m) (two l n) rfl
        simp at this;contradiction
      have zero : count2 G F x y = 0 := by
        by_contra! r
        obtain ⟨w,_,g⟩ := cpos.mp (show 0 < count2 G F x y by omega)
        obtain ⟨b,e,m,n⟩ := s.pick x u w
        have := same s.clear (mem_univ _) e (four h l d m) (two g n) rfl
        simp at this
      rw [if_neg ne];omega
    push Not at some
    rw [sum_eq_zero (s:=A) (f:=via G F x y) (fun z m => by have := some z m;omega)]
    split
    · subst y;simp [count2,hop]
    omega
  have e : ∑ z ∈ A, count2 G F x z * count2 G F y z ≤
      (∑ z ∈ A, via G F x y z) + ∑ z ∈ A, ∑ b ∈ F, hop G x z b * hop G y z b := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro z _;unfold via;omega
  omega
end Mixed
end

-- CapacityG
noncomputable section
namespace Mixed
open Finset SimpleGraph Classical Grove Alpine Canopy Ten
variable {n k : ℕ} {G : SimpleGraph (Fin n)} {D X W S : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i : Fin 2}
variable {x y u v z w a b : Fin n} {F A P : Finset (Fin n)}
def fan (G : SimpleGraph (Fin n)) (P : Finset (Fin n)) (x b : Fin n) :=
  ∑ y ∈ P, hop G y x b
def reach (G : SimpleGraph (Fin n)) (P F : Finset (Fin n)) (x : Fin n) :=
  ∑ y ∈ P, count2 G F y x
set_option maxHeartbeats 1300000 in
lemma reach_sum : reach G P F x = ∑ b ∈ F, fan G P x b := by
  unfold reach count2 fan; rw [sum_comm]
set_option maxHeartbeats 1300000 in
lemma fan_eq : fan G P x b =
    if G.Adj x b then ((nbr G P b).erase x).card else 0 := by
  unfold fan
  split
  next h =>
    have eq : (nbr G P b).erase x = P.filter (fun y => G.Adj y b ∧ G.Adj x b ∧ y ≠ x) := by
      ext y;simp [nbr,h,adj_comm];tauto
    rw [eq,card_filter];rfl
  next h => simp [hop,h]
set_option maxHeartbeats 1300000 in
lemma Safe.row (s : Safe G) (x : Fin n) (F P A : Finset (Fin n)) :
    (if x ∈ P then 1 else 0) + reach G P F x +
      ∑ z ∈ A, count2 G F x z * reach G P F z ≤
      P.card + ∑ z ∈ A, ∑ b ∈ F, hop G x z b * fan G P z b := by
  have t := sum_le_sum (s:=P) (fun y _ => s.bound x y F A)
  simp only [sum_add_distrib] at t
  rw [sum_comm (s:=P) (t:=A),sum_comm (s:=P) (t:=A)] at t
  simp_rw [sum_comm (s:=P) (t:=F),←mul_sum] at t
  have flip : (∑ y ∈ P, count2 G F x y) = reach G P F x := sum_congr rfl fun _ _ => count_sym
  rw [flip] at t
  simpa only [reach,fan,sum_ite_eq,sum_const,smul_eq_mul,mul_one] using t
set_option maxHeartbeats 1300000 in
lemma Safe.tot (s : Safe G) (F P A : Finset (Fin n)) :
    P.card + (∑ x ∈ P, reach G P F x) +
      ∑ z ∈ A, reach G P F z * reach G P F z ≤
      P.card * P.card + ∑ z ∈ A, ∑ b ∈ F, fan G P z b * fan G P z b := by
  have t := sum_le_sum (s:=P) (fun x _ => s.row x F P A)
  simp only [sum_add_distrib] at t
  rw [sum_comm (s:=P) (t:=A),sum_comm (s:=P) (t:=A)] at t
  simp_rw [sum_comm (s:=P) (t:=F),←sum_mul] at t
  have eq : (∑ x ∈ P, if x ∈ P then 1 else 0) = P.card := by
    rw [sum_const_nat (m:=1) (fun x m => if_pos m),mul_one]
  rw [eq] at t
  simpa only [reach,fan,sum_const,smul_eq_mul] using t
set_option maxHeartbeats 1300000 in
lemma fanSum (G : SimpleGraph (Fin n)) (P : Finset (Fin n)) (b : Fin n) :
    ∑ x ∈ P, fan G P x b = (nbr G P b).card * ((nbr G P b).card - 1) := by
  have e (x) (h : x ∈ P) : fan G P x b =
      if G.Adj b x then (nbr G P b).card-1 else 0 := by
    rw [fan_eq,adj_comm];split
    next t => exact card_erase_of_mem (mem_filter.mpr ⟨h,t⟩)
    rfl
  rw [sum_congr rfl e,←sum_filter,sum_const,smul_eq_mul]
  rfl
set_option maxHeartbeats 1300000 in
lemma dd (n : ℕ) : 5*n ≤ n*n+6 := by
  by_cases h : n ≤ 2
  · interval_cases n <;> decide
  nlinarith
end Mixed
end

-- AxisG
noncomputable section
namespace Mixed
open Finset SimpleGraph Classical Grove Alpine Canopy Ten
variable {n k : ℕ} {G : SimpleGraph (Fin n)} {D X W S : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i : Fin 2}
variable {x y u v z w a b : Fin n} {F A P : Finset (Fin n)}
def slack (n : ℕ) := n*n+6-5*n
set_option maxHeartbeats 1300000 in
lemma slack_id (n : ℕ) : slack n + 5*n = n*n+6 := Nat.sub_add_cancel (dd n)
set_option maxHeartbeats 1300000 in
lemma slack_top {n : ℕ} (h : slack n = 0) : n ≤ 3 := by
  have := slack_id n
  by_contra! h
  nlinarith
set_option maxHeartbeats 1300000 in
lemma Aggregate (G : SimpleGraph (Fin n)) (A F : Finset (Fin n)) :
    (∑ x ∈ A, slack (reach G A F x)) + 5*(∑ x ∈ A, reach G A F x) =
    (∑ x ∈ A, reach G A F x * reach G A F x) + 6*A.card := by
  rw [mul_sum,←sum_add_distrib,show 6*A.card = ∑ _x ∈ A, (6:ℕ) by simp [mul_comm],←sum_add_distrib]
  exact sum_congr rfl fun x _ => slack_id _
set_option maxHeartbeats 1300000 in
lemma Safe.axis (s : Safe G) (A F : Finset (Fin n)) :
    10*Pairs G A F 2 + 24*Pairs G A F 3 + (∑ x ∈ A, slack (reach G A F x)) ≤
    A.card*A.card + 5*A.card := by
  have e : 10*Pairs G A F 2 + 24*Pairs G A F 3 +
      (∑ z ∈ A, ∑ b ∈ F, fan G A z b * fan G A z b) = 6*(∑ x ∈ A, reach G A F x) := by
    simp_rw [reach_sum (G:=G) (F:=F) (P:=A)]
    rw [sum_comm (s:=A) (t:=F),sum_comm (s:=A) (t:=F),Pairs,Pairs,card_filter,card_filter,
      mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib,mul_sum]
    apply sum_congr rfl
    intro b _
    let d := (nbr G A b).card
    have e (x) (m : x ∈ A) : fan G A x b * fan G A x b = fan G A x b * (d-1) := by
      rw [fan_eq]
      split
      next h => rw [card_erase_of_mem (show x ∈ nbr G A b from mem_filter.mpr ⟨m,h.symm⟩)]
      simp
    rw [sum_congr rfl e,←sum_mul,fanSum]
    have hi : d ≤ 3 := (card_le_card (filter_subset_filter _ (subset_univ _))).trans_eq (degree s.reg _)
    unfold d at *
    interval_cases eq : (nbr G A b).card <;> decide
  have := s.tot F A A
  have := Aggregate G A F
  omega
end Mixed
end

-- OrbitG
noncomputable section
namespace Mixed
open Finset SimpleGraph Classical Grove Alpine Canopy Ten
variable {n k : ℕ} {G : SimpleGraph (Fin n)} {D X W S : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i : Fin 2}
variable {x y u v z w a b : Fin n} {F A P : Finset (Fin n)}
variable {R : Finset (Fin n)} {j : Fin 2}
set_option maxHeartbeats 1300000 in
lemma monotoneReach (sub : F ⊆ W) : reach G P F x ≤ reach G P W x := by
  rw [reach_sum,reach_sum];exact sum_le_sum_of_subset sub
set_option maxHeartbeats 1300000 in
lemma rootOrbit (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (col : G.Coloring (Fin 2)) (anc : Anchored G S k) (eq : R = roots G col i S)
    (sub : S ⊆ W) :
    (∑ x ∈ S, reach G R W x) + 2*k ≤ ∑ x ∈ S, reach G R W x * reach G R W x := by
  let I := S.filter fun x => col x = i
  have small : I.card = k := by
    have a := (Direct20.Force.exterior_count col i reg anc.out anc.indep).1
    have b := (Direct20.Force.exterior_count (S:=∅) col i reg (by simp) (by simp)).1
    simp only [compl_empty,card_empty,add_zero] at b
    have eq : I.card + (Sᶜ.filter fun z => col z = i).card =
        (univ.filter fun z => col z = i).card := by
      have := card_filter_add_card_filter_not (s:=univ.filter fun z => col z = i) (fun z => z ∈ S)
      have j (A : Finset (Fin n)) : ((univ.filter fun z => col z = i).filter (fun z => z ∈ A)) = A.filter (fun z => col z = i) := by ext;simp [and_comm]
      rw [j,show ((univ.filter fun z => col z = i).filter (fun z => z ∉ S)) = Sᶜ.filter (fun z => col z = i) by ext; simp [and_comm]] at this
      exact this
    have := anc.size
    omega
  have two (x) (m : x ∈ S) : (nbr G S x).card = 2 := by
    have e : (nbr G Sᶜ x).card = 1 := by
      rw [← Set.ncard_coe_finset,show (↑(nbr G Sᶜ x) : Set (Fin n)) =
        G.neighborSet x \ (S : Set (Fin n)) by ext;simp [nbr,and_comm],anc.out _ m]
    have := degreeSplit reg S x;omega
  have high (x) (m : x ∈ S) (c : col x = i) : 2 ≤ reach G R W x := by
    refine le_trans ?_ (monotoneReach sub)
    rw [reach_sum,← two x m,nbr,card_filter]
    refine sum_le_sum ?_
    intro z t
    split
    next edge =>
      have one : (nbr G Sᶜ z).Nonempty :=
        card_pos.mp (by have := two z t;have := degreeSplit reg S z;omega)
      obtain ⟨y,h⟩ := one
      obtain ⟨ys,e⟩ := mem_filter.mp h
      have ny := mem_compl.mp ys
      have xy : y ≠ x := fun a => ny (a.symm ▸ m)
      have yr : y ∈ R := by
        rw [eq]
        have := col.valid edge
        have := col.valid e
        exact mem_filter.mpr ⟨ys,by omega,fun u => mem_compl.mp (u z e.symm) t⟩
      rw [fan_eq,if_pos edge]
      exact card_pos.mpr ⟨y,mem_erase.mpr ⟨xy,mem_filter.mpr ⟨yr,e⟩⟩⟩
    exact Nat.zero_le _
  rw [← small]
  unfold I
  rw [card_filter,mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro x m
  split
  next v => have := high x m v;nlinarith
  simp;exact Nat.le_mul_self _
set_option maxHeartbeats 1300000 in
lemma Safe.dual (s : Safe G) (h : ShoreParts G col i j S R A F k) :
    4*(∑ x ∈ A, reach G R F x) + 3*k + (∑ x ∈ A, slack (reach G R F x)) ≤ k*k+6*A.card := by
  let W := F ∪ S
  have cap := s.tot W R (A ∪ S)
  have size : R.card = k := by rw [h.eq];exact Direct20.rootCount col i s.reg h.cycle
  have few (b) (l : b ∈ W) : (nbr G R b).card ≤ 1 := by
    rcases mem_union.mp l with a|m
    · exact h.few b a
    apply card_le_one.mpr
    intro x u y v
    rw [h.eq] at u v
    exact h.cycle.indep (mem_filter.mp u).2 (mem_filter.mp v).2
      (fun p => (root_mem (mem_filter.mp u).1).1 (p.mp m))
      (fun p => (root_mem (mem_filter.mp v).1).1 (p.mp m))
  have red (z : Fin n) : (∑ b ∈ W, fan G R z b * fan G R z b) = reach G R W z := by
    rw [reach_sum]
    apply sum_congr rfl
    intro b l
    have le : fan G R z b ≤ 1 := by
      rw [fan_eq];split
      · exact (card_le_card (erase_subset _ _)).trans (few b l)
      decide
    interval_cases eq : fan G R z b <;> decide
  have off : Disjoint A S := h.off.symm.mono_left (subset_union_right.trans subset_union_left)
  rw [size,sum_union off,sum_union off] at cap
  simp_rw [red] at cap
  have sm := rootOrbit s.reg col h.cycle h.eq (show S ⊆ W from subset_union_right)
  have lower : (∑ x ∈ A, reach G R W x) + 4*(∑ x ∈ A, reach G R F x) +
      (∑ x ∈ A, slack (reach G R F x)) ≤
      (∑ x ∈ A, reach G R W x * reach G R W x) + 6*A.card := by
    rw [mul_sum,←sum_add_distrib,←sum_add_distrib,show 6*A.card = ∑ _x ∈ A, (6:ℕ) by simp [mul_comm],
      ←sum_add_distrib]
    apply sum_le_sum
    intro x _
    have a : reach G R F x ≤ reach G R W x := monotoneReach subset_union_left
    have := slack_id (reach G R F x)
    rcases a.eq_or_lt with e|e
    · rw [←e];omega
    nlinarith
  omega
end Mixed
end

-- TurnsG
noncomputable section
namespace Mixed
open Finset SimpleGraph Classical Grove Alpine Canopy Ten
variable {n k : ℕ} {G : SimpleGraph (Fin n)} {D X W S : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i : Fin 2}
variable {x y u v z w a b : Fin n} {F A P : Finset (Fin n)}
variable {R : Finset (Fin n)} {j : Fin 2}
set_option maxHeartbeats 1300000 in
lemma ShoreParts.degree (s : ShoreParts G col i j S R A F k)
    (reg : ∀ x, (G.neighborSet x).ncard = 3) (b : Fin n) :
    (nbr G A b).card + (nbr G R b).card ≤ 3 := by
  rw [← nb_union G b s.adj.symm]
  exact (card_le_card (filter_subset_filter _ (subset_univ _))).trans_eq (Grove.degree reg _)
set_option maxHeartbeats 1300000 in
lemma ShoreParts.asRoot (s : ShoreParts G col i j S R A F k) (h : x ∈ A) :
    fan G R x b = if G.Adj b x then (nbr G R b).card else 0 := by
  rw [fan_eq,adj_comm,erase_eq_of_notMem]
  exact fun l => disjoint_left.mp s.adj (mem_filter.mp l).1 h
set_option maxHeartbeats 1300000 in
lemma asLeft (h : x ∈ A) :
    fan G A x b = if G.Adj b x then (nbr G A b).card-1 else 0 := by
  rw [fan_eq,adj_comm];split
  next t => exact card_erase_of_mem (mem_filter.mpr ⟨h,t⟩)
  rfl
set_option maxHeartbeats 1300000 in
lemma ShoreParts.rootLow (s : ShoreParts G col i j S R A F k)
    (reg : ∀ x, (G.neighborSet x).ncard = 3) :
    cross G F A + 2*cross G F R ≤
      (∑ x ∈ A, reach G R F x) + 2*F.card + Pairs G A F 3 := by
  simp_rw [reach_sum (G:=G) (F:=F) (P:=R)]
  rw [sum_comm (s:=A) (t:=F),Pairs,card_filter,cross,cross,mul_sum,←sum_add_distrib,
    show 2*F.card = ∑ _x ∈ F, (2:ℕ) by simp [mul_comm],←sum_add_distrib,←sum_add_distrib]
  apply sum_le_sum
  intro b m
  rw [sum_congr rfl (fun x h => s.asRoot (b:=b) h),←sum_filter,sum_const,smul_eq_mul]
  have low := s.few b m
  have high := s.degree reg b
  have upper : (nbr G A b).card ≤ 3 := by omega
  unfold nbr at *
  interval_cases eq : (A.filter (G.Adj b)).card <;> split_ifs <;> omega
def arm (G : SimpleGraph (Fin n)) (A F : Finset (Fin n)) (x : Fin n) (i : ℕ) :=
  ∑ b ∈ F, if (nbr G A b).card = i ∧ G.Adj b x then 1 else 0
set_option maxHeartbeats 1300000 in
lemma arm_sum (G : SimpleGraph (Fin n)) (A F : Finset (Fin n)) (i : ℕ) :
    ∑ x ∈ A, arm G A F x i = i*Pairs G A F i := by
  rw [Pairs,card_filter,mul_sum]
  unfold arm
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  by_cases m : (nbr G A b).card = i
  · simp only [m,true_and,↓reduceIte,mul_one]
    rw [←card_filter];exact m
  simp [m]
set_option maxHeartbeats 1300000 in
lemma singles (G : SimpleGraph (Fin n)) (A F : Finset (Fin n)) :
    Pairs G A F 1 + Pairs G A F 2 + Pairs G A F 3 ≤ F.card := by
  rw [Pairs,Pairs,Pairs,card_filter,card_filter,card_filter,←sum_add_distrib,←sum_add_distrib,
    show F.card = ∑ _x ∈ F, (1:ℕ) by simp]
  apply sum_le_sum
  intro b _
  split_ifs <;> omega
set_option maxHeartbeats 1300000 in
lemma ShoreParts.arms (s : ShoreParts G col i j S R A F k)
    (reg : ∀ x, (G.neighborSet x).ncard = 3) (h : x ∈ A) :
    reach G A F x = arm G A F x 2 + 2*arm G A F x 3 ∧
    reach G R F x ≤ arm G A F x 1 + arm G A F x 2 := by
  constructor
  · rw [reach_sum,arm,arm,mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro b _
    rw [asLeft h]
    have := s.degree reg b
    split_ifs <;> grind
  · rw [reach_sum,arm,arm,←sum_add_distrib]
    apply sum_le_sum
    intro b m
    rw [s.asRoot h]
    have := s.degree reg b
    have := s.few _ m
    split_ifs
    all_goals first | omega | skip
    all_goals
      have e : G.Adj b x := by assumption
      have : 0 < (nbr G A b).card := card_pos.mpr ⟨x,mem_filter.mpr ⟨h,e⟩⟩
      grind
end Mixed
end

-- RejectG
noncomputable section
namespace Mixed
open Finset SimpleGraph Classical Grove Alpine Canopy Ten
variable {n k : ℕ} {G : SimpleGraph (Fin n)} {D X W S : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i : Fin 2}
variable {x y u v z w a b : Fin n} {F A P : Finset (Fin n)}
variable {R : Finset (Fin n)} {j : Fin 2}
set_option maxHeartbeats 1300000 in
lemma slack_low {n : ℕ} (h : slack n = 0) : 2 ≤ n := by
  by_contra! p
  interval_cases n <;> simp [slack] at h
set_option maxHeartbeats 1300000 in
lemma Safe.localRow (s : Safe G) (h : ShoreParts G col i j S R A F k)
    (m : x ∈ A) (low : ∀ z ∈ A, 2 ≤ reach G R F z) :
    reach G R F x + 2*reach G A F x ≤ k + arm G A F x 2 := by
  have t := s.row x F R A
  have num : R.card = k := by rw [h.eq];exact Direct20.rootCount col i s.reg h.cycle
  rw [num] at t
  have l : 2 * reach G A F x ≤ ∑ z ∈ A, count2 G F x z * reach G R F z := by
    rw [reach,mul_sum]
    apply sum_le_sum
    intro z m
    rw [count_sym,mul_comm]
    exact Nat.mul_le_mul_left _ (low _ m)
  have w : (∑ z ∈ A, ∑ b ∈ F, hop G x z b * fan G R z b) ≤ arm G A F x 2 := by
    rw [sum_comm]
    apply sum_le_sum
    intro b bm
    have d := h.degree s.reg b
    have e := h.few b bm
    have t : ∑ z ∈ A, hop G x z b * fan G R z b ≤ fan G A x b * (nbr G R b).card := by
      rw [fan,sum_mul]
      apply sum_le_sum
      intro z m
      rw [hop_sym,h.asRoot m]
      exact Nat.mul_le_mul_left _ (by split <;> omega)
    apply t.trans
    rw [asLeft m]
    have up : (nbr G A b).card ≤ 3 := by omega
    interval_cases eq : (nbr G A b).card <;> split_ifs <;> grind
  omega
set_option maxHeartbeats 1300000 in
lemma sumzero {f : Fin n → ℕ} (e : ∑ y ∈ A, f y = 0) (m : x ∈ A) : f x = 0 := by
  have := single_le_sum (f:=f) (fun _ _ => Nat.zero_le _) m
  omega
set_option maxHeartbeats 1300000 in
lemma Safe.reject (s : Safe G) (h : ShoreParts G col i j S R A F k)
    (small : 3*k+A.card+F.card ≤ 36) (cheap : 3*k+3*(A.card+F.card) ≤
      15+2*(cross G F R+cross G F A)) (lo : 6 ≤ k) (hi : k ≤ 7) : False := by
  obtain ⟨p1,p2,p3,p4⟩ := h.units s.reg
  have axis := s.axis A F
  have dual := s.dual h
  have low := h.rootLow s.reg
  have err := casesG lo hi small cheap p1 p2 p3 p4 (by omega) (by omega)
  obtain ⟨rfl,t,row⟩ := err
  have high (x) (m : x ∈ A) : reach G A F x ≤ 3 := by
    have u : (∑ z ∈ A, slack (reach G A F z)) = 0 := by
      rcases row with ⟨a,_,_,_,q⟩|⟨a,_,_,_,q⟩ <;> rw [a] at axis <;> omega
    exact slack_top (sumzero u m)
  have cs := singles G A F
  have ts := arm_sum G A F 3
  have os := arm_sum G A F 1
  rcases row with ⟨a,b,l,m,q⟩|⟨a,b,l,m,q⟩
  · have full : ∑ x ∈ A, slack (reach G R F x) = 0 := by omega
    have lower (x) (v : x ∈ A) : 2 ≤ reach G R F x := slack_low (sumzero full v)
    have bound (x) (v : x ∈ A) : 2*arm G A F x 3 ≤ arm G A F x 1 := by
      have := h.arms s.reg v
      have := high x v
      have := lower x v
      have := s.localRow h v lower
      omega
    have e := sum_le_sum (s:=A) bound
    rw [←mul_sum] at e
    omega
  · have empty : ∑ x ∈ A, arm G A F x 1 = 0 := by omega
    have bound (x) (v : x ∈ A) : 2*arm G A F x 3 ≤ slack (reach G R F x) := by
      have := h.arms s.reg v
      have := high x v
      have e : arm G A F x 1 = 0 := sumzero empty v
      by_cases sm : reach G R F x ≤ 1
      · interval_cases u : reach G R F x <;> simp [slack] <;> omega
      omega
    have e := sum_le_sum (s:=A) bound
    rw [←mul_sum] at e
    omega
end Mixed
end

-- GeometryG
noncomputable section
namespace Mixed
open Finset SimpleGraph Classical Grove Alpine Canopy Ten
variable {n k : ℕ} {G : SimpleGraph (Fin n)} {D X W S : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i : Fin 2}
variable {x y u v z w a b : Fin n} {F A P : Finset (Fin n)}
variable {B : Finset (Fin n)} {j : Fin 2}
set_option maxHeartbeats 1300000 in
theorem fromSpread (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (no : long G 4) (lo : 6 ≤ k) (hi : k ≤ 7)
    (anc : Anchored G S k) (ne : i ≠ j) (sb : S ⊆ B)
    (rb : roots G col i S ⊆ B) (off : Disjoint B (roots G col j S))
    (spread : ∀ x ∈ B, x ∉ S → (nbr G (roots G col i S) x).card ≤ 1) :
    (boundary G B ≤ 15 → 37 ≤ B.card) ∧ (B.card ≤ 20 → 18 ≤ boundary G B) := by
  obtain ⟨R,A,F,h,size,cut⟩ := partitionG reg anc ne sb rb off spread
  have safe : Safe G := ⟨reg,forest_of_no_ring col (no univ)⟩
  constructor
  · intro price
    by_contra! less
    exact safe.reject h (by omega) (by omega) lo hi
  · intro small
    have := h.tiny lo (by omega)
    omega
set_option maxHeartbeats 1300000 in
theorem geometry (col : G.Coloring (Fin 2)) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (no : long G 4) (bad : ¬ SplitFactor G) : Geometry G col := by
  intro D X r _ k lo hi S anc sx i j ne B bd sb rb off
  apply fromSpread reg no lo hi anc ne sb rb off
  exact fun x h out => separate reg no r.pick.q.1
    (fun _ xw wd sz cost => r.swell reg no bad xw wd sz cost) hi anc sx (bd h) out
end Mixed
end

-- Clear17
noncomputable section
namespace Tier
open Finset SimpleGraph Classical Grove Alpine Canopy Ten Direct20
variable {n p : ℕ} {G : SimpleGraph (Fin n)} {D X Y : Finset (Fin n)} {col : G.Coloring (Fin 2)}
def Early (p m : ℕ) := (p = 16 ∧ m ≤ 178) ∨ (p = 17 ∧ m ≤ 159)
structure Pick (G : SimpleGraph (Fin n)) (col : G.Coloring (Fin 2)) (D X : Finset (Fin n)) (p : ℕ)
    : Prop extends Start G col D p where
  q : Q G D p X
  short : Early p X.card ∨ (p = 18 ∧ Low G D 17 (X.card+90))
  dark : Swell G col D X
set_option maxHeartbeats 1500000 in
lemma Pick.sides (r : Pick G col D X p) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (no : long G 4) {k d : ℕ} {S T U : Finset (Fin n)} (lo : 6 ≤ k) (hi : k ≤ 7)
    (anc : Anchored G S k) (sx : S ⊆ Grove.inner G X)
    (pair : Pair G col S T U k d) (good : boundary G D ≤ boundary G (D ∪ T)) : 6 ≤ d := by
  by_contra! less
  obtain ⟨i,j,ne,a,b⟩ := pair.shores
  have x := r.q
  have sub := sx.trans (filter_subset _ _)
  have sd := sub.trans x.1
  have u := cutSubmod reg D T
  have v := a.edge
  have cy : boundary G (D ∩ T) ≤ 15 := by omega
  have off : Disjoint (D ∩ T) S := a.off.mono_left inter_subset_right
  have left : roots G col i S ⊆ D ∩ T := subset_inter ((roots_in reg sx).trans x.1) a.contains
  have right : roots G col j S ⊆ X \ (D ∩ T) := fun _ h => mem_sdiff.mpr
    ⟨roots_in reg sx h,fun m => disjoint_left.mp pair.dis (mem_inter.mp m).2 (b.contains h)⟩
  have aug : boundary G ((D ∩ T) ∪ S) ≤ 15 := by
    have := anchorCut16 anc
    have := joinCut16 reg off
    have := a.number
    have := (rootCut16 (col:=col) (i:=i) (S:=S) (G:=G) Subset.rfl).trans (crossSub G left Subset.rfl)
    omega
  have g : ∀ (i j : Fin 2), i ≠ j → ∀ B, B ⊆ D → S ⊆ B →
      roots G col i S ⊆ B → Disjoint B (roots G col j S) →
      (boundary G B ≤ 15 → 37 ≤ B.card) ∧ (B.card ≤ 20 → 18 ≤ boundary G B) := by
    intro i j ne B bd sb rb ds
    apply Mixed.fromSpread reg no lo hi anc ne sb rb ds
    exact fun w h e => Mixed.separate reg no x.1 r.dark hi anc sx (bd h) e
  have g₁ := g i j ne _ (union_subset inter_subset_left sd) subset_union_right
    (left.trans subset_union_left) (disjoint_left.mpr fun _ h m =>
      (mem_union.mp h).elim (fun l => (mem_sdiff.mp (right m)).2 l) (root_mem m).1)
  have wide := g₁.1 aug
  have q : Mixed.Q G D 15 ((D ∩ T) ∪ S) := ⟨union_subset inter_subset_left sd,aug,
    (Mixed.bigFloor aug).trans wide⟩
  have size := r.base _ q
  rw [card_union_of_disjoint off,anc.size] at size
  have y : Mixed.Q G D 15 (D ∩ T) := ⟨inter_subset_left,cy,(Mixed.bigFloor cy).trans (by omega)⟩
  have s : S ⊆ X \ (D ∩ T) := fun _ m => mem_sdiff.mpr ⟨sub m,disjoint_left.mp off.symm m⟩
  have g₂ := g j i ne.symm _ (sdiff_subset.trans x.1) s right
    (disjoint_left.mpr fun _ h m => (mem_sdiff.mp h).2 (left m))
  have cost : 16 ≤ boundary G (X \ (D ∩ T)) := by
    by_contra! e
    have l : boundary G (X \ (D ∩ T)) ≤ 15 := by omega
    have lev := r.lo
    have z : Mixed.Q G D 15 (X \ (D ∩ T)) :=
      ⟨sdiff_subset.trans x.1,l,(Mixed.bigFloor l).trans (g₂.1 l)⟩
    exact r.touch reg no (X:=X \ (D ∩ T)) ⟨z.1,by omega,(up z le_rfl).2.2⟩
      ⟨y.1,by omega,(up y le_rfl).2.2⟩ (disjoint_left.mpr fun _ m => (mem_sdiff.mp m).2)
  have pos := Fourteen.posi reg X (D ∩ T)
  have c := x.2.1
  have step := r.short
  unfold Early at step
  obtain ⟨_,m,l,l2⟩ := r.small reg no x (Y:=(D ∩ T) \ X) (by omega)
    (sdiff_subset.trans y.1) (disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2)
  have e := card_sdiff_add_card_inter X (D ∩ T)
  have f := card_sdiff_add_card_inter (D ∩ T) X
  rw [inter_comm X (D ∩ T)] at e
  have := r.base _ y
  have tiny := g₂.2
  have tc : 18 ≤ (X \ (D ∩ T)).card := by
    have dis : Disjoint S (roots G col j S) := disjoint_left.mpr fun _ m h => (root_mem h).1 m
    have z := card_le_card (union_subset s right)
    rw [card_union_of_disjoint dis,anc.size,b.number] at z
    omega
  rcases step with a | ⟨z,t⟩
  · omega
  have := t _ (show Q G D 17 (D ∩ T) from ⟨y.1,by omega,(up y le_rfl).2.2⟩)
  omega
set_option maxHeartbeats 1500000 in
lemma Pick.clear {col : G.Coloring (Fin 2)} (r : Pick G col D X p)
    (reg : ∀ x, (G.neighborSet x).ncard = 3) (no : long G 4)
    (bad : ¬ SplitFactor G) : Mixed.Clear G X := by
  apply Mixed.clearOf col reg no bad (r.dark X Subset.rfl r.q.1 (by omega) le_rfl)
  intro k d S T U lo hi anc ss pair
  obtain ⟨_,_,w,g⟩ := Mixed.orient r.top.linked r.q.1 ss pair
  exact r.sides reg no lo hi anc ss w g
end Tier
end

-- Limits17
noncomputable section
namespace Tier
open Finset SimpleGraph Classical Grove Alpine Canopy
variable {n p : ℕ} {G : SimpleGraph (Fin n)} {D X Y : Finset (Fin n)} {col : G.Coloring (Fin 2)}
set_option maxHeartbeats 1500000 in
lemma impossible (r : Pick G col D X p) (short : Early p X.card) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (no : long G 4) (bad : ¬ SplitFactor G) : False := by
  have clear := r.clear reg no bad
  have cap := r.q.2.1
  have size := r.q.2.2
  have cost : boundary G X = p := by
    by_contra ne
    have := r.prev X ⟨r.q.1,by omega,size⟩
    have b := r.base
    rcases short with ⟨e,u⟩|⟨e,u⟩
    · have := b X (down (show Q G D 15 X from ⟨r.q.1,by omega,size⟩))
      omega
    omega
  unfold fits at size
  rw [cost] at size
  rcases short with ⟨e,u⟩|⟨e,u⟩
  · subst e
    have sm : 56 ≤ X.card := size
    have lo : 74 ≤ X.card := by
      by_contra! h
      have deg : ∀ v ∈ X, 2 ≤ (nbr G X v).card := by
        intro v m
        by_contra! l
        have q := singleton_subset_iff.mpr m
        have z := splitCut reg q
        have y : boundary G {v} = 3 := by
          have u := boundary_eq reg {v}
          have empty : nbr G {v} v = ∅ := by ext w; simp [nbr]; rintro rfl; simp
          simpa [darts,empty] using u
        have edge : cross G {v} (X \ {v}) ≤ (nbr G X v).card := by
          simp only [cross,sum_singleton]
          exact card_le_card (filter_subset_filter _ sdiff_subset)
        have cheap : boundary G (X \ {v}) ≤ 15 := by omega
        have w := card_sdiff_add_card_eq_card q
        rw [card_singleton] at w
        have := r.base _ ⟨sdiff_subset.trans r.q.1,cheap,(Mixed.bigFloor cheap).trans (by omega)⟩
        omega
      have h := (Mixed.paths_valid col reg no X deg).2
        (r.dark X Subset.rfl r.q.1 (by omega) le_rfl)
      have check : ∀ v : Fin 74, 56 ≤ v.val → 5*v.val*v.val + 1026*16 < 630*v.val := by decide +kernel
      have z := check ⟨X.card,by omega⟩ sm
      simp only at z
      omega
    have test : checkRange 74 178 1 6 16 :=
      checkedRange16 (seq:=[61,66,74,85,101,119,134,145,153,158,162,164,171,194])
        (by decide) (by decide +kernel)
    obtain ⟨i,b,t⟩ := interval col reg test lo u cap
    exact clear i b t
  · subst e
    have sm : 91 ≤ X.card := size
    have test : checkRange 91 159 1 6 17 :=
      checkedRange16 (seq:=[79,85,94,106,118,128,135,140,143,147,164])
        (by decide) (by decide +kernel)
    obtain ⟨i,b,t⟩ := interval col reg test sm u cap
    exact clear i b t
set_option maxHeartbeats 1500000 in
theorem limits (col : G.Coloring (Fin 2)) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (no : long G 4) (bad : ¬ SplitFactor G) (top : Mixed.Top G D 18) :
    Low G D 16 180 ∧ Low G D 17 161 ∧ Start G col D 18 := by
  obtain ⟨a,b⟩ := bases col reg no bad top (Mixed.geometry col reg no bad)
  have f (p) (r : Start G col D p) (X) (x : Q G D p X) (s : Early p X.card) : False :=
    impossible ⟨r,x,.inl s,r.swell reg no bad x (.inl s)⟩ s reg no bad
  have t : Start G col D 16 :=
    ⟨top,a,b,fun X x => (by decide : 161 ≤ 193).trans (a _ (down x)),by decide,by decide⟩
  have m : Low G D 16 180 := by
    intro X x
    have c := x.2.1
    have y : 178 < X.card := lt_of_not_ge (fun z => f _ t X x (.inl ⟨rfl,z⟩))
    by_cases h : boundary G X ≤ 15
    · have := a _ (down (show Q G D 15 X from ⟨x.1,h,x.2.2⟩))
      omega
    have := Fourteen.parity reg X
    omega
  have u : Start G col D 17 :=
    ⟨top,a,b,fun X x => (by decide : 161 ≤ 180).trans (m _ x),by decide,by decide⟩
  have k : Low G D 17 161 := by
    intro X x
    have c := x.2.1
    have y : 159 < X.card := lt_of_not_ge (fun z => f _ u X x (.inr ⟨rfl,z⟩))
    by_cases h : boundary G X ≤ 16
    · have := m _ ⟨x.1,h,x.2.2⟩
      omega
    have := Fourteen.parity reg X
    omega
  exact ⟨m,k,top,a,b,k,by decide,by decide⟩
end Tier
end

-- FansG
noncomputable section
namespace Mixed
open Finset SimpleGraph Classical Grove Alpine Canopy Ten
variable {n k : ℕ} {G : SimpleGraph (Fin n)} {D X W S : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i : Fin 2}
variable {x y u v z w a b : Fin n} {F A P : Finset (Fin n)}
variable {R : Finset (Fin n)} {j : Fin 2}
set_option maxHeartbeats 1300000 in
lemma fiveFree (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (no : long G 4) (dark : ¬ Light G col X)
    (sx : S ⊆ Grove.inner G X)
    (center : x ∈ Grove.inner G X) (yx : y ∈ X) (zx : z ∈ X)
    (ux : u ∈ X) (vx : v ∈ X)
    (cy : col y = i) (cz : col z = i) (cu : col u ≠ i) (cv : col v ≠ i) :
    ∀ m ≤ 10, ¬ ringIn G (insert x (insert y (insert z (insert u (insert v S))))) m := by
  intro m le ring
  obtain ⟨h,hh⟩ := evenRing col ring
  have min : 8 < m := lt_of_not_ge (fun e => no _ _ e ring)
  rw [show m = 2*5 by omega] at ring
  obtain ⟨C,c,d⟩ := anchor reg (by omega) ring
    (fun t w => by by_contra! p;exact no _ _ (by omega : t ≤ 2*4) w)
  have cw : C ⊆ X := c.trans (insert_subset (mem_filter.mp center).1
    (insert_subset yx (insert_subset zx (insert_subset ux
    (insert_subset vx (sx.trans (filter_subset _ _)))))))
  refine dark ⟨C,d,cw,fewmissing reg col d cw ?_⟩
  intro j
  let J := C.filter fun t => t ∈ exits G X ∧ col t ≠ j
  have cover (t) (ht : t ∈ J) : (t=y ∨ t=z ∨ t=u ∨ t=v) ∧ col t ≠ j := by
    obtain ⟨ct,e,neq⟩ := mem_filter.mp ht
    refine ⟨?_,neq⟩
    have low := degreeOut reg e
    have out (m : t ∈ Grove.inner G X) : False := by have := (mem_filter.mp m).2;omega
    have bb := c ct
    simp only [mem_insert] at bb
    rcases bb with h|h|h|h|h|h
    · subst t;exact (out center).elim
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
    exact (out (sx h)).elim
  change J.card ≤ 2
  by_cases jj : j = i
  · have l : J ⊆ {u,v} := by
      intro t ht
      simp only [mem_insert,mem_singleton]
      rcases cover _ ht with ⟨h|h|h,f⟩
      · subst t;omega
      · subst t;omega
      exact h
    exact (card_le_card l).trans card_le_two
  · have l : J ⊆ {y,z} := by
      intro t ht
      simp only [mem_insert,mem_singleton]
      rcases cover _ ht with ⟨h|h|h|h,f⟩
      · exact .inl h
      · exact .inr h
      · subst t;omega
      · subst t;omega
    exact (card_le_card l).trans card_le_two
set_option maxHeartbeats 1300000 in
lemma threeGap {r s t : Fin 14} (p : 6 ≤ (s-r).val) (q : 6 ≤ (t-r).val)
    (h : 6 ≤ (t-s).val) (p' : 6 ≤ (r-s).val) (q' : 6 ≤ (r-t).val)
    (h' : 6 ≤ (s-t).val) : False := by
  have order (a b : Fin 14) (v : 6 ≤ (b-a).val) : a ≤ b → a.val+6 ≤ b.val := by
    intro l;rw [Fin.sub_val_of_le l] at v;omega
  have := order r s p
  have := order r t q
  have := order s t h
  have := order s r p'
  have := order t r q'
  have := order t s h'
  have gap (a b : Fin 14) (v : 6 ≤ (b-a).val) (w : 6 ≤ (a-b).val) :
      a.val ≤ b.val+8 := by
    by_cases eq : a = b
    · subst b;omega
    have := Grove.gaps a b eq
    by_cases c : b ≤ a
    · rw [Fin.sub_val_of_le c] at *
      omega
    omega
  have := gap r s p p'
  have := gap r t q q'
  have := gap s t h h'
  have := gap s r p' p
  have := gap t r q' q
  have := gap t s h' h
  omega
end Mixed
end

-- SpreadG
noncomputable section
namespace Mixed
open Finset SimpleGraph Classical Grove Alpine Canopy Ten
variable {n k : ℕ} {G : SimpleGraph (Fin n)} {D X W S : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i : Fin 2}
variable {x y u v z w a b : Fin n} {F A P : Finset (Fin n)}
variable {R : Finset (Fin n)} {j : Fin 2}
set_option maxHeartbeats 1300000 in
lemma ShoreParts.twoMarks (s : ShoreParts G col i j S R A F 7)
    (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (no : long G 4) (dark : ¬ Light G col X)
    (sx : S ⊆ Grove.inner G X)
    (ax : A ⊆ X) (fx : F ⊆ X)
    (xa : x ∈ A) : reach G R F x ≤ 2 := by
  by_contra! h
  have safe : Safe G := ⟨reg,forest_of_no_ring col (no univ)⟩
  have high : reach G R F x ≤ (nbr G X x).card := by
    refine le_trans ?_ (card_le_card (filter_subset_filter _ fx))
    rw [reach_sum, card_filter]
    refine sum_le_sum fun b m => ?_
    have := s.few _ m
    rw [s.asRoot xa,adj_comm]
    split_ifs <;> omega
  have top : (nbr G X x).card ≤ 3 :=
    (card_le_card (filter_subset_filter _ (subset_univ _))).trans_eq (Grove.degree reg _)
  have center : x ∈ Grove.inner G X := mem_filter.mpr ⟨ax xa,by omega⟩
  have outx : x ∉ S := fun u => disjoint_left.mp s.off u
    (mem_union_left _ (mem_union_right _ xa))
  let L := R.filter fun y => 0 < count2 G F y x
  have many : 2 < L.card := by
    apply h.trans_le
    unfold L;rw [reach,card_filter]
    exact sum_le_sum fun y _ => by have := safe.one F y x;split <;> omega
  obtain ⟨nz,f,img,cyc⟩ := s.cycle.ring
  have mem (a) : f a ∈ S := img ▸ mem_image_of_mem f (mem_univ _)
  have out (a) : f a ∉ Sᶜ := fun h => mem_compl.mp h (mem a)
  have root {y} (h : y ∈ L) : y ∈ roots G col i S := s.eq ▸ (mem_filter.mp h).1
  have source (y) (h : y ∈ L) : ∃ a, G.Adj (f a) y := by
    obtain ⟨_,_,u,m,e⟩ := root_mem (root h)
    rw [img] at m
    obtain ⟨a,_,rfl⟩ := mem_image.mp m
    exact ⟨a,e.symm⟩
  choose pos edge using source
  have route {y} (h : y ∈ L) : ∃ b ∈ F,
      [y,b,x] ∈ routes G Sᶜ 2 (f (pos y h)) y := by
    obtain ⟨b,t,l⟩ := cpos.mp (mem_filter.mp h).2
    obtain ⟨p,q,d⟩ := hop_pos.mp l
    have bf : b ∈ Sᶜ := mem_compl.mpr (fun z => disjoint_left.mp s.off z (mem_union_right _ t))
    exact ⟨b,t,prepend p bf (fun e => out _ (e ▸ bf))
      (prepend (j:=0) q.symm (mem_compl.mpr outx) d.symm (mem_singleton_self [x]))⟩
  have gap {y z} (m : y ∈ L) (l : z ∈ L) (ne : y ≠ z) :
      6 ≤ (pos z l - pos y m).val := by
    obtain ⟨u,uf,p⟩ := route m
    obtain ⟨v,vf,q⟩ := route l
    have a := edge y m
    have b := edge z l
    have ey := (root_mem (root m)).1
    have ez := (root_mem (root l)).1
    have diff : pos y m ≠ pos z l := by
      intro e
      rw [←e] at b
      exact ne (s.cycle.indep a b (fun h => ey (h.mp (mem _))) (fun h => ez (h.mp (mem _))))
    have free := fiveFree reg no dark sx center (roots_in reg sx (root m))
      (roots_in reg sx (root l)) (fx uf) (fx vf) (root_mem (root m)).2.1
      (root_mem (root l)).2.1 (by rw [s.right _ uf];exact s.other.symm)
      (by rw [s.right _ vf];exact s.other.symm)
    have lim := arcBound cyc diff out (mem_compl.mpr ey) (mem_compl.mpr ez)
      a b p q rfl (forest_of_no_ring (k:=5) col free)
      (fun r => by simp [mem r]) (by intro w t;simp at t ⊢;tauto)
      (by intro w t;simp at t ⊢;tauto)
    omega
  obtain ⟨r,m,t,l,w,o,p,q,d⟩ := two_lt_card.mp many
  exact threeGap (gap m l p) (gap m o q) (gap l o d)
    (gap l m p.symm) (gap o m q.symm) (gap o l d.symm)
end Mixed
end

-- DeepG
noncomputable section
namespace Mixed
open Finset SimpleGraph Classical Grove Alpine Canopy Ten
variable {n k : ℕ} {G : SimpleGraph (Fin n)} {D X W S : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i : Fin 2}
variable {x y u v z w a b : Fin n} {F A P : Finset (Fin n)}
variable {R : Finset (Fin n)} {j : Fin 2}
variable {B : Finset (Fin n)}
set_option maxHeartbeats 1300000 in
set_option maxHeartbeats 4000000 in
lemma deepCases {a b l m q t : ℕ}
    (small : a+b ≤ 14) (cheap : 21+3*(a+b) ≤ 20+2*(m+l))
    (h : m+t ≤ b) (d : l ≤ 3*a) (r : l ≤ b+q+2*t)
    (cap : q+t ≤ b)
    (proj : 10*q+24*t ≤ a*a+5*a)
    (label : l+2*m ≤ 2*a+2*b+t) : False := by
  have u : a ≤ 7 := by omega
  interval_cases e : a <;> omega
set_option maxHeartbeats 1300000 in
theorem deepSeven (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (no : long G 4) (dark : ¬ Light G col X)
    (anc : Anchored G S 7) (sx : S ⊆ Grove.inner G X)
    (ne : i ≠ j) (sb : S ⊆ B)
    (rb : roots G col i S ⊆ B) (off : Disjoint B (roots G col j S))
    (bx : B ⊆ X) (price : boundary G B ≤ 20) : 36 ≤ B.card := by
  have spread (x) (h : x ∈ B) (out : x ∉ S) : (nbr G (roots G col i S) x).card ≤ 1 :=
    separate reg no (Subset.refl X) (fun W xw wx _ _ => (Subset.antisymm xw wx) ▸ dark)
      (by decide) anc sx (bx h) out
  obtain ⟨R,A,F,h,size,cut,ab,fb⟩ := partitionPlus reg anc ne sb rb off spread
  have safe : Safe G := ⟨reg,forest_of_no_ring col (no univ)⟩
  have proj := safe.axis A F
  have label : (∑ x ∈ A, reach G R F x) ≤ 2*A.card := by
    rw [mul_comm]
    exact sum_le_card_nsmul _ _ _ (fun x xa => h.twoMarks reg no dark sx (ab.trans bx) (fb.trans bx) xa)
  have := h.rootLow reg
  obtain ⟨l,d,r,c⟩ := h.units reg
  by_contra! less
  exact deepCases (by omega) (by omega) l d r c (by omega) (by omega)
end Mixed
end

-- StripExits
noncomputable section
namespace Mixed
open Finset SimpleGraph Classical Grove Alpine
variable {n : ℕ} {G : SimpleGraph (Fin n)} {A X : Finset (Fin n)}
lemma stripExits (reg : ∀ x, (G.neighborSet x).ncard = 3) (sub : A ⊆ X) :
    ∃ B, B ⊆ Grove.inner G X ∧ B.card ≤ A.card ∧ A.card ≤ B.card + cross G A Xᶜ ∧
      boundary G B ≤ boundary G A + cross G A Xᶜ := by
  let M := A \ Grove.inner G X
  have ma : M ⊆ A := sdiff_subset
  have missing (x) (m : x ∈ M) : (nbr G X x).card ≤ 2 ∧ 1 ≤ (nbr G Xᶜ x).card := by
    obtain ⟨a,b⟩ := mem_sdiff.mp m
    have ne : (nbr G X x).card ≠ 3 := fun h => b (mem_filter.mpr ⟨sub a,h⟩)
    have := degreeSplit reg X x
    omega
  have low : M.card ≤ cross G M Xᶜ := by
    simpa [cross] using sum_le_sum (s:=M) (fun x m => (missing x m).2)
  have size := low.trans (crossSub G ma (Subset.refl Xᶜ))
  have hi : cross G M (A \ M) ≤ 2*M.card := by
    have q := crossSub G (Subset.refl M) (show A \ M ⊆ X from sdiff_subset.trans sub)
    apply q.trans
    simpa [cross,mul_comm] using sum_le_sum (s:=M) (fun x m => (missing x m).1)
  have credit : M.card ≤ cross G M Aᶜ :=
    low.trans (crossSub G (Subset.refl M) (compl_subset_compl.mpr sub))
  have ex : boundary G M = cross G M (A \ M) + cross G M Aᶜ := by
    have e : Mᶜ = A \ M ∪ Aᶜ := by ext x; simp; specialize @ma x; tauto
    rw [outsideEdges,e,splitCross G M (disjoint_compl_right.mono_left sdiff_subset)]
  have cut := splitCut reg ma
  have len := card_sdiff_add_card_eq_card ma
  exact ⟨A \ M,by intro v; simp [M],card_le_card sdiff_subset,by omega,by omega⟩
lemma highWithExits (col : G.Coloring (Fin 2)) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (free : Clear G X) (sub : A ⊆ X) (lo : 49 ≤ A.card) (cut : boundary G A ≤ 18)
    (ex : cross G A Xᶜ ≤ 9) : 191 ≤ A.card := by
  obtain ⟨B,inside,sz,l,c⟩ := stripExits reg sub
  by_contra! less
  have test : ∀ t : Fin 191, 40 ≤ t.val → Fourteen.rulesOut 6 t.val 27 := by decide +kernel
  have b : Fourteen.rulesOut 6 B.card 27 := test ⟨B.card,by omega⟩ (by simp;omega)
  have clean : ∀ m ≤ 2*6, ¬ ringIn G B m := fun m h r => free m h (ring_mono inside r)
  apply b.2.not_ge
  apply moore col reg (Nat.zero_lt_of_lt b.1) b.1 _ clean
  rw [mul_comm B.card 27]
  exact Nat.mul_le_mul_right _ (by omega)
end Mixed
end

-- NarrowG
noncomputable section
namespace Mixed
open Finset SimpleGraph Classical Grove Alpine Canopy Ten
variable {n k : ℕ} {G : SimpleGraph (Fin n)} {D X W S : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i : Fin 2}
variable {x y u v z w a b : Fin n} {F A P : Finset (Fin n)}
variable {R : Finset (Fin n)} {j : Fin 2}
variable {B : Finset (Fin n)}
set_option maxHeartbeats 1300000 in
set_option maxHeartbeats 4000000 in
lemma narrowCases {a b l m q t : ℕ}
    (small : a+b ≤ 16) (cheap : 21+3*(a+b) ≤ 18+2*(m+l))
    (h : m+t ≤ b) (d : l ≤ 3*a) (r : l ≤ b+q+2*t)
    (cap : q+t ≤ b)
    (proj : 10*q+24*t ≤ a*a+5*a)
    (label : l+2*m ≤ 2*a+2*b+t) : False := by
  have u : a ≤ 7 := by omega
  interval_cases e : a <;> omega
set_option maxHeartbeats 1300000 in
theorem narrowSeven (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (no : long G 4) (dark : ¬ Light G col X)
    (anc : Anchored G S 7) (sx : S ⊆ Grove.inner G X)
    (ne : i ≠ j) (sb : S ⊆ B)
    (rb : roots G col i S ⊆ B) (off : Disjoint B (roots G col j S))
    (bx : B ⊆ X) (price : boundary G B ≤ 18) : 38 ≤ B.card := by
  have spread (x) (h : x ∈ B) (out : x ∉ S) : (nbr G (roots G col i S) x).card ≤ 1 :=
    separate reg no (Subset.refl X) (fun W xw wx _ _ => (Subset.antisymm xw wx) ▸ dark)
      (by decide) anc sx (bx h) out
  obtain ⟨R,A,F,h,size,cut,ab,fb⟩ := partitionPlus reg anc ne sb rb off spread
  have safe : Safe G := ⟨reg,forest_of_no_ring col (no univ)⟩
  have proj := safe.axis A F
  have label : (∑ x ∈ A, reach G R F x) ≤ 2*A.card := by
    rw [mul_comm]
    exact sum_le_card_nsmul _ _ _ (fun x xa => h.twoMarks reg no dark sx (ab.trans bx) (fb.trans bx) xa)
  have := h.rootLow reg
  obtain ⟨l,d,r,c⟩ := h.units reg
  by_contra! less
  exact narrowCases (by omega) (by omega) l d r c (by omega) (by omega)
end Mixed
end

-- TagWords
noncomputable section
namespace Path18
open Finset Path15
def code (j : ℕ) (i : Fin (3^j)) : Fin j → Fin 3 :=
  fun l => ⟨i.val / 3^l.val % 3,by omega⟩
lemma allCodes (j : ℕ) (f : Fin j → Fin 3) : ∃ i, code j i = f := by
  induction j with
  | zero => exact ⟨⟨0,by decide⟩,funext (fun i => Fin.elim0 i)⟩
  | succ j ih =>
    obtain ⟨i,e⟩ := ih (fun l => f l.succ)
    let t : Fin (3^(j+1)) := ⟨3*i.val+(f 0).val,by
      have := i.isLt
      rw [pow_succ];omega⟩
    refine ⟨t,?_⟩
    funext l
    cases l using Fin.cases with
    | zero => apply Fin.ext;simp [code,t]
    | succ l =>
      have h := congrArg Fin.val (congrFun e l)
      apply Fin.ext
      change ((3*i.val+(f 0).val)/3^(l.val+1))%3=_
      rw [pow_succ',←Nat.div_div_eq_div_mul,show (3*i.val+(f 0).val)/3=i.val by omega]
      exact h
def word (k : ℕ) (f : Seq (Fin 3) k) : ℕ :=
  match k with
  | 0 => 3+(f 0).val
  | j+1 => 3*word j (trim f) + (tip f).val
def endsN (w : Seq Bool 5) : Fin 3 :=
  ⟨b01 (w 0)+b01 (tip w),by unfold b01;split_ifs <;> decide⟩
def coreN (w : Seq Bool 5) : Fin 5 :=
  ⟨b01 (w 1)+b01 (w 2)+b01 (w 3)+b01 (w 4),by unfold b01;split_ifs <;> decide⟩
end Path18
end

-- TagRate
noncomputable section
namespace Path18
open Finset Path15
def f (k : ℕ) (u : Seq (Fin 3) k) : ℤ :=
  packed 0x7d55a00127f58200127ff71ffdc7f581ffdc7ff7200127ff71ffdc7ff72008480211ffdc8021200847f581ffdc7ff71ffdc8021200847ff7200848021200127ff71ffdc7ff72008480211ffdc8021200847ff7200848021200847b53200ba8021200ba802e9ffdc8021200848021200ba802ea0084802ea00ba7f581ffdc7ff71ffdc8021200847ff72008480211ffdc8021200848021200ba802ea0084802ea00ba7ff720084802120084802ea00ba8021200ba80235f5bc801e20078801e1ffd07ff4200787ff41ffd0801e1ffd07ff41ffd0801fa007e7ff42007e801fa00787ff41ffd07ff42007e801f9ffd0801fa007e801e1ffd07ff41ffd0801fa007e7ff42007e801f9ffd0801fa007e801f9fc76802ea007e802ea00ba7ff42007e801fa007e802ea00ba801fa00ba802ea00787ff41ffd07ff42007e801f9ffd0801fa007e7ff42007e801fa007e802ea00ba801fa00ba802e9ffd0801fa007e801fa00ba802ea007e802ea00877ceca0078801e200787ff41ffd0801e1ffd07ff4200787ff41ffd07ff42007e801f9ffd0801fa007e801e1ffd07ff41ffd0801fa007e7ff42007e801fa00787ff41ffd07ff42007e801f9ffd0801fa007e7ff42007e801fa007e802ea00ba801fa00ba802e9ffd0801fa007e801fa00ba802ea007e802ea00ba801e1ffd07ff41ffd0801fa007e7ff42007e801f9ffd0801fa007e801fa00ba802ea007e802ea00ba7ff42007e801fa007e802ea00ba801fa00ba8022800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007d559f4007f581f4007ff71ffdc7f581ffdc7ff71f4007ff71ffdc7ff71f1547f419ffdc7f41a00217f581ffdc7ff71ffdc7f41a00217ff7200218021200787ff41ffd07ff41fdcc801e1ffd0801e2006f7ff41fdcc801e1fdcc7f1da00ba801e200ba802e9ffd0801e2006f801e200ba802ea006f802ea00b47e471ffa07fe81ffa07fb5200fc7fe8200fc803f1ffa07fb5200fc7fb51fd48805d200fc805d201747fe8200fc803f200fc805d20174803f201748045000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007d841f4ba7f869f4ba7cd91fe387f869fe3880259ffdc7fa1a009c7fa19fd30802ea009c802ea016e7fd0202b280aca02b280c0203a280aca03a280b8800000000000000000000000000000000000000007d841f4ba7f869fe867f4c200ba8159207448171000000000000007db29fdea831080000000000000 (word k u)
def lim (a : Fin 3) (c : Fin 5) : ℤ :=
  packed 0x1d5588051201248084202e8807b201147fd62020480ba2023480781ff40807e202e8 (5*a.val+c.val)
def q (a : Fin 3) (c d : Fin 5) : ℤ :=
  packed 0x200008007a163685701fe8c8007a003080101ffca7fd7a16368010200507ff69ff6e85701ffca7ff69ff647fbe1fe8c7fd79ff6e7fbe1fe8c7fe21fff480349ff7c7fc29fff480182013e7ffa1ff768034a013e8087200c67fdc1ff7c7ffa200c67fdc1fefe7fc29ff767fdc1fefe7fa31ff407fb8200307fad9fee67fb81ff887fc61ff887fc4200307fc61ff888036200307fad9ff8880361fe2c7f971fee67fc4200307f971fe8c (25*a.val+5*c.val+d.val)
def extra (w v : Seq Bool 5) : ℤ := q (endsN w) (coreN w) (coreN v)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma start : ∀ i : Fin 3, let w := code 1 i
    value 9414 (-1068) (-4716) (w 0) ≤ credit 0 (f 0) w := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma step1 : ∀ i : Fin 9, let w := code 2 i
  input 0 (f 0) w ≤ 2*(credit 1 (f 1) w + credit 1 (f 1) (rev w)) + 744 :=
  by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma step2 : ∀ i : Fin 27, let w := code 3 i
  input 1 (f 1) w ≤ 2*(credit 2 (f 2) w + credit 2 (f 2) (rev w)) + 0 :=
  by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma step3 : ∀ i : Fin 81, let w := code 4 i
  input 2 (f 2) w ≤ 2*(credit 3 (f 3) w + credit 3 (f 3) (rev w)) + 744 :=
  by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma step4 : ∀ i : Fin 243, let w := code 5 i
  input 3 (f 3) w ≤ 2*(credit 4 (f 4) w + credit 4 (f 4) (rev w)) + 0 :=
  by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma cap : ∀ i : Fin 729, let w := code 6 i
  input 4 (f 4) w ≤ lim (endsN (flag ∘ w)) (coreN (flag ∘ w)) := by
  apply batches (a:=9) (b:=81)
  intro i
  fin_cases i <;> decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma single : ∀ (a : Fin 3) (i : Fin 5), lim a i ≤ 744 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma double : ∀ (a : Fin 3) (i j : Fin 5),
  lim a i + lim a j + q a i j + q a j i ≤ 744 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma triple : ∀ (i j k : Fin 5),
  lim 0 i + lim 0 j + lim 0 k + q 0 i j + q 0 j i + q 0 i k + q 0 k i +
    q 0 j k + q 0 k j ≤ 744 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma cycle : ∀ k : Fin 1024, let z := ofCode 10 k
  heavy z → 0 ≤ ∑ i : Fin 10, extra (forth (rot z i)) (back (rot z i)) := by
  apply batches (a:=8) (b:=128)
  intro i
  fin_cases i <;> decide +kernel
end Path18
end

-- TagApply
noncomputable section
namespace Path18
open Finset Path15
lemma top (w : Seq (Fin 3) 5) :
    input 4 (f 4) w ≤ lim (endsN (flag ∘ w)) (coreN (flag ∘ w)) := by
  obtain ⟨i,rfl⟩ := allCodes 6 w
  exact cap i
lemma equal {w u : Seq (Fin 3) 5} (h : same w u) :
    endsN (flag ∘ w) = endsN (flag ∘ u) := by
  apply Fin.ext
  change b01 (flag (w 0)) + b01 (flag (tip w)) = b01 (flag (u 0)) + b01 (flag (tip u))
  rw [h.1,h.2]
def valid : Rate 9414 (-1068) (-4716) 186 where
  cost := f
  extra := extra
  scale := by decide
  base := by
    intro w
    obtain ⟨i,rfl⟩ := allCodes 1 w
    exact start i
  step := by
    intro t h w
    obtain ⟨i,rfl⟩ := allCodes (t+1+1) w
    have d : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
    rcases d with d|d|d|d <;> subst t
    · exact step1 i
    · exact step2 i
    · exact step3 i
    · exact step4 i
  one := fun w => (top w).trans (single _ _)
  two := by
    intro w u h
    have hw := top w
    have hu := top u
    have b := double (endsN (flag ∘ w)) (coreN (flag ∘ w)) (coreN (flag ∘ u))
    unfold extra
    rw [←equal h] at hu ⊢
    omega
  three := by
    intro w u v h g a b
    have hw := top w
    have hu := top u
    have hv := top v
    have e : endsN (flag ∘ w) = 0 := by
      apply Fin.ext
      change b01 (flag (w 0)) + b01 (flag (tip w)) = 0
      rw [a,b];rfl
    have c := triple (coreN (flag ∘ w)) (coreN (flag ∘ u)) (coreN (flag ∘ v))
    unfold extra
    rw [e] at hw
    rw [←equal h,e] at hu
    rw [←equal g,e] at hv
    rw [←equal h,←equal g,e]
    omega
  rotation := by
    intro z h
    obtain ⟨i,rfl⟩ := all_words 10 z
    exact cycle i h
end Path18
end

-- TagDensity
noncomputable section
namespace Mixed
open Finset SimpleGraph Classical Grove Alpine
variable {n : ℕ} {G : SimpleGraph (Fin n)} {A X : Finset (Fin n)} {col : G.Coloring (Fin 2)}
theorem withExits (reg : ∀ x, (G.neighborSet x).ncard = 3) (no : long G 4)
    (sub : A ⊆ X) (deg : ∀ v ∈ A, 2 ≤ (nbr G A v).card)
    (bad : ¬ Light G col X) :
    3138*A.card ≤ 31*A.card*A.card + 3494*boundary G A + 1216*cross G A Xᶜ := by
  have t := Path18.bound Path18.valid col reg no sub deg bad
  exact_mod_cast (show 3138*(A.card:ℤ) ≤ 31*A.card*(A.card:ℤ) + 3494*boundary G A +
    1216*cross G A Xᶜ by linarith only [t])
lemma shortWithExits (reg : ∀ x, (G.neighborSet x).ncard = 3) (no : long G 4)
    (bad : ¬ Light G col X) (sub : A ⊆ X) (cut : boundary G A ≤ 18)
    (ex : cross G A Xᶜ ≤ 9) (lo : boundary G A + 20 ≤ A.card) :
    49 ≤ A.card := by
  by_contra! less
  obtain ⟨B,m,minimal⟩ := exists_min_image
    (A.powerset.filter fun B => boundary G B + A.card ≤ boundary G A + B.card)
    card ⟨A,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,le_rfl⟩⟩
  obtain ⟨u,h⟩ := mem_filter.mp m
  have ba := mem_powerset.mp u
  have small := card_le_card ba
  have deg : ∀ v ∈ B, 2 ≤ (nbr G B v).card := by
    intro v vm
    by_contra! thin
    have q := singleton_subset_iff.mpr vm
    have g := splitCut reg q
    have y : boundary G {v} = 3 := by
      have u := boundary_eq reg {v}
      have empty : nbr G {v} v = ∅ := by ext w; simp [nbr]; rintro rfl; simp
      simpa [darts,empty] using u
    have edge : cross G {v} (B \ {v}) ≤ (nbr G B v).card := by
      simp only [cross,sum_singleton]
      exact card_le_card (filter_subset_filter _ sdiff_subset)
    have w := card_sdiff_add_card_eq_card q
    rw [card_singleton] at w
    have := minimal (B \ {v}) (mem_filter.mpr
      ⟨mem_powerset.mpr (sdiff_subset.trans ba),by omega⟩)
    omega
  have t := withExits reg no (ba.trans sub) deg bad
  have ee := crossSub G ba (Subset.refl Xᶜ)
  have chk : ∀ t : Fin 49, 20 ≤ t.val → 31*t.val*t.val +
      3494*min 18 (t.val-20) + 1216*9 < 3138*t.val := by decide +kernel
  have f := chk ⟨B.card,by omega⟩ (by simp;omega)
  simp only at f
  omega
end Mixed
end

-- DeepWide
noncomputable section
namespace Mixed
open Finset SimpleGraph Classical Grove
variable {n : ℕ} {G : SimpleGraph (Fin n)} {X S B : Finset (Fin n)} {i j : Fin 2}
theorem deepStrong (col : G.Coloring (Fin 2)) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (no : long G 4) (dark : ¬ Light G col X) (free : Clear G X)
    (anc : Anchored G S 7) (sx : S ⊆ Grove.inner G X)
    (ne : i ≠ j) (sb : S ⊆ B)
    (rb : roots G col i S ⊆ B) (off : Disjoint B (roots G col j S))
    (bx : B ⊆ X) (price : boundary G B ≤ 18) (exit : cross G B Xᶜ ≤ 9) :
    191 ≤ B.card := by
  have t := narrowSeven reg no dark anc sx ne sb rb off bx price
  have l := shortWithExits reg no dark bx price exit (by omega)
  exact highWithExits col reg free bx l price exit
end Mixed
end

-- TopStep
noncomputable section
namespace Descent
open Finset SimpleGraph Classical Grove Alpine Canopy Ten Direct20
variable {n : ℕ} {G : SimpleGraph (Fin n)} {D B Y S T U : Finset (Fin n)}
set_option maxHeartbeats 1500000 in
lemma step (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (top : Mixed.Top G D 18) (b : Mixed.Q G D 18 B) (neq : B ≠ D) :
    ∃ A ⊆ D \ B, boundary G A < boundary G B ∧ boundary G (B ∪ A) < boundary G B ∧
      Mixed.Q G D 18 (B ∪ A) := by
  obtain ⟨A,s,a,g⟩ := top.linked.localize reg b.1 (fun t =>
    neq (eq_of_subset_of_card_le b.1 (top.least B b t)))
  exact ⟨A,s,a,g,union_subset b.1 (s.trans sdiff_subset),g.le.trans b.2.1,
    Mixed.weaken b.2.2 g.le subset_union_left⟩
set_option maxHeartbeats 1500000 in
lemma strict (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (top : Mixed.Top G D 18) (b : Mixed.Q G D 18 B) (neq : B ≠ D) :
    boundary G D < boundary G B := by
  obtain ⟨A,_,_,g,q⟩ := step reg top b neq
  have t := Tier.lowerTop reg top q.2.1 (Z:=B ∪ A) ⟨q.1,le_rfl,q.2.2⟩
  exact t.good.2.1.trans_lt g
set_option maxHeartbeats 1500000 in
lemma beyond (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (top : Mixed.Top G D 18) (b : Mixed.Q G D 18 B) (neq : B ≠ D)
    (near : boundary G B ≤ boundary G D + 1) :
    boundary G (D \ B) < boundary G B := by
  obtain ⟨A,s,a,g,q⟩ := step reg top b neq
  have eq : B ∪ A = D := by
    by_contra ne
    have := strict reg top q ne
    omega
  suffices D \ B = A by rwa [this]
  exact Subset.antisymm (fun v h => (mem_union.mp (eq.symm ▸ (mem_sdiff.mp h).1 :
    v ∈ B ∪ A)).resolve_left (mem_sdiff.mp h).2) s
end Descent
end

-- RateTight
noncomputable section
namespace Path15.RateTight
open Finset
def f := price 0x7d041fa0880001feec8000201687fc49ff768000200007ff4200c08023a00cc8047200a680002000080001ff7280002000080342008480002005a7f94200008045200e08047200a67d041fdd8800020000801a1ffd07fe82011c80001ff988000202c880002000080002014c7d381fbb0800020070800020140817c203687d382000080a0206d07d6c20e70800020000
def q := fee 0x80002198086602198086602184886d7218ee8660219808612217f48660217f4863ba18348660201a08068201a080682006880df2010e7f98201a0801a200148068200148043a00548660201a08068201a080682006880df2010e8068201a0801a200148068200148043a00548660201a08068201a080682006880df2010e8068201a0801a200147f55200148043879608660201a08068201a080682006880df2010e8068201a0801a200148068200148043a0054861220068801a20068801a1ff3080911ffd6801a200687fcc1fedc801a1fedc7ff59ff1c86d72037c80df2037c80df202448156202ea80df2037c8091201f080df201f080ba87960863ba010e8043a010e80439ffd680baa007c8043a010e7ff58796080439ff821e580796086601fe608068201a080682006880df2010e8068201a0801a200148068200148043a00548660201a08068201a080682006880df2010e8068201a0801a20014806820014804387960861220068801a20068801a1ff3080911ffd6801a200687fcc1fedc801a1fedc7ff59ff1c85fd2001480052001480051fedc807c079608005200147fb71fe888005079607fe0879608660201a080681fd5480682006880df2010e8068201a0801a2001480682001480438796085fd2001480052001480051fedc807c1ff828005200147fb70796080051fe881e5807960863ba010e8043a010e80439ffd680ba879608043a010e7ff59ff82804387960801f07960860d2005480150796080151ff1c1e58079608015079607fc7079601e58079601e58079608068201a08068201a08068201e8806fa010e8068201468074200008068200d48000200548068201a08068201a08068201e8806fa010e8068201468074200008068200d48000079608068201a08068201a08068201e8806fa010e8068201468074200008068200d48000200548068201a08068201a08068201e8806f879608068201468074200008068079608000079608068201a08068201a08068201e8806fa010e8068201468074200008068200d4800007960807a201e8807a201e8807a202308081a0156807a2018e808607960807a2011c1e5807960806fa01be806fa01be806fa0206807707960806fa0164807ba001e806f879608007879608043a010e8043879608043a01561e5807960804387960804f879601e58079601e58079608068201a08068201a08068201e8806fa010e8068201468074200008068200d48000200548051a01468051a01468051a018e8059079608051a00ec805d9ffa68051879607fe9879608074201d08074201d0807420218807ba013e807420176800020030807420104800c2008480002000080002000080000796080078796080001ffa6800c1fe608000079607f98079608068201a08068201a08068201e8806f879608068201468074200008068079608000079608035200d480350796080352011c1e58079608035079608041079601e58079601e580796080002000080002000080000796080078796080001ffa6800c1fe608000079607f98079608015079608015079601e58079601e58079608015079608021079601e58079601e58079608068201a08068201a08068201d0806fa0000806820146807a200d48068200008043a00548068201a08068201a08068201d0806fa0000806820146807a200d48068200008043a00548068201a08068201a08068201d0806fa0000806820146807a200d48068200008043879608068201a08068201a08068201d0806fa0000806820146807a079608068200001e58079608068201a08068201a08068201d0806fa0000806820146807a200d48068200008043a00548074201d08074201d0807420000807ba0030807420176808620104807420030804fa0084806fa01be806fa01be806fa01ee80772001e806fa0164808187960806fa001e1e580796080002000080002000080002003080079fe6080001ffa61e580796080001fe601e58079608068201a08068201a08068201d0806fa0000806820146807a200d48068200008043879608051a01468051a01468051a017680591ffa68051a00ec80638796080519ffa61e5807960807a201e8807a201e8807a20218808187960807a2018e808c2011c807a079608055879608035200d48035079608035201041e58079608035079608047079601e58079601e58079608068201a08068201a08068201d0806fa0000806820146807a079608068200001e580796080002000080002000080002003080079fe6080001ffa61e580796080001fe601e58079608043a010e8043879608043a013e1e58079608043879608055879601e58079601e58079608015200541e58079608015200841e58079601e58079601e58079601e58079601e58079608000200008000200008000200008000200008000200008000200008000200008000079608000200008000200008000200008000200008000200008000079608000200001e58079608000200008000200008000200008000079608000200008000200008000079608000079608000200008000079608000200001e58079608000079608009479601e58079601e58079608000200008000200008000200008000200008000200008000079608000200001e580796080002000080002000080001ff4080002004c80002003b1e58079608009602701e58079608000200008000079608000200001e58079608000079608000079601e58079601e58079608000200001e580796080002004c1e58079601e58079601e58079601e58079601e580796080002000080002000080002000080000796080002000080002000080000796080000796080002000080000796080002003b1e5807960800007960800ec79601e58079601e580796080002000080002002580000796080000796080002003b7fd0202708000079608013079608000079608000079601e58079601e5807960800007960809c079601e58079601e58079608000200008000079608000200251e58079608000079608000079601e58079601e58079608000200001e58079608000202701e58079601e58079601e58079601e58079601e58079608000079608000079601e58079601e58079608000079608013079601e58079601e58079601e58079601e58079601e58079601e58079601e58079601e58079601e58079601e5807960
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma step1 : ∀ i : Fin 4,
  let w := ofCode 2 i
  arrive 0 (f 0) w ≤ 2*(potential 1 (f 1) w + potential 1 (f 1) (rev w)) + 832 :=
  by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma step2 : ∀ i : Fin 8,
  let w := ofCode 3 i
  arrive 1 (f 1) w ≤ 2*(potential 2 (f 2) w + potential 2 (f 2) (rev w)) + 0 :=
  by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma step3 : ∀ i : Fin 16,
  let w := ofCode 4 i
  arrive 2 (f 2) w ≤ 2*(potential 3 (f 3) w + potential 3 (f 3) (rev w)) + 832 :=
  by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma step4 : ∀ i : Fin 32,
  let w := ofCode 5 i
  arrive 3 (f 3) w ≤ 2*(potential 4 (f 4) w + potential 4 (f 4) (rev w)) + 0 :=
  by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma single : ∀ i : Fin 64, arrive 4 (f 4) (ofCode 6 i) ≤ 832 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma double : ∀ a b : Bool, ∀ i j : Fin 16,
  let w := fill a b i
  let u := fill a b j
  arrive 4 (f 4) w + arrive 4 (f 4) u + q w u + q u w ≤ 832 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma triple : ∀ i j k : Fin 16,
  let w := fill false false i
  let u := fill false false j
  let v := fill false false k
  arrive 4 (f 4) w + arrive 4 (f 4) u + arrive 4 (f 4) v +
    q w u + q u w + q w v + q v w + q u v + q v u ≤ 832 := by
  intro i
  fin_cases i <;> decide +kernel
instance (z : Wheel Bool) : Decidable (heavy z) := by unfold heavy;infer_instance
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma cycle : ∀ k : Fin 1024, let z := ofCode 10 k
  (true = true → heavy z) → 0 ≤ ∑ i : Fin 10, q (forth (rot z i)) (back (rot z i)) := by
  apply batches (a:=8) (b:=128)
  intro i
  fin_cases i <;> decide +kernel
end Path15.RateTight
namespace Path15
namespace RateTight
def certificate : Price true 11088 (-5280) 208 where
  cost := f
  extra := q
  scale := by decide
  base := by
    intro w
    obtain ⟨i,rfl⟩ := all_words 1 w
    exact (show ∀ j : Fin 2, (if ofCode 1 j 0 then (-5280:ℤ) else 11088) ≤
      potential 0 (f 0) (ofCode 1 j) by decide +kernel) i
  step := by
    intro t h w
    obtain ⟨i,rfl⟩ := all_words (t+1+1) w
    have d : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
    rcases d with d|d|d|d <;> subst t
    · exact step1 i
    · exact step2 i
    · exact step3 i
    · exact step4 i
  one := by
    intro w
    obtain ⟨i,rfl⟩ := all_words 6 w
    exact single i
  two := by
    intro w u h
    obtain ⟨i,e⟩ := fill_eq w
    obtain ⟨j,t⟩ := fill_eq u
    rw [← h.1,← h.2] at t
    have ok := double (w 0) (tip w) i j
    dsimp only at ok
    rw [e,t] at ok
    exact ok
  three := by
    intro w u v h g a b
    obtain ⟨i,e⟩ := fill_eq w
    obtain ⟨j,t⟩ := fill_eq u
    obtain ⟨k,d⟩ := fill_eq v
    rw [← h.1,← h.2,a,b] at t
    rw [← g.1,← g.2,a,b] at d
    rw [a,b] at e
    have ok := triple i j k
    dsimp only at ok
    rw [e,t,d] at ok
    exact ok
  rotation := by
    intro z h
    obtain ⟨i,rfl⟩ := all_words 10 z
    exact cycle i h
end RateTight
end Path15
end

-- TopOrder
noncomputable section
namespace Descent
open Finset SimpleGraph Classical Grove Alpine Canopy Ten Direct20
variable {n : ℕ} {G : SimpleGraph (Fin n)} {D B Y S T U : Finset (Fin n)}
set_option maxHeartbeats 1500000 in
lemma tight (col : G.Coloring (Fin 2)) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (no : long G 4) (dr : ¬ Mixed.Light G col D)
    (deg : ∀ v ∈ D, 2 ≤ (nbr G D v).card) :
    1386*D.card ≤ 13*D.card*D.card + 2046*boundary G D := by
  have h := Path15.bound Path15.RateTight.certificate col reg no deg (fun _ => dr)
  exact_mod_cast (show 1386*(D.card:ℤ) ≤ 13*D.card*(D.card:ℤ) + 2046*boundary G D by linarith only [h])
set_option maxHeartbeats 1500000 in
theorem cycle80 [NeZero n] {X : Finset (Fin n)} (col : G.Coloring (Fin 2)) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (bad : ¬ SplitFactor G) (lo : 80 ≤ X.card) (co : boundary G X ≤ 18) (cl : Mixed.Clear G X)
    (no : long G 4) :
    ∃ S T U d, S ⊆ Grove.inner G X ∧ Anchored G S 7 ∧
      Ten.Pair G col S T U 7 d ∧ d ≤ 6 := by
  have cy : ringIn G (Grove.inner G X) (2*7) := by
    by_contra h
    have free : ∀ i ≤ 14, ¬ ringIn G (Grove.inner G X) i := by
      intro i le r
      obtain ⟨k,e⟩ := evenRing col r
      by_cases sm : i ≤ 12
      · exact cl _ sm r
      exact h (by rwa [show i = 2*7 by omega] at r)
    have more : 438 ≤ X.card := by
      by_contra! lt
      have check : checkRange 80 437 1 7 18 :=
        checkedRange16 (seq:=[82,135,239,348,401,416,419,420,423,431,452]) (by decide) (by decide +kernel)
      obtain ⟨i,j,r⟩ := interval col reg check lo (by omega) co
      exact free _ j r
    obtain ⟨_,l,c,_⟩ := layer reg X
    exact bad (.inr ⟨_,by omega,by omega,free⟩)
  obtain ⟨S,ss,anc⟩ := anchor reg (by decide) cy
    (fun l h => by by_contra! p; obtain ⟨k,e⟩ := evenRing col h; exact no _ _ (by omega : l ≤ 8) h)
  have := anc.size
  obtain ⟨i,j,A,B,U,V,d,ne,s,t,dj,all,l,u,_⟩ :=
    Force.divide col reg (Ten.blocked14 col reg anc (by decide) bad)
      (by omega : 7 ≤ S.card) anc.out anc.indep
  have p : Ten.Pair G col S (A ∪ B) (U ∪ V) 7 d := ⟨⟨j,i,ne.symm,
    Canopy.toShore reg anc ne s t all ⟨l,by omega⟩ (by simp),
    Canopy.toShore reg anc ne.symm t s ((union_comm _ _).trans all) ⟨l,by omega⟩ (by simp)⟩,dj,all⟩
  exact ⟨_,_,_,_,ss,anc,p,by omega⟩
end Descent
end

-- PeelG
noncomputable section
namespace Mixed
open Finset SimpleGraph Classical Grove Alpine Canopy Ten
variable {n k : ℕ} {G : SimpleGraph (Fin n)} {D X W S : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i : Fin 2}
variable {x y u v z w a b : Fin n} {F A P : Finset (Fin n)}
variable {R : Finset (Fin n)} {j : Fin 2}
variable {B H Y : Finset (Fin n)}
set_option maxHeartbeats 1300000 in
lemma lowVertex (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (strict : 2*cross G Y Xᶜ < boundary G Y) :
    ∃ x ∈ Y, 2*(nbr G Xᶜ x).card + (nbr G Y x).card ≤ 2 := by
  by_contra! h
  have high : 3*Y.card ≤ 2*cross G Y Xᶜ + darts G Y := by
    rw [cross,darts,mul_sum,←sum_add_distrib,show 3*Y.card = ∑ _x ∈ Y, (3:ℕ) by simp [mul_comm]]
    exact sum_le_sum h
  have := boundary_eq reg Y
  omega
set_option maxHeartbeats 1300000 in
lemma strictPeel (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (strict : ∀ Z ⊆ Y, Z.Nonempty → 2*cross G Z Xᶜ < boundary G Z) :
    4*cross G Y Xᶜ ≤ boundary G Y + Y.card := by
  induction Y using Finset.strongInductionOn with
  | _ Y ih =>
    rcases Y.eq_empty_or_nonempty with h|h
    · simp [h,cross]
    obtain ⟨x,m,low⟩ := lowVertex reg (strict Y Subset.rfl h)
    have sub : ({x} : Finset (Fin n)) ⊆ Y := singleton_subset_iff.mpr m
    have sm : Y \ {x} ⊂ Y := by
      exact ⟨sdiff_subset,fun t => (mem_sdiff.mp (t m)).2 (mem_singleton_self _)⟩
    have prev := ih _ sm (fun Z z => strict Z (z.trans sdiff_subset))
    have step := splitCut reg sub
    have cost : boundary G {x} = 3 := by
      have u := boundary_eq reg {x}
      have empty : nbr G {x} x = ∅ := by ext w; simp [nbr]; rintro rfl; simp
      simpa [darts,empty] using u
    have e : cross G {x} (Y \ {x}) ≤ (nbr G Y x).card := by
      rw [cross,sum_singleton]
      exact card_le_card (filter_subset_filter _ sdiff_subset)
    have cut := splitCross G Xᶜ (T:={x}) (R:=Y \ {x}) disjoint_sdiff_self_right
    rw [union_sdiff_of_subset sub,swapCross,swapCross G Xᶜ {x},swapCross G Xᶜ (Y \ {x}),
      show cross G {x} Xᶜ = (nbr G Xᶜ x).card by rw [cross,sum_singleton]] at cut
    have len := card_sdiff_add_card_eq_card sub
    rw [card_singleton] at len
    omega
end Mixed
end

-- Minimum
noncomputable section
namespace Descent
open Finset SimpleGraph Classical Grove Alpine Canopy Ten Direct20
variable {n : ℕ} {G : SimpleGraph (Fin n)} {D B Y S T U X A V : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i j : Fin 2}
set_option maxHeartbeats 1500000 in
lemma leastOrder (col : G.Coloring (Fin 2)) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (no : long G 4) (bad : ¬ SplitFactor G) (top : Mixed.Top G D 18) (dr : ¬ Mixed.Light G col X)
    (x : Mixed.Q G D 18 X) (least : ∀ A, Mixed.Q G D 18 A → X.card ≤ A.card) :
    80 ≤ X.card := by
  have cost := x.2.1
  by_cases a : boundary G X ≤ 15
  · have := (Tier.limits col reg no bad top).2.2.base X ⟨x.1,a,x.2.2⟩
    omega
  have hi := x.2.2
  unfold Mixed.fits Mixed.floorSize at hi
  have b : 38 ≤ X.card := by split_ifs at hi <;> omega
  have deg : ∀ v ∈ X, 2 ≤ (nbr G X v).card := by
    intro v m
    by_contra! h
    have q := singleton_subset_iff.mpr m
    have z := splitCut reg q
    have y : boundary G {v} = 3 := by
      have u := boundary_eq reg {v}
      have empty : nbr G {v} v = ∅ := by ext w; simp [nbr]; rintro rfl; simp
      simpa [darts,empty] using u
    have edge : cross G {v} (X \ {v}) ≤ (nbr G X v).card := by
      simp only [cross,sum_singleton]
      exact card_le_card (filter_subset_filter _ sdiff_subset)
    have w := card_sdiff_add_card_eq_card q
    rw [card_singleton] at w
    have p : Mixed.Q G D 18 (X \ {v}) := by
      refine ⟨sdiff_subset.trans x.1,by omega,?_⟩
      unfold Mixed.fits Mixed.floorSize
      split_ifs at * <;> omega
    have := least _ p
    omega
  have f := tight col reg no dr deg
  have g := (Mixed.paths_valid col reg no X deg).2 dr
  by_contra! sm
  have check : ∀ t : Fin 80,
      (38 ≤ t.val → 13*t.val*t.val + 2046*16 < 1386*t.val ∨ 5*t.val*t.val + 1026*16 < 630*t.val) ∧
      (41 ≤ t.val → 13*t.val*t.val + 2046*17 < 1386*t.val ∨ 5*t.val*t.val + 1026*17 < 630*t.val) ∧
      (47 ≤ t.val → 5*t.val*t.val + 1026*18 < 630*t.val) := by decide +kernel
  have z := check ⟨X.card,sm⟩
  simp only at z
  split_ifs at hi <;> omega
set_option maxHeartbeats 1500000 in
lemma shrink (dr : ¬ Mixed.Light G col D) (sub : X ⊆ D) : ¬ Mixed.Light G col X := by
  rintro ⟨S,anc,s,m⟩
  exact dr ⟨S,anc,s.trans sub,fun i => (m i).trans (card_le_card (inter_subset_inter Subset.rfl sub))⟩
set_option maxHeartbeats 1500000 in
lemma cap (reg : ∀ x, (G.neighborSet x).ncard = 3) (c : boundary G A ≤ 17)
    (h : ¬ Mixed.fits G A) : A.card ≤ 39 := by
  have := Fourteen.parity reg A
  unfold Mixed.fits Mixed.floorSize at h
  split_ifs at h <;> omega
set_option maxHeartbeats 1500000 in
lemma gap (reg : ∀ x, (G.neighborSet x).ncard = 3) (no : long G 4)
    (bad : ¬ Mixed.Light G col X) (sub : A ⊆ X) (cut : boundary G A ≤ 17)
    (ex : 2*cross G A Xᶜ < boundary G A) (sm : A.card ≤ 39) :
    A.card ≤ 32 ∧ (boundary G A ≤ 15 → A.card ≤ 26) := by
  by_contra! less
  obtain ⟨B,m,minimal⟩ := exists_min_image
    (A.powerset.filter fun B => boundary G B + A.card ≤ boundary G A + B.card)
    card ⟨A,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,le_rfl⟩⟩
  obtain ⟨u,h⟩ := mem_filter.mp m
  have ba := mem_powerset.mp u
  have small := card_le_card ba
  have deg : ∀ v ∈ B, 2 ≤ (nbr G B v).card := by
    intro v vm
    by_contra! thin
    have q := singleton_subset_iff.mpr vm
    have g := splitCut reg q
    have y : boundary G {v} = 3 := by
      have u := boundary_eq reg {v}
      have empty : nbr G {v} v = ∅ := by ext w; simp [nbr]; rintro rfl; simp
      simpa [darts,empty] using u
    have edge : cross G {v} (B \ {v}) ≤ (nbr G B v).card := by
      simp only [cross,sum_singleton]
      exact card_le_card (filter_subset_filter _ sdiff_subset)
    have w := card_sdiff_add_card_eq_card q
    rw [card_singleton] at w
    have := minimal (B \ {v}) (mem_filter.mpr
      ⟨mem_powerset.mpr (sdiff_subset.trans ba),by omega⟩)
    omega
  have t := Mixed.withExits reg no (ba.trans sub) deg bad
  have ee := crossSub G ba (Subset.refl Xᶜ)

  have chk : ∀ t : Fin 40, (16 ≤ t.val → 31*t.val*t.val +
      3494*min 17 (t.val-16) + 1216*8 < 3138*t.val) ∧ (12 ≤ t.val → 31*t.val*t.val +
      3494*min 15 (t.val-12) + 1216*7 < 3138*t.val) := by decide +kernel
  have f := chk ⟨B.card,by omega⟩
  simp only at f
  omega
set_option maxHeartbeats 1500000 in
lemma exits (reg : ∀ x, (G.neighborSet x).ncard = 3) (sub : Y ⊆ X) :
    2*cross G Y Xᶜ + boundary G (X \ Y) = boundary G Y + boundary G X := by
  have z := splitCut reg sub
  have e : Yᶜ = X \ Y ∪ Xᶜ := by ext v; simp; specialize @sub v; tauto
  have a : boundary G Y = cross G Y (X \ Y) + cross G Y Xᶜ := by
    rw [outsideEdges,e,splitCross G Y (disjoint_compl_right.mono_left sdiff_subset)]
  omega
end Descent
end

-- Border
noncomputable section
namespace Path18.Border
open Finset Path15
def f (k : ℕ) (u : Seq (Fin 3) k) : ℤ :=
  packed 0x7da820134804d201348012200c0804d200c08012201348012200c08012200c08030200c08030200c0804d200c08012200c08030200c08012200c08042201348012200c08012200c08030200c08030200c08012200c08030200c07eb0200c08030200c0804e200c08030200c08030200c0804e200c0804e20108804d200c08012200c08030200c08012200c08042200c08030200c08030200c0804e200c0804e201088012200c08042200c0804e20108804220108800a9f1ac805da0176805da0138803020176803020138805da0138803020138806c201b08030201b0806c201768030201388030201b0806c20138806c20168805da0138803020138806c201b08030201b0806c20138806c201b0806c201e080a8201b080a8202288030201b0806c201b080a820228806c202288096201768030201388030201b0806c20138806c201688030201b0806c201b080a820228806c20228809620138806c20168806c2022880962016880962000c7cf620176805da0176804e200c0805da00c0804e20176804e200c0804e201b0806c200c0806c201b0805da00c0804e200c0806c201b0804e201b0805a20176804e200c0804e201b0806c200c0806c201b0804e201b0806c201b080a8202a0806c202a0808a200c0806c201b0806c202a0808a201b0808a20258805da00c0804e200c0806c201b0804e201b0805a200c0806c201b0806c202a0808a201b0808a20258804e201b0805a201b0808a20258805a202588033000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007da81f8807f7c1f8807fd61fee07f7c1fee080121f8807fd61fee07fd61fa907ff41fee07ff4200c07f7c1fee080121fee07ff4200c08012200c080091fc40804e200c0804e201b0806c200c0806c201b0804e201b0806c201b08078202a0806c202a0808a200c0806c201b0806c202a0808a201b0808a200d87fe820180809c2018080d820360809c2036080a22018080d82036080d820540811420360811420300809c2036080a22036081142030080a2203008066000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007e501fb2080241fb207f40201808024201808090200c080a82045080a82048081502045081502042081e02096081ec2096082d0208a081ec208a08174000000000000000000000000000000000000000007e501fb208024202a081202054083d82114082e8000000000000007ef820720867800000000000000 (word k u)
def lim (a : Fin 3) (c : Fin 5) : ℤ :=
  packed 0x1da808134203e081082060881932055480c0204e081b0207008176204e081b020a80 (5*a.val+c.val)
def q (a : Fin 3) (c d : Fin 5) : ℤ :=
  packed 0x200008010e1610857c1fe808010e0070803a200c87ff521610803a2016080502004c857c200c8805020120800b1fe807ff52004c800b1ff387fbd1ff7080269ffaa7fae9ff707ffb2011680099ff368026a011680902015080181ffaa8009a015080181ff707fae9ff3680181ff707fa01fe407f571fec87f681fc807f571fdf07f681fef47f451fec87f681fe207fdc1fd907f681fef47fdc1fd307f281fc807f451fd907f281fac0 (25*a.val+5*c.val+d.val)
def extra (w v : Seq Bool 5) : ℤ := q (endsN w) (coreN w) (coreN v)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma start : ∀ i : Fin 3, let w := code 1 i
    value 19872 (3648) (-2112) (w 0) ≤ credit 0 (f 0) w := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma step1 : ∀ i : Fin 9, let w := code 2 i
  input 0 (f 0) w ≤ 2*(credit 1 (f 1) w + credit 1 (f 1) (rev w)) + 2688 :=
  by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma step2 : ∀ i : Fin 27, let w := code 3 i
  input 1 (f 1) w ≤ 2*(credit 2 (f 2) w + credit 2 (f 2) (rev w)) + 0 :=
  by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma step3 : ∀ i : Fin 81, let w := code 4 i
  input 2 (f 2) w ≤ 2*(credit 3 (f 3) w + credit 3 (f 3) (rev w)) + 2688 :=
  by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma step4 : ∀ i : Fin 243, let w := code 5 i
  input 3 (f 3) w ≤ 2*(credit 4 (f 4) w + credit 4 (f 4) (rev w)) + 0 :=
  by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma cap : ∀ i : Fin 729, let w := code 6 i
  input 4 (f 4) w ≤ lim (endsN (flag ∘ w)) (coreN (flag ∘ w)) := by
  apply batches (a:=9) (b:=81)
  intro i
  fin_cases i <;> decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma single : ∀ (a : Fin 3) (i : Fin 5), lim a i ≤ 2688 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma double : ∀ (a : Fin 3) (i j : Fin 5),
  lim a i + lim a j + q a i j + q a j i ≤ 2688 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma triple : ∀ (i j k : Fin 5),
  lim 0 i + lim 0 j + lim 0 k + q 0 i j + q 0 j i + q 0 i k + q 0 k i +
    q 0 j k + q 0 k j ≤ 2688 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma cycle : ∀ k : Fin 1024, let z := ofCode 10 k
  heavy z → 0 ≤ ∑ i : Fin 10, extra (forth (rot z i)) (back (rot z i)) := by
  apply batches (a:=8) (b:=128)
  intro i
  fin_cases i <;> decide +kernel
end Path18.Border
end
noncomputable section
namespace Path18.Border
open Finset Path15
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma top (w : Seq (Fin 3) 5) :
    input 4 (f 4) w ≤ lim (endsN (flag ∘ w)) (coreN (flag ∘ w)) := by
  obtain ⟨i,rfl⟩ := allCodes 6 w
  exact cap i
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma equal {w u : Seq (Fin 3) 5} (h : same w u) :
    endsN (flag ∘ w) = endsN (flag ∘ u) := by
  apply Fin.ext
  change b01 (flag (w 0)) + b01 (flag (tip w)) = b01 (flag (u 0)) + b01 (flag (tip u))
  rw [h.1,h.2]
def valid : Rate 19872 (3648) (-2112) 672 where
  cost := f
  extra := extra
  scale := by decide
  base := by
    intro w
    obtain ⟨i,rfl⟩ := allCodes 1 w
    exact start i
  step := by
    intro t h w
    obtain ⟨i,rfl⟩ := allCodes (t+1+1) w
    have d : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
    rcases d with d|d|d|d <;> subst t
    · exact step1 i
    · exact step2 i
    · exact step3 i
    · exact step4 i
  one := fun w => (top w).trans (single _ _)
  two := by
    intro w u h
    have hw := top w
    have hu := top u
    have b := double (endsN (flag ∘ w)) (coreN (flag ∘ w)) (coreN (flag ∘ u))
    unfold extra
    rw [←equal h] at hu ⊢
    omega
  three := by
    intro w u v h g a b
    have hw := top w
    have hu := top u
    have hv := top v
    have e : endsN (flag ∘ w) = 0 := by
      apply Fin.ext
      change b01 (flag (w 0)) + b01 (flag (tip w)) = 0
      rw [a,b];rfl
    have c := triple (coreN (flag ∘ w)) (coreN (flag ∘ u)) (coreN (flag ∘ v))
    unfold extra
    rw [e] at hw
    rw [←equal h,e] at hu
    rw [←equal g,e] at hv
    rw [←equal h,←equal g,e]
    omega
  rotation := by
    intro z h
    obtain ⟨i,rfl⟩ := all_words 10 z
    exact cycle i h
end Path18.Border
end
noncomputable section
namespace Path18
open Finset SimpleGraph Classical Grove Path15
variable {n k : ℕ} {G : SimpleGraph (Fin n)} {A X : Finset (Fin n)} {x y z s : ℤ}
variable {w : Wheel (Fin n)}
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma heavyWingIn (a : Around G A w) (col : G.Coloring (Fin 2))
    (reg : ∀ x, (G.neighborSet x).ncard = 3) (no : long G 4)
    (sub : A ⊆ X) (deg : ∀ v ∈ A, 2 ≤ (nbr G A v).card)
    (bad : ∀ C ⊆ A, Anchored G C 5 → (∀ i, 3 ≤ (roots G col i C ∩ X).card) → False) : heavy (mark G X ∘ w) := by
  let S := univ.image w
  let f : Fin 10 ↪ Fin n := ⟨w,a.inj⟩
  have anchor : Anchored G S 5 := by
    obtain ⟨l,r⟩ := clean (f:=f) (S:=S) (by decide) reg a.edge
      (fun i h => by by_contra! p;exact no _ _ (by omega) h) rfl
    exact ⟨by simp [S,card_image_of_injective _ a.inj],⟨inferInstance,f,rfl,a.edge⟩,l,r⟩
  by_contra few
  apply bad S (image_subset_iff.mpr (fun _ _ => a.mem _)) anchor
  intro i
  let R := roots G col i S \ X
  have miss (r) (m : r ∈ R) :
      ∃ j, col (w j) ≠ i ∧ mark G X (w j) = true ∧ G.Adj (w j) r := by
    obtain ⟨root,out⟩ := mem_sdiff.mp m
    obtain ⟨_,ri,x,xs,e⟩ := root_mem root
    obtain ⟨j,_,rfl⟩ := mem_image.mp xs
    refine ⟨j,fun h => col.valid e (ri.trans h.symm),?_,e.symm⟩
    have low : 1 ≤ (nbr G Xᶜ (w j)).card := card_pos.mpr
      ⟨r,mem_filter.mpr ⟨mem_compl.mpr out,e.symm⟩⟩
    have := degreeSplit reg X (w j)
    have h := (deg _ (a.mem j)).trans (show (nbr G A (w j)).card ≤ (nbr G X (w j)).card from
      card_le_card (filter_subset_filter _ sub))
    simp [mark];omega
  let idx (r) := if h : r ∈ R then (miss r h).choose else 0
  have hi {r} (m : r ∈ R) :
      col (w (idx r)) ≠ i ∧ mark G X (w (idx r)) = true ∧ G.Adj (w (idx r)) r := by
    simpa [idx,m] using (miss r m).choose_spec
  let p := if col (w 0) = i then 1 else 0
  have h : R.card ≤ (univ.filter fun j : Fin 10 => j.val%2=p ∧ (mark G X ∘ w) j=true).card := by
    apply card_le_card_of_injOn idx
    · intro r m
      have g := hi m
      refine mem_filter.mpr ⟨mem_univ _,?_,g.2.1⟩
      have := a.colour col (idx r)
      unfold p;split <;> omega
    intro u hu v hv eq
    have e := (hi hu).2.2
    rw [eq] at e
    have x : w (idx v) ∈ S := mem_image_of_mem _ (mem_univ _)
    exact anchor.indep e (hi hv).2.2
      (fun h => (root_mem (mem_sdiff.mp hu).1).1 (h.mp x))
      (fun h => (root_mem (mem_sdiff.mp hv).1).1 (h.mp x))
  have card : R.card ≤ 2 := by
    by_contra! ge
    apply few
    unfold p at h
    split at h
    · exact Or.inr (le_trans (show 3 ≤ R.card by omega) h)
    · exact Or.inl (le_trans (show 3 ≤ R.card by omega) h)
  have := card_sdiff_add_card_inter (roots G col i S) X
  rw [Direct20.rootCount col i reg anchor] at this
  unfold R at card;omega
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma rotatesIn (P : Rate x y z s) (col : G.Coloring (Fin 2))
    (reg : ∀ x, (G.neighborSet x).ncard = 3) (no : long G 4)
    (sub : A ⊆ X) (deg : ∀ v ∈ A, 2 ≤ (nbr G A v).card)
    (bad : ∀ C ⊆ A, Anchored G C 5 → (∀ i, 3 ≤ (roots G col i C ∩ X).card) → False) :
    0 ≤ ∑ z ∈ circles G A, pairedCost G A X P (forth z) (back z) := by
  let F (z : Wheel (Fin n)) := pairedCost G A X P (forth z) (back z)
  have h : 0 ≤ ∑ z ∈ circles G A, ∑ i : Fin 10, F (rot z i) :=
    sum_nonneg fun z m => P.rotation (mark G X ∘ z)
      (heavyWingIn (mem_circles.mp m) col reg no sub deg bad)
  rw [sum_comm] at h
  simp_rw [rotate_sum] at h
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  change 0 ≤ ∑ z ∈ circles G A, F z
  omega
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma correctionIn (P : Rate x y z s) (col : G.Coloring (Fin 2))
    (reg : ∀ x, (G.neighborSet x).ncard = 3) (no : long G 4)
    (sub : A ⊆ X) (deg : ∀ v ∈ A, 2 ≤ (nbr G A v).card)
    (bad : ∀ C ⊆ A, Anchored G C 5 → (∀ i, 3 ≤ (roots G col i C ∩ X).card) → False) :
    0 ≤ ∑ p ∈ paths G A 5, ∑ q ∈ others G A p, pairedCost G A X P p q := by
  refine (rotatesIn P col reg no sub deg bad).trans (le_of_eq ?_)
  rw [sum_sigma']
  refine sum_bij (fun z _ => ⟨forth z,back z⟩) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro z hz
    have a := mem_circles.mp hz
    exact mem_sigma.mpr ⟨mem_paths.mpr a.first, mem_filter.mpr
      ⟨mem_paths.mpr a.second,rfl,a.different⟩⟩
  · intro z _ w _ h
    have l := congrArg Sigma.fst h
    have r := congrArg (fun u : Sigma fun _ : Route n 5 => Route n 5 => u.snd) h
    exact (arc_self z).symm.trans ((congrArg₂ arc l r).trans (arc_self w))
  rintro ⟨p,q⟩ m
  obtain ⟨a,c⟩ := mem_sigma.mp m
  obtain ⟨d,e,f⟩ := mem_filter.mp c
  refine ⟨arc p q,mem_circles.mpr (paired col no (mem_paths.mp a) (mem_paths.mp d) e f),?_⟩
  simp only [forth_arc,back_arc (p:=p) (q:=q) e]
end Path18
end
noncomputable section
namespace Path18
open Finset SimpleGraph Classical Grove Path15
variable {n k : ℕ} {G : SimpleGraph (Fin n)} {A X : Finset (Fin n)} {x y z s : ℤ}
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma upperIn (P : Rate x y z s) (col : G.Coloring (Fin 2))
    (reg : ∀ x, (G.neighborSet x).ncard = 3) (no : long G 4)
    (sub : A ⊆ X) (deg : ∀ v ∈ A, 2 ≤ (nbr G A v).card)
    (bad : ∀ C ⊆ A, Anchored G C 5 → (∀ i, 3 ≤ (roots G col i C ∩ X).card) → False) :
    (∑ _p ∈ paths G A 1, 4*s) + (∑ _p ∈ paths G A 3, 4*s) +
    (∑ p ∈ paths G A 5, input 4 (P.cost 4) (tag G A X ∘ p)) ≤ 2*s*A.card*A.card := by
  have q := sum_le_sum (s:=targets G col A) (fun u _ => target_bound (A:=A) P col no reg sub u)
  rw [sum_add_distrib,sum_add_distrib,mass col (by decide),mass col (by decide),mass col (by decide)] at q
  simp only [due,sum_add_distrib] at q
  have z := correctionIn P col reg no sub deg bad
  have cap := targetCount (A:=A) col
  have t : 2*(targets G col A).card*(2*s) ≤ (A.card:ℤ)*A.card*(2*s) := by
    apply mul_le_mul_of_nonneg_right _ (by have := P.scale;omega)
    exact_mod_cast cap
  simp only [sum_const,nsmul_eq_mul] at q ⊢
  linarith only [q,t,z]
end Path18
end
noncomputable section
namespace Path18
open Finset SimpleGraph Classical Grove Path15
variable {n k : ℕ} {G : SimpleGraph (Fin n)} {A X : Finset (Fin n)} {x y z s : ℤ}
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma boundIn (P : Rate x y z s) (col : G.Coloring (Fin 2))
    (reg : ∀ x, (G.neighborSet x).ncard = 3) (no : long G 4)
    (sub : A ⊆ X) (deg : ∀ v ∈ A, 2 ≤ (nbr G A v).card)
    (bad : ∀ C ⊆ A, Anchored G C 5 → (∀ i, 3 ≤ (roots G col i C ∩ X).card) → False) :
    4 * (x*A.card + (y-x)*boundary G A + (z-y)*cross G A Xᶜ) ≤ 2*s*A.card*A.card := by
  have a := start_bound P reg sub deg
  have c := step_bound P reg sub deg (k:=0) (by decide)
  have d := step_bound P reg sub deg (k:=1) (by decide)
  have e := step_bound P reg sub deg (k:=2) (by decide)
  have f := step_bound P reg sub deg (k:=3) (by decide)
  have g := upperIn P col reg no sub deg bad
  rw [growCost reg sub deg] at g
  change _ + 4*creditSum G A X P 4 ≤ _ at g
  simp only [show 0%2=0 by decide,show 1%2≠0 by decide,
    if_true,if_false,sum_const_zero,add_zero] at c d e f
  linarith only [a,c,d,e,f,g]
end Path18
end
noncomputable section
namespace Descent
open Finset SimpleGraph Classical Grove Alpine Canopy Ten Direct20
variable {n : ℕ} {G : SimpleGraph (Fin n)} {D B Y S T U X A V : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i j : Fin 2}
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma forbid (col : G.Coloring (Fin 2)) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (no : long G 4) (A X : Finset (Fin n)) (sub : A ⊆ X)
    (dr : ∀ C ⊆ A, Anchored G C 5 → (∀ i, 3 ≤ (roots G col i C ∩ X).card) → False)
    (cut : boundary G A ≤ 15) (ex : cross G A Xᶜ ≤ 4) (lo : 21 ≤ A.card)
    (sm : A.card ≤ 35) : False := by
  obtain ⟨B,m,minimal⟩ := exists_min_image
    (A.powerset.filter fun B => boundary G B + A.card ≤ boundary G A + B.card)
    card ⟨A,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,le_rfl⟩⟩
  obtain ⟨u,h⟩ := mem_filter.mp m
  have ba := mem_powerset.mp u
  have small := card_le_card ba
  have deg : ∀ v ∈ B, 2 ≤ (nbr G B v).card := by
    intro v vm
    by_contra! thin
    have q := singleton_subset_iff.mpr vm
    have g := splitCut reg q
    have y : boundary G {v} = 3 := by
      have u := boundary_eq reg {v}
      have empty : nbr G {v} v = ∅ := by ext w; simp [nbr]; rintro rfl; simp
      simpa [darts,empty] using u
    have edge : cross G {v} (B \ {v}) ≤ (nbr G B v).card := by
      simp only [cross,sum_singleton]
      exact card_le_card (filter_subset_filter _ sdiff_subset)
    have w := card_sdiff_add_card_eq_card q
    rw [card_singleton] at w
    have := minimal (B \ {v}) (mem_filter.mpr
      ⟨mem_powerset.mpr (sdiff_subset.trans ba),by omega⟩)
    omega

  have q := Path18.boundIn Path18.Border.valid col reg no (ba.trans sub) deg
    (fun C c => dr C (c.trans ba))
  have t : 414*B.card ≤ 7*B.card*B.card + 338*boundary G B + 120*cross G B Xᶜ := by
    exact_mod_cast (show 414*(B.card:ℤ) ≤ 7*B.card*(B.card:ℤ) + 338*boundary G B +
      120*cross G B Xᶜ by linarith only [q])
  have ee := crossSub G ba (Subset.refl Xᶜ)
  have chk : ∀ t : Fin 36, 6 ≤ t.val → 7*t.val*t.val +
      338*min 15 (t.val-6) + 120*4 < 414*t.val := by decide +kernel
  have g := chk ⟨B.card,by omega⟩ (by simp;omega)
  simp only at g
  omega
end Descent
namespace Descent
open Finset SimpleGraph Classical Grove Alpine Canopy Ten Direct20
variable {n : ℕ} {G : SimpleGraph (Fin n)}
end Descent
end

-- OutsideDark
noncomputable section
namespace ExteriorFinal
open Finset SimpleGraph Classical Grove Alpine Canopy Ten Direct20
variable {n : ℕ} {G : SimpleGraph (Fin n)} {D B Y S T U X A V Z : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i j : Fin 2}
set_option maxHeartbeats 1500000 in
lemma witness (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (no : long G 4) (bad : ¬ SplitFactor G) (top : Mixed.Top G D 18)
    (anc : Anchored G S 5) (sd : S ⊆ D) (many : ∀ i, 3 ≤ (roots G col i S ∩ D).card) :
    ∃ Z, Mixed.Q G D 12 Z ∧ Disjoint Z S ∧ ∃ i, Disjoint Z (roots G col i S) := by
  obtain ⟨T,U,i,j,r,a,b,dj,good⟩ := chooseSide col reg anc le_rfl bad sd top.linked
  have u := cutSubmod reg D T
  have v := a.edge
  have rr := a.surplus
  have aug : boundary G ((D ∩ T) ∪ S) ≤ 12 := by
    have eq : D ∩ (T ∪ S) = (D ∩ T) ∪ S := by ext y; simp;have := @sd y;tauto
    have eq' : D ∪ (T ∪ S) = D ∪ T := by ext y;simp;have := @sd y;tauto
    have sc := cutSubmod reg D (T ∪ S)
    rw [eq,eq'] at sc
    have := anchorCut16 anc
    have := joinCut16 reg a.off
    have := a.number
    have := (rootCut16 (col:=col) (i:=i) (S:=S) (G:=G) Subset.rfl).trans (crossSub G a.contains Subset.rfl)
    omega
  have off : Disjoint (D ∩ T) S := a.off.mono_left inter_subset_right
  have left : roots G col i S ∩ D ⊆ D ∩ T :=
    subset_inter inter_subset_right (inter_subset_left.trans a.contains)
  have y : 15 ≤ (D ∩ T).card := by
    by_contra! h
    have := card_union_of_disjoint off
    have := anc.size
    exact leaves reg no anc subset_union_right (left.trans subset_union_left) inter_subset_left
      (many i) (gap col reg no aug (by omega)).1 aug
  have cheap : boundary G (D ∩ T) ≤ 12 := by omega
  exact ⟨_,⟨inter_subset_left,cheap,by unfold Mixed.fits; rwa [Mixed.smallFloor cheap]⟩,off,j,disjoint_left.mpr fun _ m h => disjoint_left.mp dj (mem_inter.mp m).2 (b.contains h)⟩
end ExteriorFinal
end

-- OutsideTen
noncomputable section
namespace ExteriorFinal
open Finset SimpleGraph Classical Grove Alpine Canopy Ten Direct20
variable {n : ℕ} {G : SimpleGraph (Fin n)} {D B Y S T U X A V Z : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i j : Fin 2}
set_option maxHeartbeats 1500000 in
lemma trim (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (top : Mixed.Top G D 18)
    (least : ∀ B ⊆ D, 47 ≤ B.card → boundary G B ≤ 18 → X.card ≤ B.card)
    (yd : Y ⊆ D) (lt : Y.card < D.card)
    {k : ℕ} (size : 47+k ≤ Y.card) (budget : boundary G Y + k ≤ 18) :
    X.card + k ≤ Y.card := by
  induction k generalizing Y with
  | zero => exact least Y yd size budget
  | succ k ih =>
    have q : Mixed.Q G D 18 Y := by
      refine ⟨yd,by omega,?_⟩
      unfold Mixed.fits Mixed.floorSize
      split_ifs <;> omega
    obtain ⟨A,_,less,_⟩ := top.linked.localize reg yd (fun li => lt.not_ge (top.least Y q li))
    obtain ⟨v,m,deg⟩ : ∃ v ∈ Y, (nbr G Y v).card ≤ 2 := by
      by_contra! h
      have zero : boundary G Y = 0 := by
        rw [outsideEdges]
        apply sum_eq_zero
        intro v m
        have := h v m
        have := degreeSplit reg Y v
        omega
      omega
    have sub := singleton_subset_iff.mpr m
    have t := strip reg sub (fun x mx => (mem_singleton.mp mx).symm ▸ deg)
    have de : (fun a b : Fin n => Classical.propDecidable (a = b)) = instDecidableEqFin n := Subsingleton.elim _ _
    rw [de] at t
    have c := card_sdiff_add_card_eq_card sub
    rw [card_singleton] at c
    have := ih (Y:=Y \ {v}) (sdiff_subset.trans yd) (by omega) (by omega) (by omega)
    omega
end ExteriorFinal
end

-- OutsideClose
noncomputable section
namespace ExteriorFinal
open Finset SimpleGraph Classical Grove Alpine Canopy Ten Direct20
variable {n k : ℕ} {G : SimpleGraph (Fin n)} {D B Y S T U X A V Z : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i j : Fin 2}
set_option maxHeartbeats 1500000 in
lemma exits (reg : ∀ x, (G.neighborSet x).ncard = 3) (sub : Y ⊆ X) :
    2*cross G Y Xᶜ + boundary G (X \ Y) = boundary G Y + boundary G X := by
  have z := splitCut reg sub
  have e : Yᶜ = X \ Y ∪ Xᶜ := by ext v; simp; specialize @sub v; tauto
  have a : boundary G Y = cross G Y (X \ Y) + cross G Y Xᶜ := by
    rw [outsideEdges,e,splitCross G Y (disjoint_compl_right.mono_left sdiff_subset)]
  omega
end ExteriorFinal
end

-- LocalTenCore
noncomputable section
namespace LocalMinimum
open ExteriorFinal
open Finset SimpleGraph Classical Grove Alpine Canopy Ten Direct20
variable {n : ℕ} {G : SimpleGraph (Fin n)} {D B Y S T U X A V : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i j : Fin 2}
structure Core (G : SimpleGraph (Fin n)) (col : G.Coloring (Fin 2)) (D X : Finset (Fin n)) : Prop where
  start : Tier.Start G col D 18
  q : Tier.Q G D 18 X
  large : 146 ≤ X.card
  least : Tier.Low G D 18 X.card
set_option maxHeartbeats 1500000 in
lemma pick (col : G.Coloring (Fin 2)) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (no : long G 4) (bad : ¬ SplitFactor G) (top : Mixed.Top G D 18)
    (small : boundary G D ≤ 12) : ∃ X, Core G col D X := by
  let F := univ.filter (Tier.Q G D 18)
  have d := Tier.up (p:=12) (D:=D) (G:=G) (X:=D) ⟨Subset.rfl,small,top.good.2.2⟩ (by decide)
  obtain ⟨X,m,h⟩ := exists_min_image F Finset.card (show F.Nonempty from
    ⟨D,mem_filter.mpr ⟨mem_univ _,d.1,by omega,d.2.2⟩⟩)
  have x := (mem_filter.mp m).2
  have t := (Tier.limits col reg no bad top).2.2
  refine ⟨X,t,x,?_,fun A a => h A (mem_filter.mpr ⟨mem_univ _,a⟩)⟩
  by_cases c : boundary G X ≤ 17
  · have := t.prev X ⟨x.1,c,x.2.2⟩
    omega
  have := x.2.2
  unfold Tier.fits Tier.floorSize at this
  split_ifs at this <;> omega
variable {Z : Finset (Fin n)}
end LocalMinimum
end

-- Cross
noncomputable section
namespace Descent
open Finset SimpleGraph Classical Grove Alpine Canopy Ten Direct20
variable {n : ℕ} {G : SimpleGraph (Fin n)} {D B Y S T U X A V : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i j : Fin 2}
structure Base (G : SimpleGraph (Fin n)) (col : G.Coloring (Fin 2)) (D X : Finset (Fin n)) : Prop where
  top : Mixed.Top G D 18
  dr : ¬ Mixed.Light G col D
  x : Mixed.Q G D 18 X
  least : ∀ A, Mixed.Q G D 18 A → X.card ≤ A.card
  big : 80 ≤ X.card
set_option maxHeartbeats 1500000 in
lemma Base.meet (b : Base G col D X) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (y : Mixed.Q G D 18 Y) : ¬ Disjoint X Y := by
  apply Mixed.meet reg b.top le_rfl le_rfl _ b.x y
  intro B C A E q _ cmp _ _ a e u v
  have := b.big.trans (b.least B q)
  have := q.2.1
  have := cap reg (by omega) u
  have := cap reg (by omega) v
  omega
set_option maxHeartbeats 1500000 in
lemma qual (s : Y ⊆ D) (c : boundary G Y ≤ 18) (l : 47 ≤ Y.card) :
    Mixed.Q G D 18 Y := by
  refine ⟨s,c,?_⟩
  unfold Mixed.fits Mixed.floorSize
  split_ifs <;> omega
set_option maxHeartbeats 1500000 in
lemma Base.grow (b : Base G col D X) (s : Y ⊆ X) (lt : Y.card < X.card)
    (l : 47 ≤ Y.card) : 19 ≤ boundary G Y := by
  by_contra! h
  exact lt.not_ge (b.least _ (qual (s.trans b.x.1) (by omega) l))
set_option maxHeartbeats 1500000 in
lemma Base.peel (b : Base G col D X) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (s : U ⊆ X) (small : U.card ≤ 33) :
    ∀ Z ⊆ U, Z.Nonempty → 2*cross G Z Xᶜ < boundary G Z := by
  intro Z z m
  have sub := z.trans s
  have := card_sdiff_add_card_eq_card sub
  have := b.big
  have := card_le_card z
  have := card_pos.mpr m
  have := b.grow (sdiff_subset (s:=X) (t:=Z)) (by omega) (by omega)
  have := exits reg sub
  have := b.x.2.1
  omega
set_option maxHeartbeats 1500000 in
lemma Base.transfer {k : ℕ} (b : Base G col D X) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (no : long G 4) (y : Mixed.Q G D 18 Y) (klo : 6 ≤ k) (khi : k ≤ 7)
    (price : boundary G Y ≤ 3*k-3) (lo : 3*k ≤ (X \ Y).card)
    (wide : (X \ Y).card ≤ 46 → 19 ≤ boundary G (X ∩ Y))
    (deep : boundary G (X \ Y) ≤ 3*k-3 → cross G (X \ Y) Xᶜ ≤ 9 → 47 ≤ (X \ Y).card) :
    (X \ Y).card ≤ 32 ∧ boundary G (X \ Y) ≤ 3*k+3 ∧
    (3*k ≤ boundary G (X \ Y) → (X \ Y).card ≤ 26) ∧
    (3*k < boundary G (X \ Y) → (X \ Y).card ≤ 20) ∧
    boundary G D + boundary G (X \ Y) ≤ 3*k-3 + 2*cross G (X \ Y) Xᶜ := by
  have c := b.x.2.1
  have d := y.2.1
  have a := Fourteen.posi reg X Y
  have g := cutSubmod reg X Y
  have z := b.least Y y
  have m := card_sdiff_add_card_inter X Y
  have p := card_sdiff_add_card_inter Y X
  rw [inter_comm Y X] at p
  have l := b.big
  have u : (X \ Y).card ≤ 46 := by
    by_cases w : boundary G (X \ Y) ≤ 18
    · by_contra! t
      have := b.meet reg y
      have e : Disjoint (X \ Y) Y := disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2
      have q := qual (sdiff_subset.trans b.x.1) w (by omega)
      exact Mixed.meet reg b.top le_rfl le_rfl (fun B C A E f _ cmp _ _ i j h k => by
        have := l.trans (b.least B f)
        have := f.2.1
        have := cap reg (by omega) h
        have := cap reg (by omega) k
        omega) q y e
    have av : boundary G (Y \ X) ≤ 17 := by omega
    have := cap reg av (fun h => b.meet reg ⟨sdiff_subset.trans y.1,by omega,h⟩
      (disjoint_left.mpr fun _ r t => (mem_sdiff.mp t).2 r))
    omega
  have w := wide u
  have cheap : boundary G (X ∪ Y) ≤ 17 := by omega
  have q := qual (union_subset b.x.1 y.1) (show boundary G (X ∪ Y) ≤ 18 by omega)
    ((show 47 ≤ X.card by omega).trans (card_le_card subset_union_left))
  have floor := (Tier.lowerTop reg b.top (show boundary G (X ∪ Y) ≤ 18 by omega) (Z:=X ∪ Y) ⟨q.1,le_rfl,q.2.2⟩).good.2.1
  have cut := exits reg (show X \ Y ⊆ X from sdiff_subset)
  rw [show X \ (X \ Y) = X ∩ Y by ext;simp] at cut
  have xh : 3*k-3 < boundary G (X \ Y) := by omega
  have av : boundary G (Y \ X) ≤ 17 := by omega
  have vd : Y \ X ⊆ D := sdiff_subset.trans y.1
  have notfit : ¬ Mixed.fits G (Y \ X) := fun h => b.meet reg ⟨vd,by omega,h⟩
    (disjoint_left.mpr fun _ r t => (mem_sdiff.mp t).2 r)
  have sub : Y \ X ⊆ X ∪ Y := sdiff_subset.trans subset_union_right
  have ex := exits reg sub
  rw [show (X ∪ Y) \ (Y \ X) = X by ext;simp;tauto] at ex
  have cmp := crossSub G (Subset.refl (Y \ X)) (compl_le_compl q.1)
  have less := gap reg no b.dr vd av (by omega) (cap reg av notfit)
  have few := ((Mixed.density_of_paths col reg no (Mixed.paths_valid col reg no)).few _ notfit).2.2.2
  have := ((Mixed.density_of_paths col reg no (Mixed.paths_valid col reg no)).few _ notfit).2.2.1
  omega
end Descent
end

-- Unified
noncomputable section
namespace Mixed
open Finset SimpleGraph Classical Grove Alpine Canopy Ten
variable {n k : ℕ} {G : SimpleGraph (Fin n)} {D X W S : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i : Fin 2}
variable {x y u v z w a b : Fin n} {F A P : Finset (Fin n)}
variable {R : Finset (Fin n)} {j : Fin 2}
set_option maxHeartbeats 1300000 in
lemma threeBoth (hi : k ≤ 7) [NeZero (2*k)] {r s t : Fin (2*k)} (p : 6 ≤ (s-r).val) (q : 6 ≤ (t-r).val)
    (h : 6 ≤ (t-s).val) (p' : 6 ≤ (r-s).val) (q' : 6 ≤ (r-t).val)
    (h' : 6 ≤ (s-t).val) : False := by
  have order (a b : Fin (2*k)) (v : 6 ≤ (b-a).val) : a ≤ b → a.val+6 ≤ b.val := by
    intro l;rw [Fin.sub_val_of_le l] at v;omega
  have := order r s p
  have := order r t q
  have := order s t h
  have := order s r p'
  have := order t r q'
  have := order t s h'
  have gap (a b : Fin (2*k)) (v : 6 ≤ (b-a).val) (w : 6 ≤ (a-b).val) :
      a.val ≤ b.val+8 := by
    by_cases eq : a = b
    · subst b;omega
    have := Grove.gaps a b eq
    by_cases c : b ≤ a
    · rw [Fin.sub_val_of_le c] at *
      omega
    omega
  have := gap r s p p'
  have := gap r t q q'
  have := gap s t h h'
  have := gap s r p' p
  have := gap t r q' q
  have := gap t s h' h
  omega
set_option maxHeartbeats 1300000 in
lemma ShoreParts.twoBoth (s : ShoreParts G col i j S R A F k) (hi : k ≤ 7)
    (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (no : long G 4) (dark : ¬ Light G col X)
    (sx : S ⊆ Grove.inner G X)
    (ax : A ⊆ X) (fx : F ⊆ X)
    (xa : x ∈ A) : reach G R F x ≤ 2 := by
  by_contra! h
  have safe : Safe G := ⟨reg,forest_of_no_ring col (no univ)⟩
  have high : reach G R F x ≤ (nbr G X x).card := by
    refine le_trans ?_ (card_le_card (filter_subset_filter _ fx))
    rw [reach_sum, card_filter]
    refine sum_le_sum fun b m => ?_
    have := s.few _ m
    rw [s.asRoot xa,adj_comm]
    split_ifs <;> omega
  have top : (nbr G X x).card ≤ 3 :=
    (card_le_card (filter_subset_filter _ (subset_univ _))).trans_eq (Grove.degree reg _)
  have center : x ∈ Grove.inner G X := mem_filter.mpr ⟨ax xa,by omega⟩
  have outx : x ∉ S := fun u => disjoint_left.mp s.off u
    (mem_union_left _ (mem_union_right _ xa))
  let L := R.filter fun y => 0 < count2 G F y x
  have many : 2 < L.card := by
    apply h.trans_le
    unfold L;rw [reach,card_filter]
    exact sum_le_sum fun y _ => by have := safe.one F y x;split <;> omega
  obtain ⟨nz,f,img,cyc⟩ := s.cycle.ring
  have mem (a) : f a ∈ S := img ▸ mem_image_of_mem f (mem_univ _)
  have out (a) : f a ∉ Sᶜ := fun h => mem_compl.mp h (mem a)
  have root {y} (h : y ∈ L) : y ∈ roots G col i S := s.eq ▸ (mem_filter.mp h).1
  have source (y) (h : y ∈ L) : ∃ a, G.Adj (f a) y := by
    obtain ⟨_,_,u,m,e⟩ := root_mem (root h)
    rw [img] at m
    obtain ⟨a,_,rfl⟩ := mem_image.mp m
    exact ⟨a,e.symm⟩
  choose pos edge using source
  have route {y} (h : y ∈ L) : ∃ b ∈ F,
      [y,b,x] ∈ routes G Sᶜ 2 (f (pos y h)) y := by
    obtain ⟨b,t,l⟩ := cpos.mp (mem_filter.mp h).2
    obtain ⟨p,q,d⟩ := hop_pos.mp l
    have bf : b ∈ Sᶜ := mem_compl.mpr (fun z => disjoint_left.mp s.off z (mem_union_right _ t))
    exact ⟨b,t,prepend p bf (fun e => out _ (e ▸ bf))
      (prepend (j:=0) q.symm (mem_compl.mpr outx) d.symm (mem_singleton_self [x]))⟩
  have gap {y z} (m : y ∈ L) (l : z ∈ L) (ne : y ≠ z) :
      6 ≤ (pos z l - pos y m).val := by
    obtain ⟨u,uf,p⟩ := route m
    obtain ⟨v,vf,q⟩ := route l
    have a := edge y m
    have b := edge z l
    have ey := (root_mem (root m)).1
    have ez := (root_mem (root l)).1
    have diff : pos y m ≠ pos z l := by
      intro e
      rw [←e] at b
      exact ne (s.cycle.indep a b (fun h => ey (h.mp (mem _))) (fun h => ez (h.mp (mem _))))
    have free := fiveFree reg no dark sx center (roots_in reg sx (root m))
      (roots_in reg sx (root l)) (fx uf) (fx vf) (root_mem (root m)).2.1
      (root_mem (root l)).2.1 (by rw [s.right _ uf];exact s.other.symm)
      (by rw [s.right _ vf];exact s.other.symm)
    have lim := arcBound cyc diff out (mem_compl.mpr ey) (mem_compl.mpr ez)
      a b p q rfl (forest_of_no_ring (k:=5) col free)
      (fun r => by simp [mem r]) (by intro w t;simp at t ⊢;tauto)
      (by intro w t;simp at t ⊢;tauto)
    omega
  obtain ⟨r,m,t,l,w,o,p,q,d⟩ := two_lt_card.mp many
  exact threeBoth hi (gap m l p) (gap m o q) (gap l o d)
    (gap l m p.symm) (gap o m q.symm) (gap o l d.symm)
variable {B : Finset (Fin n)}
set_option maxHeartbeats 1300000 in
set_option maxHeartbeats 4000000 in
lemma smallCasesBoth {a b l m q t : ℕ}
    (small : a+b ≤ 14) (cheap : 3*(a+b) ≤ 2*(m+l)) (strict : 3*(a+b) < 2*(m+l) ∨ (0 < a+b ∧ a+b ≤ 8))
    (h : m+t ≤ b) (d : l ≤ 3*a) (r : l ≤ b+q+2*t)
    (cap : q+t ≤ b)
    (proj : 10*q+24*t ≤ a*a+5*a)
    (label : l+2*m ≤ 2*a+2*b+t) : False := by
  have u : a ≤ 7 := by omega
  interval_cases e : a <;> omega
set_option maxHeartbeats 1300000 in
theorem deepBoth (hi : k ≤ 7) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (no : long G 4) (dark : ¬ Light G col X)
    (anc : Anchored G S k) (sx : S ⊆ Grove.inner G X)
    (ne : i ≠ j) (sb : S ⊆ B)
    (rb : roots G col i S ⊆ B) (off : Disjoint B (roots G col j S))
    (bx : B ⊆ X) (price : boundary G B ≤ 3*k)
    (tiny : B.card ≤ 3*k+14) (sm : boundary G B = 3*k → B.card ≤ 3*k+8) :
    B.card = 3*k ∧ boundary G B = 3*k := by
  have spread (x) (h : x ∈ B) (out : x ∉ S) : (nbr G (roots G col i S) x).card ≤ 1 :=
    separate reg no (Subset.refl X) (fun W xw wx _ _ => (Subset.antisymm xw wx) ▸ dark)
      hi anc sx (bx h) out
  obtain ⟨R,A,F,h,size,cut,ab,fb⟩ := partitionPlus reg anc ne sb rb off spread
  have safe : Safe G := ⟨reg,forest_of_no_ring col (no univ)⟩
  have proj := safe.axis A F
  have label : (∑ x ∈ A, reach G R F x) ≤ 2*A.card := by
    rw [mul_comm]
    exact sum_le_card_nsmul _ _ _ (fun x xa => h.twoBoth hi reg no dark sx (ab.trans bx) (fb.trans bx) xa)
  have := h.rootLow reg
  obtain ⟨l,d,r,c⟩ := h.units reg
  by_contra! less
  exact smallCasesBoth (by omega) (by omega) (by omega) l d r c (by omega) (by omega)
end Mixed
end
noncomputable section
namespace Descent
open Finset SimpleGraph Classical Grove Alpine Canopy Ten Direct20
variable {n : ℕ} {G : SimpleGraph (Fin n)} {D B Y S T U X A V : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i j : Fin 2}
variable {k d : ℕ}
set_option maxHeartbeats 1300000 in
set_option maxHeartbeats 1500000 in
lemma inside (reg : ∀ x, (G.neighborSet x).ncard = 3) (s : X ⊆ D) :
    Grove.inner G X ⊆ Grove.inner G D := by
  intro v m
  obtain ⟨a,t⟩ := mem_filter.mp m
  exact mem_filter.mpr ⟨s a,le_antisymm (smallNbr reg D v)
    (t ▸ card_le_card (filter_subset_filter (fun y => G.Adj v y) s) : 3 ≤ (nbr G D v).card)⟩
set_option maxHeartbeats 1300000 in
set_option maxHeartbeats 1500000 in
lemma pack (reg : ∀ x, (G.neighborSet x).ncard = 3) (anc : Anchored G S k)
    (sx : S ⊆ Grove.inner G X) (r : roots G col i S ⊆ A) (off : Disjoint A S) :
    boundary G (A ∪ S) ≤ boundary G A ∧ cross G (A ∪ S) Xᶜ = cross G A Xᶜ := by
  constructor
  · have := anchorCut16 anc
    have := joinCut16 reg off
    have := rootCount col i reg anc
    have := (rootCut16 (col:=col) (i:=i) (S:=S) (G:=G) Subset.rfl).trans (crossSub G r Subset.rfl)
    omega
  have e : cross G S Xᶜ = 0 := by
    apply sum_eq_zero
    intro v m
    have := (mem_filter.mp (sx m)).2
    have := degreeSplit reg X v
    omega
  rw [splitLeft G _ off,e,add_zero]
set_option maxHeartbeats 1300000 in
set_option maxHeartbeats 1500000 in
lemma Base.large (b : Base G col D X) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (no : long G 4) (lo : 6 ≤ k) (hi : k ≤ 7)
    (anc : Anchored G S k) (sx : S ⊆ Grove.inner G D)
    (ne : i ≠ j) (sb : S ⊆ B)
    (rb : roots G col i S ⊆ B) (off : Disjoint B (roots G col j S))
    (bd : B ⊆ D) (price : boundary G B ≤ 3*k-3) (exit : cross G B Dᶜ ≤ 9) :
    80 ≤ B.card := by
  apply b.big.trans (b.least B _)
  have cut : boundary G B ≤ 18 := by omega
  by_cases sm : boundary G B ≤ 15
  · have sw : Tier.Swell G col D D := fun _ h u _ _ => (Subset.antisymm h u) ▸ b.dr
    have sz := (Mixed.fromSpread reg no lo hi anc ne sb rb off
      (fun x hx e => Mixed.separate reg no (Subset.refl D) sw hi anc sx (bd hx) e)).1 sm
    exact ⟨bd,cut,(Mixed.bigFloor sm).trans sz⟩
  have e : k = 7 := by omega
  subst k
  have := Mixed.narrowSeven reg no b.dr anc sx ne sb rb off bd cut
  exact qual bd cut ((show 47 ≤ 49 by decide).trans (Mixed.shortWithExits reg no b.dr bd cut exit (by omega)))
set_option maxHeartbeats 1300000 in
set_option maxHeartbeats 1500000 in
lemma Base.side (b : Base G col D X) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (no : long G 4) (lo : 6 ≤ k) (hi : k ≤ 7) (anc : Anchored G S k)
    (sx : S ⊆ Grove.inner G D) (ne : i ≠ j)
    (yd : Y ⊆ D) (price : boundary G Y ≤ 3*k-3) (off : Disjoint Y S)
    (ri : roots G col i S ⊆ Y) (rj : Disjoint Y (roots G col j S)) :
    Mixed.Q G D 18 Y := by
  have sub := sx.trans (filter_subset _ _)
  have cap := b.top.good.2.1
  have exit : cross G Y Dᶜ ≤ 9 := by
    by_contra! h
    have z := exits reg yd
    have low : boundary G (D \ Y) ≤ 3*k-3 := by omega
    have m := exits reg (show D \ Y ⊆ D from sdiff_subset)
    rw [show D \ (D \ Y) = Y by ext v;specialize @yd v;simp;tauto] at m
    have e := b.large reg no lo hi anc sx ne.symm
      (show S ⊆ D \ Y from fun _ h => mem_sdiff.mpr ⟨sub h,disjoint_left.mp off.symm h⟩)
      (fun _ h => mem_sdiff.mpr ⟨roots_in reg sx h,disjoint_left.mp rj.symm h⟩)
      (disjoint_left.mpr fun _ l h => (mem_sdiff.mp l).2 (ri h)) sdiff_subset low (by omega)
    have := (Tier.lowerTop reg b.top (show boundary G (D \ Y) ≤ 18 by omega) (Z:=D \ Y)
      ⟨sdiff_subset,le_rfl,(qual (D:=D) sdiff_subset (by omega) (by omega)).2.2⟩).good.2.1
    omega
  obtain ⟨a,c⟩ := pack reg anc sx ri off
  have z := b.large reg no lo hi anc sx ne subset_union_right (ri.trans subset_union_left)
    (disjoint_left.mpr fun _ h m => (mem_union.mp h).elim
      (fun l => disjoint_left.mp rj l m) (root_mem m).1)
    (union_subset yd sub) (by omega) (by omega)
  have := card_union_le Y S
  have := anc.size
  exact qual yd (by omega) (by omega)
end Descent
end

-- Shell
noncomputable section
namespace Descent
open Finset SimpleGraph Classical Grove Alpine Canopy Ten Direct20
variable {n : ℕ} {G : SimpleGraph (Fin n)} {D B Y S T U X A V : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i j : Fin 2}
variable {k d : ℕ}
set_option maxHeartbeats 1500000 in
lemma Base.reject (b : Base G col D X) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (no : long G 4) (lo : 6 ≤ k) (hi : k ≤ 7) (anc : Anchored G S k)
    (sx : S ⊆ Grove.inner G X)
    (p : Pair G col S T U k d) (cost : d < k) : False := by
  obtain ⟨T,U,p,g⟩ := Mixed.orient b.top.linked b.x.1 sx p
  obtain ⟨i,j,ne,r,t⟩ := p.shores
  let Y := D ∩ T
  have sub := sx.trans (filter_subset _ _)
  have sd := sx.trans (inside reg b.x.1)
  have ri : roots G col i S ⊆ Y := subset_inter (roots_in reg sd) r.contains
  have rj : Disjoint Y (roots G col j S) := disjoint_left.mpr fun _ h m =>
    disjoint_left.mp p.dis (mem_inter.mp h).2 (t.contains m)
  have price : boundary G Y ≤ 3*k-3 := by
    have := r.edge
    have := cutSubmod reg D T
    unfold Y;omega
  have off : Disjoint Y S := r.off.mono_left inter_subset_right
  have y : Mixed.Q G D 18 Y := b.side reg no lo hi anc sd ne inter_subset_left price off ri rj
  have xi : roots G col i S ⊆ X ∩ Y := subset_inter (roots_in reg sx) ri
  have xj : roots G col j S ⊆ X \ Y := fun _ h => mem_sdiff.mpr
    ⟨roots_in reg sx h,disjoint_left.mp rj.symm h⟩
  have su : S ⊆ X \ Y := fun _ h => mem_sdiff.mpr ⟨sub h,disjoint_left.mp off.symm h⟩
  have oc : Disjoint (X \ Y) (roots G col i S) :=
    disjoint_left.mpr fun _ h m => (mem_sdiff.mp h).2 (ri m)
  have low : 3*k ≤ (X \ Y).card := by
    have w := card_le_card (union_subset su xj)
    rw [card_union_of_disjoint (disjoint_left.mpr fun _ h m => (root_mem m).1 h),anc.size,t.number] at w
    omega
  have wide (sm : (X \ Y).card ≤ 46) : 19 ≤ boundary G (X ∩ Y) := by
    have dis := off.mono_left (inter_subset_right (s₁:=X))
    have z := (pack reg anc sx xi dis).1
    have := card_sdiff_add_card_inter X Y
    have := card_union_of_disjoint dis
    have := anc.size
    have := b.big
    have gt : (X ∩ Y ∪ S).card < X.card := by omega
    by_contra! h
    have low2 : 47 ≤ (X ∩ Y ∪ S).card := by
      by_contra! l2
      have u : (X \ Y).card = 46 := by omega
      have e : k = 6 := by omega
      have w := Fourteen.posi reg X Y
      have := b.x.2.1
      have := b.least Y y
      have := card_sdiff_add_card_inter Y X
      rw [inter_comm Y X] at this
      have a : boundary G (X \ Y) ≤ 15 := by
        by_contra! l
        have v : boundary G (Y \ X) ≤ 17 := by omega
        have vc := cap reg v (fun h => b.meet (Y:=Y \ X) reg ⟨sdiff_subset.trans y.1,v.trans (by decide),h⟩
          (disjoint_left.mpr fun _ r t => (mem_sdiff.mp t).2 r))
        omega
      have x0 : Mixed.Q G D 18 (X \ Y) :=
        ⟨sdiff_subset.trans b.x.1,by omega,(Mixed.bigFloor a).trans (by omega)⟩
      have := b.least _ x0
      omega
    have := b.grow (Y:=(X ∩ Y) ∪ S) (union_subset inter_subset_left sub) gt low2
    omega
  have deep (c : boundary G (X \ Y) ≤ 3*k-3) (e : cross G (X \ Y) Xᶜ ≤ 9) :
      47 ≤ (X \ Y).card := by
    have := b.large reg no lo hi anc sd ne.symm su xj oc (sdiff_subset.trans b.x.1)
      c ((crossSub G Subset.rfl (compl_le_compl b.x.1)).trans e)
    omega
  obtain ⟨sm,_,sm2,sm3,c⟩ := b.transfer (Y:=Y) reg no y lo hi price low wide deep
  let H := X ∩ U
  have eq : X \ Y = H ∪ S := by
    rw [show X \ Y = X \ T by ext v;have := @b.x.1 v; simp [Y];tauto]
    exact p.remaining sub
  have dis : Disjoint H S := t.off.mono_left inter_subset_right
  have hsub : H ⊆ X \ Y := eq.symm ▸ (subset_union_left : H ⊆ H ∪ S)
  have ex := (pack (A:=H) reg anc sx (subset_inter (roots_in reg sx) t.contains) dis).2
  rw [← eq] at ex
  have bound : boundary G H ≤ boundary G (X \ Y) := by
    have e := joinCut16 reg dis
    rw [← eq] at e
    have a := anchorCut16 anc
    have io : Disjoint (roots G col i S) H := disjoint_left.mpr fun _ m l =>
      disjoint_left.mp p.dis (r.contains m) (mem_inter.mp l).2
    have m : roots G col i S ∪ H ⊆ Sᶜ := union_subset
      (fun _ m => mem_compl.mpr (root_mem m).1) (fun _ m => mem_compl.mpr (disjoint_left.mp dis m))
    have u := crossSub G m (Subset.refl S)
    rw [splitLeft G S io,swapCross G Sᶜ S,←outsideEdges] at u
    have := rootCut16 (col:=col) (i:=i) (S:=S) (G:=G) Subset.rfl
    have := r.number
    omega
  have peel := Mixed.strictPeel (Y:=H) (X:=X) reg
    (fun Z z => b.peel reg sdiff_subset (by omega : (X \ Y).card ≤ 33) Z (z.trans hsub))
  have sz := card_union_of_disjoint dis
  rw [← eq,anc.size] at sz

  have lt : Y.card < D.card := by
    have := card_le_card (sdiff_subset_sdiff b.x.1 (Subset.refl Y))
    have := card_sdiff_add_card_eq_card y.1
    omega
  have large := b.big.trans (b.least Y y)
  have more := ExteriorFinal.trim (X:=X) (Y:=Y) reg b.top
    (fun B s sz c => b.least B (qual s c sz)) y.1 lt (k:=21-3*k) (by omega) (by omega)
  have ab := card_sdiff_add_card_inter X Y
  have ba := card_sdiff_add_card_inter Y X
  rw [inter_comm Y X] at ba
  have cheap : boundary G (X \ Y) ≤ 3*k := by
    by_contra! h
    have := Fourteen.posi reg X Y
    have := b.x.2.1
    have v : boundary G (Y \ X) ≤ 14 := by omega
    have notfit : ¬ Mixed.fits G (Y \ X) := fun h =>
      b.meet (Y:=Y \ X) reg ⟨sdiff_subset.trans y.1,v.trans (by decide),h⟩
        (disjoint_left.mpr fun _ l r => (mem_sdiff.mp r).2 l)
    have := ((Mixed.density_of_paths col reg no (Mixed.paths_valid col reg no)).few _ notfit).2.2.2 v
    omega
  obtain ⟨len,pr⟩ := Mixed.deepBoth (B:=X \ Y) hi reg no (shrink b.dr b.x.1) anc sx
    ne.symm su xj oc sdiff_subset cheap (by omega) (by omega)
  have em : cross G (X \ Y) Xᶜ ≤ k := by omega
  have c1 := Fourteen.posi reg X Y
  have co := b.x.2.1
  have vd : Y \ X ⊆ D := sdiff_subset.trans y.1
  have m : (Y \ X).card ≤ 35 := by
    have v : boundary G (Y \ X) ≤ 15 := by omega
    have notfit : ¬ Mixed.fits G (Y \ X) := fun h =>
      b.meet (Y:=Y \ X) reg ⟨vd,v.trans (by decide),h⟩
        (disjoint_left.mpr fun _ l r => (mem_sdiff.mp r).2 l)
    have := Fourteen.parity reg (Y \ X)
    unfold Mixed.fits Mixed.floorSize at notfit
    split_ifs at notfit <;> omega
  have c2 := exits reg (show X \ Y ⊆ X from sdiff_subset)
  have c3 := exits reg (show Y \ X ⊆ Y from sdiff_subset)
  rw [show X \ (X \ Y) = X ∩ Y by ext;simp] at c2
  rw [show Y \ (Y \ X) = X ∩ Y by ext;simp;tauto] at c3
  have cmp := crossSub G (Subset.refl (Y \ X)) (compl_le_compl y.1)
  exact forbid col reg no (Y \ X) D vd (fun C s a h => b.dr ⟨C,a,s.trans vd,h⟩)
    (by omega) (by omega) (by omega) m
set_option maxHeartbeats 1500000 in
theorem mustLight [NeZero n] (col : G.Coloring (Fin 2)) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (no : long G 4) (bad : ¬ SplitFactor G) (top : Mixed.Top G D 18) : Mixed.Light G col D := by
  by_contra dr
  obtain ⟨X,x,l⟩ := Mixed.leastQ top.good
  have dx := shrink dr x.1
  have b : Base G col D X := ⟨top,dr,x,l,leastOrder col reg no bad top dx x l⟩
  have cl : Mixed.Clear G X := by
    apply Mixed.clearOf col reg no bad dx
    intro k d S T U a c anc ss p
    obtain ⟨i,j,_,r,_⟩ := p.shores
    exact False.elim (b.reject reg no a c anc ss p r.surplus.2)
  obtain ⟨S,T,U,d,sx,anc,p,c⟩ := cycle80 col reg bad b.big x.2.1 cl no
  exact False.elim (b.reject reg no (by decide) le_rfl anc sx p (by omega))
set_option maxHeartbeats 1500000 in
theorem shell [NeZero n] (col : G.Coloring (Fin 2)) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (no : long G 4) (bad : ¬ SplitFactor G) (top : Mixed.Top G D 18) :
    boundary G D ≤ 10 ∧ ∃ Y, Mixed.Q G D 12 Y ∧ 13 ≤ (D \ Y).card ∧
      13 ≤ boundary G (D \ Y) ∧ boundary G D + 2 ≤ boundary G Y := by
  have touch := (Mixed.initial15 col reg no bad top (by decide)
    (Mixed.density_of_paths col reg no (Mixed.paths_valid col reg no))).2
  obtain ⟨Y,y,s,u⟩ := Mixed.largeCross col reg no bad top (Subset.refl D)
    (mustLight col reg no bad top)
    (fun J K j k => touch J K (Mixed.upgrade j (by decide)) (Mixed.upgrade k (by decide)))
  have neq : Y ≠ D := fun e => by simp [e] at s
  have c := y.2.1
  have v := beyond reg top (B:=Y) ⟨y.1,by omega,y.2.2⟩ neq
  exact ⟨by omega,Y,y,s,u,by omega⟩
end Descent
end

-- ParentCore
noncomputable section
namespace Descent
open Finset SimpleGraph Classical Grove Alpine Canopy Ten Direct20
variable {n : ℕ} {G : SimpleGraph (Fin n)} {A D X B S : Finset (Fin n)}
structure Survivor (G : SimpleGraph (Fin n)) (col : G.Coloring (Fin 2))
    (D X : Finset (Fin n)) : Prop where
  core : LocalMinimum.Core G col D X
  lo : 6 ≤ boundary G D
  hi : boundary G D ≤ 10
end Descent
end

-- WInside
noncomputable section
namespace ExteriorFinal
open Finset SimpleGraph Classical Grove Alpine Canopy Ten Direct20
variable {n : ℕ} {G : SimpleGraph (Fin n)} {D B Y S T U X A V Z W : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i j : Fin 2}
structure Small (G : SimpleGraph (Fin n)) (col : G.Coloring (Fin 2)) (D W : Finset (Fin n)) : Prop where
  start : Tier.Start G col D 18
  q : Mixed.Q G D 12 W
  least : Mixed.regionMin G D 12 W.card
  near : ∀ B, Tier.Q G D 18 B → W.card ≤ B.card + 14
  dr : ¬ Mixed.Light G col W
  free : Mixed.Clear G W
  base : 6 ≤ boundary G D
set_option maxHeartbeats 1500000 in
lemma stripCost34 (col : G.Coloring (Fin 2)) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (free : Mixed.Clear G W) (sub : A ⊆ W)
    (cut : boundary G A ≤ 24) (ex : cross G A Wᶜ ≤ 8)
    (sm : A.card ≤ 145) :
    A.card ≤ 63 := by
  obtain ⟨B,inside,sz,l,c⟩ := Mixed.stripExits reg sub
  have clean : ∀ m ≤ 2*6, ¬ ringIn G B m := fun m h r => free m h (ring_mono inside r)
  have impossible {b} (u : boundary G B ≤ b) (test : Fourteen.rulesOut 6 B.card b) : False := by
    apply test.2.not_ge
    apply moore col reg (Nat.zero_lt_of_lt test.1) test.1 _ clean
    rw [mul_comm B.card b]
    exact Nat.mul_le_mul_right _ u
  have test : ∀ t : Fin 146, 56 ≤ t.val → Fourteen.rulesOut 6 t.val 32 := by decide +kernel
  by_contra! h
  exact impossible (by omega) (test ⟨B.card,by omega⟩ (by simp;omega))
set_option maxHeartbeats 1500000 in
lemma Small.cut (r : Small G col D W) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (no : long G 4) (bad : ¬ SplitFactor G) (ad : A ⊆ D) (ac : boundary G A ≤ 18)
    (sm : A.card ≤ 145) (anc : Anchored G S 7)
    (sx : S ⊆ Grove.inner G W) (ne : i ≠ j) (sa : S ⊆ A)
    (ra : roots G col i S ⊆ A) (off : Disjoint A (roots G col j S)) :
    19 ≤ boundary G (W ∩ A) ∧ boundary G (W ∩ A) ≤ 24 ∧
    21 ≤ (W ∩ A).card ∧ (boundary G (W ∩ A) ≤ 20 → 36 ≤ (W ∩ A).card) ∧
    A.card ≤ 74 ∧ cross G A (W ∪ A)ᶜ ≤ 5 := by
  have big := r.start.long12 _ r.q
  have wc := r.q.2.1
  have wd := r.q.1
  have q := cutSubmod reg W A
  have p := Fourteen.posi reg W A
  have mi : (W ∩ A).card ≤ A.card := card_le_card inter_subset_right
  have l := card_sdiff_add_card_inter A W
  rw [inter_comm A W] at l
  have a := card_sdiff_add_card_inter W A
  have e : 13 ≤ boundary G (W \ A) := by
    by_contra! h
    have := r.least (W \ A) ⟨sdiff_subset.trans wd,by omega,by
      unfold Mixed.fits;rw [Mixed.smallFloor (by omega : boundary G (W \ A) ≤ 12)];omega⟩
    have : (W ∩ A).Nonempty := by
      obtain ⟨v,m⟩ := card_pos.mp (show 0 < S.card by rw [anc.size];decide)
      exact ⟨v,mem_inter.mpr ⟨(mem_filter.mp (sx m)).1,sa m⟩⟩
    have := card_pos.mpr this
    omega
  have edge := exits reg (show W ∩ A ⊆ W from inter_subset_left)
  rw [show W \ (W ∩ A) = W \ A by ext;simp] at edge
  have si : S ⊆ W ∩ A := subset_inter (sx.trans (filter_subset _ _)) sa
  have ri : roots G col i S ⊆ W ∩ A := subset_inter (roots_in reg sx) ra
  have oi := off.mono_left (inter_subset_right (s₁:=W))
  have hs := card_le_card (union_subset si ri)
  rw [card_union_of_disjoint (disjoint_left.mpr fun _ h m => (root_mem m).1 h),anc.size,rootCount col i reg anc] at hs
  have hi : 19 ≤ boundary G (W ∩ A) := by
    by_contra! h
    have := Mixed.deepStrong col reg no r.dr r.free anc sx ne si ri oi inter_subset_left
      (by omega) (by omega)
    omega
  have high : 19 ≤ boundary G (W \ A) := by
    by_contra! low
    have sb := sx.trans (filter_subset _ _)
    have dis : Disjoint (W \ A) S := disjoint_left.mpr fun _ m h => (mem_sdiff.mp m).2 (sa h)
    have rr : roots G col j S ⊆ W \ A := fun _ h => mem_sdiff.mpr
      ⟨roots_in reg sx h,disjoint_left.mp off.symm h⟩
    have oo : Disjoint ((W \ A) ∪ S) (roots G col i S) :=
      disjoint_left.mpr fun _ m h => (mem_union.mp m).elim
        (fun v => (mem_sdiff.mp v).2 (ra h)) (root_mem h).1
    have price : boundary G ((W \ A) ∪ S) ≤ 18 := by
      have := joinCut16 reg dis
      have := anchorCut16 anc
      have := rootCount col j reg anc
      have := (rootCut16 (col:=col) (i:=j) (S:=S) (G:=G) Subset.rfl).trans (crossSub G rr Subset.rfl)
      omega
    have ex : cross G ((W \ A) ∪ S) Wᶜ ≤ 9 := by
      have z := exits reg (show W \ A ⊆ W from sdiff_subset)
      rw [show W \ (W \ A) = W ∩ A by ext;simp] at z
      have zero : cross G S Wᶜ = 0 := by
        apply sum_eq_zero
        intro v m
        have := (mem_filter.mp (sx m)).2
        have := degreeSplit reg W v
        omega
      rw [splitLeft G _ dis,zero]
      omega
    have n := Mixed.deepStrong col reg no r.dr r.free anc sx ne.symm subset_union_right
      (rr.trans subset_union_left) oo (union_subset sdiff_subset sb) price ex
    rw [card_union_of_disjoint dis,anc.size] at n
    have := r.near (W \ A) ⟨sdiff_subset.trans wd,by omega,by
      unfold Tier.fits Tier.floorSize;split_ifs <;> omega⟩
    omega
  have asmall : (A \ W).card ≤ 11 := by
    by_contra! h
    have den := Mixed.density_of_paths col reg no (Mixed.paths_valid col reg no)
    have touch := (Mixed.initial15 col reg no bad r.start.top (by decide) den).2
    have nt : ¬ Mixed.fits G (A \ W) := fun f =>
      touch _ _ ⟨sdiff_subset.trans ad,by omega,f⟩ (Mixed.upgrade r.q (by decide))
        (disjoint_left.mpr fun _ m => (mem_sdiff.mp m).2)
    have := (den.few _ nt).1 (by omega)
    omega
  have rate : boundary G (W ∩ A) ≤ 24 := by
    have bx : W.card ≤ (W ∪ A).card := card_le_card subset_union_left
    have t : Mixed.Q G D 18 (W ∪ A) := by
      refine ⟨union_subset wd ad,by omega,?_⟩
      unfold Mixed.fits Mixed.floorSize
      split_ifs <;> omega
    have := (Tier.lowerTop reg r.start.top t.2.1 (Z:=W ∪ A) ⟨t.1,le_rfl,t.2.2⟩).good.2.1
    have := r.base
    omega
  have h := stripCost34 col reg r.free (show W ∩ A ⊆ W from inter_subset_left) rate (by omega) (by omega)
  have ex := exits reg (show A ⊆ W ∪ A from subset_union_right)
  rw [show (W ∪ A) \ A = W \ A by ext;simp;tauto] at ex
  exact ⟨hi,rate,by omega,fun c => Mixed.deepSeven reg no r.dr anc sx ne si ri oi inter_subset_left c,
    by omega,by omega⟩
end ExteriorFinal
end

-- WDark
noncomputable section
namespace ExteriorFinal
open Finset SimpleGraph Classical Grove Alpine Canopy Ten Direct20
variable {n : ℕ} {G : SimpleGraph (Fin n)} {D B Y S T U X A V Z W : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i j : Fin 2}
set_option maxHeartbeats 1500000 in
lemma Small.tiny (r : Small G col D W) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (no : long G 4) (bad : ¬ SplitFactor G)
    (vd : V ⊆ D) (dj : Disjoint V W) (price : boundary G V ≤ 10) :
    V.card ≤ 10 ∧ (boundary G V ≤ 8 → V.card ≤ 6) := by
  have den := Mixed.density_of_paths col reg no (Mixed.paths_valid col reg no)
  have meet := (Mixed.initial15 col reg no bad r.start.top (by decide) den).2
  have nt : ¬ Mixed.fits G V := fun f =>
    meet _ _ ⟨vd,by omega,f⟩ (Mixed.upgrade r.q (by decide)) dj
  have u := (den.few _ nt).1 (by omega)
  have := (gap col reg no (by omega : boundary G V ≤ 12) (by omega)).2.2
  have low : V.card ≤ 10 := by omega
  refine ⟨low,fun h => ?_⟩
  by_contra! h'
  have small : V.card ≤ 9 := by omega
  have f : V.card + 2 ≤ boundary G V := by
    apply forest_cut reg (by omega) (by omega)
    intro B sub _
    have := card_le_card sub
    by_contra clash
    obtain ⟨m,le,⟨j,eq⟩,ring⟩ := Grove.cycle col clash
    exact no B m (by omega) ring
  omega
set_option maxHeartbeats 1500000 in
lemma Small.block (r : Small G col D W) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (no : long G 4) (bad : ¬ SplitFactor G)
    (z : Mixed.Q G D 12 Z) (anc : Anchored G S 5)
    (sx : S ⊆ X) (rx : 3 ≤ (roots G col i S ∩ X).card)
    (off : Disjoint Z S) (avoid : Disjoint Z (roots G col i S)) (xd : X ⊆ D) :
    13 ≤ boundary G (X \ Z) := by
  by_contra! h
  have sub : S ⊆ X \ Z := fun _ m => mem_sdiff.mpr ⟨sx m,disjoint_left.mp off.symm m⟩
  have roots : roots G col i S ∩ X ⊆ X \ Z := fun _ m =>
    mem_sdiff.mpr ⟨(mem_inter.mp m).2,disjoint_left.mp avoid.symm (mem_inter.mp m).1⟩
  have meet := (Mixed.initial15 col reg no bad r.start.top (by decide)
    (Mixed.density_of_paths col reg no (Mixed.paths_valid col reg no))).2
  apply Ten.leaves reg no anc sub roots inter_subset_left rx _ (by omega)
  by_contra! l
  exact meet _ _ (Mixed.upgrade (p:=15) (X:=X \ Z) ⟨sdiff_subset.trans xd,by omega,by
    unfold Mixed.fits;rw [Mixed.smallFloor (by omega : boundary G (X \ Z) ≤ 12)];omega⟩ (by decide))
    (Mixed.upgrade z (by decide)) (disjoint_left.mpr fun _ m => (mem_sdiff.mp m).2)
set_option maxHeartbeats 1500000 in
lemma Small.swell (r : Small G col D W) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (no : long G 4) (bad : ¬ SplitFactor G) (ad : A ⊆ D) (ac : boundary G A ≤ 18)
    (sm : A.card ≤ 145) (anc : Anchored G S 7)
    (sx : S ⊆ Grove.inner G W) (ne : i ≠ j) (sa : S ⊆ A)
    (ra : roots G col i S ⊆ A) (off : Disjoint A (roots G col j S))
    (ax : A ⊆ X) (xl : X ⊆ W ∪ A) (cheap : boundary G X ≤ 19)
    (size : X.card ≤ 56 ∨ X.card ≤ 111 ∧ boundary G X ≤ 18) :
    ¬ Mixed.Light G col X := by
  obtain ⟨lower,_,num,grow,_,_⟩ := r.cut reg no bad ad ac sm anc sx ne sa ra off
  have wl := union_subset r.q.1 ad
  have xd := xl.trans wl
  rintro ⟨C,c,cx,many⟩
  obtain ⟨Z,z,avoid,t,w⟩ := witness reg no bad r.start.top c (cx.trans xd)
    (fun k => (many k).trans (card_le_card (inter_subset_inter Subset.rfl xd)))
  have cap := r.block reg no bad z c cx (many t) avoid w xd
  have ext := r.block reg no bad z c (cx.trans xl)
    ((many t).trans (card_le_card (inter_subset_inter Subset.rfl xl))) avoid w wl
  have wc := r.q.2.1
  have zc := z.2.1
  have zn := r.start.long12 _ z
  have p := Fourteen.posi reg X Z
  have k := card_sdiff_add_card_inter Z X
  have h := card_le_card (inter_subset_right (s₁:=Z) (s₂:=X))
  have b : Tier.Q G D 18 (Z \ X) := by
    refine ⟨sdiff_subset.trans z.1,by omega,?_⟩
    unfold Tier.fits Tier.floorSize
    split_ifs <;> omega
  have bn := r.near _ b
  have q := cutSubmod reg W A
  have y := Fourteen.posi reg (W ∪ A) Z
  obtain ⟨v,vv⟩ := r.tiny reg no bad (V:=Z \ (W ∪ A)) (sdiff_subset.trans z.1)
    (disjoint_left.mpr fun _ m l => (mem_sdiff.mp m).2 (mem_union_left _ l)) (by omega)
  have contain : Z \ X ⊆ (W \ A) ∪ (Z \ (W ∪ A)) := by
    intro m h
    obtain ⟨mz,mx⟩ := mem_sdiff.mp h
    have ma : m ∉ A := fun u => mx (ax u)
    simp only [mem_union,mem_sdiff]
    tauto
  have len := (card_le_card contain).trans (card_union_le _ _)
  have wlen := card_sdiff_add_card_inter W A
  omega
end ExteriorFinal
end

-- WArc
noncomputable section
namespace ExteriorFinal
open Finset SimpleGraph Classical Grove Alpine Canopy Ten Direct20
variable {n : ℕ} {G : SimpleGraph (Fin n)} {D B Y S T U X A V Z W : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i j : Fin 2}
variable {x y u v z w : Fin n} {a b : Fin 14} {f : Fin 14 ↪ Fin n}
def SwellOne (G : SimpleGraph (Fin n)) (col : G.Coloring (Fin 2)) (A W : Finset (Fin n)) :=
  ∀ x ∈ W, (∃ z ∈ A, G.Adj z x) → ¬ Mixed.Light G col (insert x A)
end ExteriorFinal
end

-- WRange
noncomputable section
namespace ExteriorFinal
open Finset SimpleGraph Classical Grove Alpine Canopy Ten Direct20
variable {n : ℕ} {G : SimpleGraph (Fin n)} {D B Y S T U X A V Z W : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i j : Fin 2}
set_option maxHeartbeats 1500000 in
lemma smallDark (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (no : long G 4) (dark : ¬ Mixed.Light G col A)
    (price : boundary G A ≤ 18) (sm : A.card ≤ 74) : A.card ≤ 46 := by
  by_contra! less
  obtain ⟨B,m,minimal⟩ := exists_min_image
    (A.powerset.filter fun B => boundary G B + A.card ≤ boundary G A + B.card)
    card ⟨A,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,le_rfl⟩⟩
  obtain ⟨u,h⟩ := mem_filter.mp m
  have ba := mem_powerset.mp u
  have small := card_le_card ba
  have deg : ∀ v ∈ B, 2 ≤ (nbr G B v).card := by
    intro v vm
    by_contra! thin
    have q := singleton_subset_iff.mpr vm
    have g := splitCut reg q
    have y : boundary G {v} = 3 := by
      have u := boundary_eq reg {v}
      have empty : nbr G {v} v = ∅ := by ext w; simp [nbr]; rintro rfl; simp
      simpa [darts,empty] using u
    have edge : cross G {v} (B \ {v}) ≤ (nbr G B v).card := by
      simp only [cross,sum_singleton]
      exact card_le_card (filter_subset_filter _ sdiff_subset)
    have w := card_sdiff_add_card_eq_card q
    rw [card_singleton] at w
    have := minimal (B \ {v}) (mem_filter.mpr
      ⟨mem_powerset.mpr (sdiff_subset.trans ba),by omega⟩)
    omega
  have dd : ¬ Mixed.Light G col B := by
    rintro ⟨C,c,cb,roots⟩
    exact dark ⟨C,c,cb.trans ba,fun i =>
      (roots i).trans (card_le_card (inter_subset_inter Subset.rfl ba))⟩
  have t := (Mixed.paths_valid col reg no B deg).2 dd
  have chk : ∀ t : Fin 75, 29 ≤ t.val → 5*t.val*t.val+
      1026*min 18 (t.val-29) <630*t.val :=by decide +kernel
  have f := chk ⟨B.card,by omega⟩ (by simp;omega)
  simp only at f
  omega
set_option maxHeartbeats 1500000 in
lemma Small.range (r : Small G col D W) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (no : long G 4) (bad : ¬ SplitFactor G) (ad : A ⊆ D) (ac : boundary G A ≤ 18)
    (sm : A.card ≤ 145) (anc : Anchored G S 7)
    (sx : S ⊆ Grove.inner G W) (ne : i ≠ j) (sa : S ⊆ A)
    (ra : roots G col i S ⊆ A) (off : Disjoint A (roots G col j S))
    (sw : Tier.Swell G col D W) :
    A.card ≤ 46 ∧ (¬ Mixed.Light G col A) ∧ SwellOne G col A W ∧
      cross G A (W ∪ A)ᶜ ≤ 5 := by
  obtain ⟨_,_,_,_,lim,ex⟩ := r.cut reg no bad ad ac sm anc sx ne sa ra off
  have dark := r.swell reg no bad ad ac sm anc sx ne sa ra off (X:=A)
    Subset.rfl subset_union_right (by omega) (.inr ⟨by omega,ac⟩)
  have size := smallDark reg no dark ac lim
  have one : SwellOne G col A W := by
    rintro x xw ⟨y,ya,yx⟩
    by_cases h : x ∈ A
    · rwa [insert_eq_of_mem h]
    have low : 1 ≤ cross G {x} A := by
      rw [cross,sum_singleton]
      exact card_pos.mpr ⟨y,mem_filter.mpr ⟨ya,yx.symm⟩⟩
    have join := joinCut16 reg (disjoint_singleton_left.mpr h)
    rw [singleton_union] at join
    have c := boundary_eq reg {x}
    rw [card_singleton] at c
    have := card_insert_of_notMem h
    exact r.swell reg no bad ad ac sm anc sx ne sa ra off (subset_insert _ _)
      (insert_subset (mem_union_left _ xw) subset_union_right) (by omega) (.inl (by omega))
  exact ⟨size,dark,one,ex⟩
end ExteriorFinal
end

-- WAttach
noncomputable section
namespace ShortW
open Finset SimpleGraph Classical Grove Alpine Canopy Ten Direct20
variable {n : ℕ} {G : SimpleGraph (Fin n)} {D B Y S T U X A V Z : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i j : Fin 2}
set_option maxHeartbeats 2500000 in
lemma addOne (reg : ∀ x, (G.neighborSet x).ncard = 3) {x y : Fin n}
    (m : y ∈ X) (a : G.Adj x y) : boundary G (insert x X) ≤ boundary G X + 1 := by
  by_cases h : x ∈ X
  · rw [insert_eq_of_mem h];omega
  have low : 1 ≤ cross G {x} X := by
    rw [cross,sum_singleton]
    exact card_pos.mpr ⟨y,mem_filter.mpr ⟨m,a⟩⟩
  have join := joinCut16 reg (disjoint_singleton_left.mpr h)
  rw [singleton_union] at join
  have c := boundary_eq reg {x}
  rw [card_singleton] at c
  omega
set_option maxHeartbeats 2500000 in
lemma addTwo (reg : ∀ x, (G.neighborSet x).ncard = 3) {x y z : Fin n}
    (h : x ∉ X) (m : y ∈ X) (l : z ∈ X) (a : G.Adj x y)
    (b : G.Adj x z) (ne : y ≠ z) :
    boundary G (insert x X) + 1 ≤ boundary G X := by
  have low : 2 ≤ cross G {x} X := by
    rw [cross,sum_singleton]
    have sub : ({y,z} : Finset (Fin n)) ⊆ nbr G X x :=
      insert_subset (mem_filter.mpr ⟨m,a⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨l,b⟩))
    simpa [ne] using card_le_card sub
  have join := joinCut16 reg (disjoint_singleton_left.mpr h)
  rw [singleton_union] at join
  have c := boundary_eq reg {x}
  rw [card_singleton] at c
  omega
set_option maxHeartbeats 2500000 in
lemma chain (reg : ∀ x, (G.neighborSet x).ncard = 3)
    {r q a b c d e u v w y z l : Fin n}
    (nd : [r,q,a,b,c,d,e].Nodup) (off : ∀ x ∈ [r,q,a,b,c,d,e], x ∉ Y)
    (sub : ∀ x ∈ [r,q,a,b,c,d,e], x ∈ D)
    (yd : Y ⊆ D)
    (um : u ∈ Y) (vm : v ∈ Y) (wm : w ∈ Y)
    (ym : y ∈ Y) (zm : z ∈ Y) (lm : l ∈ Y) (uv : u ≠ v)
    (ru : G.Adj r u) (rv : G.Adj r v) (qw : G.Adj q w)
    (br : G.Adj b r) (dq : G.Adj d q) (ab : G.Adj a b) (bc : G.Adj b c)
    (cd : G.Adj c d) (de : G.Adj d e) (ay : G.Adj a y) (cz : G.Adj c z) (el : G.Adj e l) :
    ∃ B ⊆ D, Y.card ≤ B.card ∧ B.card ≤ Y.card+7 ∧ boundary G B+3 ≤ boundary G Y := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at off sub
  obtain ⟨ro,qo,ao,bo,co,do',eo⟩ := off
  obtain ⟨rd,qd,ad,bd,cd',dd,ed⟩ := sub
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil] at nd
  let L := insert r Y
  let M := insert b L
  let N := insert a M
  let O := insert c N
  let P := insert d O
  let Q := insert e P
  let B := insert q Q
  have h1 := addTwo reg ro um vm ru rv uv
  have h2 := addOne reg (X:=L) (mem_insert_self _ _) br
  have h3 := addTwo reg (X:=M) (x:=a) (by simp [M,L];tauto)
    (mem_insert_self _ _) (by simp [M,L,ym]) ab ay (fun h => bo (h.symm ▸ ym))
  have h4 := addTwo reg (X:=N) (x:=c) (by simp [N,M,L];tauto)
    (by simp [N,M]) (by simp [N,M,L,zm]) bc.symm cz (fun h => bo (h.symm ▸ zm))
  have h5 := addOne reg (X:=O) (mem_insert_self _ _) cd.symm
  have h6 := addTwo reg (X:=P) (x:=e) (by simp [P,O,N,M,L];tauto)
    (mem_insert_self _ _) (by simp [P,O,N,M,L,lm]) de.symm el (fun h => do' (h.symm ▸ lm))
  have h7 := addTwo reg (X:=Q) (x:=q) (by simp [Q,P,O,N,M,L];tauto)
    (by simp [Q,P]) (by simp [Q,P,O,N,M,L,wm]) dq.symm qw (fun h => do' (h.symm ▸ wm))
  refine ⟨B,insert_subset qd (insert_subset ed (insert_subset dd (insert_subset cd'
    (insert_subset ad (insert_subset bd (insert_subset rd yd)))))),card_le_card ?_,?_,?_⟩
  · intro x m;simp [B,Q,P,O,N,M,L,m]
  · have := card_insert_le r Y
    have := card_insert_le b L
    have := card_insert_le a M
    have := card_insert_le c N
    have := card_insert_le d O
    have := card_insert_le e P
    have := card_insert_le q Q
    simp only [B,Q,P,O,N,M,L] at *
    omega
  simp only [B,Q,P,O,N,M,L] at *
  omega
end ShortW
end

-- WSequence
noncomputable section
namespace ShortW
open Finset SimpleGraph Classical Grove Alpine Canopy Ten Direct20
variable {n : ℕ} {G : SimpleGraph (Fin n)} {D B Y S T U X A V Z : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i j : Fin 2}
set_option maxHeartbeats 2500000 in
lemma outsideRoot {k : ℕ} (anc : Anchored G S k) {s : Fin n} (m : s ∈ S)
    (c : col s ≠ i) : ∃ r ∈ roots G col i S, G.Adj s r := by
  obtain ⟨r,h⟩ := Set.nonempty_of_ncard_ne_zero (show
    (G.neighborSet s \ (S : Set (Fin n))).ncard ≠ 0 by rw [anc.out _ m];decide)
  obtain ⟨edge,out⟩ := h
  change G.Adj s r at edge
  have := col.valid edge
  exact ⟨r,mem_filter.mpr ⟨mem_compl.mpr out,by omega,fun h => mem_compl.mp (h s edge.symm) m⟩,edge⟩
set_option maxHeartbeats 2500000 in
lemma grow (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (anc : Anchored G S 6) (ne : i ≠ j) (yd : Y ⊆ D) (sd : S ⊆ D)
    (ri : roots G col i S ⊆ Y)
    (rj : roots G col j S ⊆ D)
    (off : Disjoint Y S) (apart : Disjoint Y (roots G col j S))
    (each : ∀ q ∈ roots G col j S, 1 ≤ (nbr G Y q).card)
    (one : ∃ r ∈ roots G col j S, 2 ≤ (nbr G Y r).card) :
    ∃ B ⊆ D, Y.card ≤ B.card ∧ B.card ≤ Y.card+7 ∧ boundary G B+3 ≤ boundary G Y := by
  obtain ⟨r,rm,high⟩ := one
  obtain ⟨u,um,v,vm,uv⟩ := one_lt_card.mp high
  obtain ⟨uy,ru⟩ := mem_filter.mp um
  obtain ⟨vy,rv⟩ := mem_filter.mp vm
  obtain ⟨ro,rcol,s,sm,rs⟩ := root_mem rm
  have chk : ∀ t : Fin (2*6), [t-1,t,t+1,t+1+1,t+1+1+1].Nodup := by decide
  obtain ⟨nz,f,img,cyc⟩ := anc.ring
  have mem (a) : f a ∈ S := img ▸ mem_image_of_mem f (mem_univ _)
  rw [img] at sm
  obtain ⟨t,_,rfl⟩ := mem_image.mp sm
  let a := f (t-1)
  let b := f t
  let c := f (t+1)
  let d := f (t+1+1)
  let e := f (t+1+1+1)
  have ab : G.Adj a b := by simpa [a,b] using cyc (t-1)
  have bc : G.Adj b c := cyc t
  have cd : G.Adj c d := cyc (t+1)
  have de : G.Adj d e := cyc (t+1+1)
  change G.Adj r b at rs
  have := col.valid ab
  have := col.valid bc
  have := col.valid cd
  have := col.valid de
  have := col.valid rs
  obtain ⟨q,qm,dq⟩ := outsideRoot anc (s:=d) (mem _) (col:=col) (i:=j) (by omega)
  obtain ⟨y,ym,ay⟩ := outsideRoot anc (s:=a) (mem _) (col:=col) (i:=i) (by omega)
  obtain ⟨z,zm,cz⟩ := outsideRoot anc (s:=c) (mem _) (col:=col) (i:=i) (by omega)
  obtain ⟨l,lm,el⟩ := outsideRoot anc (s:=e) (mem _) (col:=col) (i:=i) (by omega)
  obtain ⟨w,wm⟩ := card_pos.mp (each q qm)
  obtain ⟨wy,qw⟩ := mem_filter.mp wm
  have qo := (root_mem qm).1
  have diff : [a,b,c,d,e].Nodup := by
    simpa [a,b,c,d,e] using (chk t).map f.injective
  have rq : r ≠ q := by
    rintro rfl
    have eq := anc.indep rs dq.symm (fun h => ro (h.mpr (mem _))) (fun h => ro (h.mpr (mem _)))
    simp [eq] at diff
  have d2 : [r,q,a,b,c,d,e].Nodup := by
    rw [List.nodup_cons,List.nodup_cons]
    have m : ∀ x ∈ [a,b,c,d,e], x ∈ S := by simp [a,b,c,d,e,mem]
    exact ⟨fun h => (List.mem_cons.mp h).elim rq (fun t => ro (m _ t)),fun h => qo (m _ h),diff⟩
  apply chain reg d2 _ _ yd uy vy wy (ri ym) (ri zm) (ri lm) uv ru rv qw rs.symm dq ab bc cd de ay cz el
  · have o (x) (m : x ∈ S) : x ∉ Y := fun t => disjoint_left.mp off t m
    simp [a,b,c,d,e,disjoint_left.mp apart.symm rm,disjoint_left.mp apart.symm qm,o _ (mem _)]
  · simp [a,b,c,d,e,rj rm,rj qm,sd (mem _)]
end ShortW
end

-- WEqual
noncomputable section
namespace ShortW
open Finset SimpleGraph Classical Grove Alpine Canopy Ten Direct20
variable {n : ℕ} {G : SimpleGraph (Fin n)} {D B Y S T U X A V Z : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i j : Fin 2}
set_option maxHeartbeats 2500000 in
lemma finish (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (anc : Anchored G S 6) (ne : i ≠ j) (yd : Y ⊆ D)
    (xd : X ⊆ D) (x : Ten.Min G X)
    (least : ∀ B ⊆ D, 15 ≤ B.card → boundary G B ≤ 12 → X.card ≤ B.card)
    (ri : roots G col i S ⊆ Y)
    (off : Disjoint Y S)
    (eq : X \ Y = S ∪ roots G col j S)
    (ex : cross G (X \ Y) Xᶜ ≤ 5)
    (budget : boundary G Y ≤ 15) (big : 193 ≤ Y.card) (short : Y.card+8 ≤ X.card) : False := by
  let R := roots G col j S
  have sd : S ⊆ D := (show S ⊆ X \ Y from eq.symm ▸ subset_union_left).trans (sdiff_subset.trans xd)
  have sub : R ⊆ X \ Y := eq.symm ▸ subset_union_right
  have rx : R ⊆ X := sub.trans sdiff_subset
  have apart : Disjoint Y R := disjoint_left.mpr fun _ l h => (mem_sdiff.mp (sub h)).2 l
  have bound (q) (m : q ∈ R) : (nbr G X q).card ≤ (nbr G Y q).card+1 := by
    have low : (nbr G S q).card ≤ 1 := by
      apply card_le_one.mpr
      intro a h b g
      obtain ⟨aS,e⟩ := mem_filter.mp h
      obtain ⟨bS,f⟩ := mem_filter.mp g
      exact anc.indep e f (fun t => (root_mem m).1 (t.mpr aS)) (fun t => (root_mem m).1 (t.mpr bS))
    have z : nbr G X q ⊆ nbr G Y q ∪ nbr G S q := by
      intro a h
      obtain ⟨ax,e⟩ := mem_filter.mp h
      by_cases l : a ∈ Y
      · exact mem_union_left _ (mem_filter.mpr ⟨l,e⟩)
      have s : a ∈ S ∪ R := eq ▸ mem_sdiff.mpr ⟨ax,l⟩
      exact mem_union_right _ (mem_filter.mpr ⟨(mem_union.mp s).resolve_right (fun k =>
        col.valid e ((root_mem m).2.1.trans (root_mem k).2.1.symm)),e⟩)
    exact (card_le_card z).trans ((card_union_le _ _).trans (Nat.add_le_add_left low _))
  have p (q) (m : q ∈ R) : 1 ≤ (nbr G Y q).card := by
    have a := bound q m
    by_cases b : 0 < (nbr G Xᶜ q).card
    · have h := x.two (x:=q) reg (mem_filter.mpr ⟨rx m,b⟩)
      omega
    have := degreeSplit reg X q
    omega
  have more : ∃ q ∈ R, 2 ≤ (nbr G Y q).card := by
    by_contra! h
    have t : R.card ≤ cross G R Xᶜ := by
      rw [cross,show R.card = ∑ _x ∈ R, (1:ℕ) by simp]
      exact sum_le_sum fun q m => by have := h q m;have := bound q m;have := degreeSplit reg X q;omega
    have := t.trans ((crossSub G sub Subset.rfl).trans ex)
    unfold R at this
    rw [Direct20.rootCount col j reg anc] at this
    omega
  obtain ⟨B,bd,h,k,c⟩ := grow reg anc ne yd sd ri (rx.trans xd) off apart p more
  have := least B bd (by omega) (by omega)
  omega
end ShortW
end

-- WClear
noncomputable section
namespace ShortW
open Finset SimpleGraph Classical Grove Alpine Canopy Ten Direct20
variable {n : ℕ} {G : SimpleGraph (Fin n)} {D B Y S T U X A V Z : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i j : Fin 2}
variable {k d : ℕ}
set_option maxHeartbeats 2500000 in
lemma trim (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (top : Mixed.Top G D 18)
    (least : ∀ B ⊆ D, 146 ≤ B.card → boundary G B ≤ 18 → X.card ≤ B.card+14)
    (yd : Y ⊆ D) (lt : Y.card < D.card)
    {k : ℕ} (size : 146+k ≤ Y.card) (budget : boundary G Y + k ≤ 18) :
    X.card + k ≤ Y.card+14 := by
  induction k generalizing Y with
  | zero => exact least Y yd size budget
  | succ k ih =>
    have q : Mixed.Q G D 18 Y := by
      refine ⟨yd,by omega,?_⟩
      unfold Mixed.fits Mixed.floorSize
      split_ifs <;> omega
    obtain ⟨A,_,less,_⟩ := top.linked.localize reg yd (fun li => lt.not_ge (top.least Y q li))
    obtain ⟨v,m,deg⟩ : ∃ v ∈ Y, (nbr G Y v).card ≤ 2 := by
      by_contra! h
      have zero : boundary G Y = 0 := by
        rw [outsideEdges]
        apply sum_eq_zero
        intro v m
        have := h v m
        have := degreeSplit reg Y v
        omega
      omega
    have sub := singleton_subset_iff.mpr m
    have t := strip reg sub (fun x mx => (mem_singleton.mp mx).symm ▸ deg)
    have de : (fun a b : Fin n => Classical.propDecidable (a = b)) = instDecidableEqFin n := Subsingleton.elim _ _
    rw [de] at t
    have c := card_sdiff_add_card_eq_card sub
    rw [card_singleton] at c
    have := ih (Y:=Y \ {v}) (sdiff_subset.trans yd) (by omega) (by omega) (by omega)
    omega
set_option maxHeartbeats 2500000 in
lemma small (col : G.Coloring (Fin 2)) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (no : long G 4) (cost : boundary G V ≤ 9) (sm : V.card ≤ 11) (h : 0 < V.card) : V.card+2 ≤ boundary G V := by
  have t := (Ten.gap col reg no (by omega : boundary G V ≤ 12) (by omega)).2.2
  have w : V.card ≤ 9 := by omega
  have : V.card+2 ≤ boundary G V := by
    apply forest_cut reg (by omega) (by omega)
    intro B sub _
    have := card_le_card sub
    by_contra bad
    obtain ⟨m,le,⟨j,eq⟩,ring⟩ := cycle col bad
    exact no B m (by omega) ring
  omega
set_option maxHeartbeats 2500000 in
lemma swelling (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (no : long G 4) (bad : ¬ SplitFactor G) (r : Tier.Start G col D 18)
    (x : Mixed.Q G D 12 X) (least : Mixed.regionMin G D 12 X.card) :
    Tier.Swell G col D X := by
  intro W sub wd mw cw h
  have touch := (Mixed.initial15 col reg no bad r.top (by decide)
    (Mixed.density_of_paths col reg no (Mixed.paths_valid col reg no))).2
  obtain ⟨Y,y,s,u⟩ := Mixed.largeCross col reg no bad r.top wd h
    (fun J K j k => touch J K (Mixed.upgrade j (by decide)) (Mixed.upgrade k (by decide)))
  have a := Fourteen.posi reg W Y
  have b := y.2.1
  have c := x.2.1
  have cheap : boundary G (Y \ W) ≤ 11 := by omega
  have nf : ¬ Mixed.fits G (Y \ W) := fun f =>
    touch _ _ ⟨sdiff_subset.trans y.1,by omega,f⟩ (Mixed.upgrade x (by decide))
      (disjoint_left.mpr fun _ m l => (mem_sdiff.mp m).2 (sub l))
  have := (Mixed.density_of_paths col reg no (Mixed.paths_valid col reg no)).few _ nf |>.1 cheap
  have left := card_sdiff_add_card_inter W Y
  have right := card_sdiff_add_card_inter Y W
  rw [inter_comm W Y] at left
  have := least Y y
  omega
set_option maxHeartbeats 2500000 in
lemma sides (r : Tier.Start G col D 18)
    (x : Mixed.Q G D 12 X) (least : Mixed.regionMin G D 12 X.card)
    (near : ∀ B, Tier.Q G D 18 B → X.card ≤ B.card + 14)
    (swell : Tier.Swell G col D X) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (no : long G 4) {k d : ℕ} {S T U : Finset (Fin n)} (lo : 6 ≤ k) (hi : k ≤ 7)
    (anc : Anchored G S k) (sx : S ⊆ Grove.inner G X)
    (pair : Pair G col S T U k d) (good : boundary G D ≤ boundary G (D ∪ T)) : 6 ≤ d := by
  by_contra! less
  obtain ⟨i,j,ne,a,b⟩ := pair.shores
  have sub := sx.trans (filter_subset _ _)
  have sd := sub.trans x.1
  have u := cutSubmod reg D T
  have v := a.edge
  have cy : boundary G (D ∩ T) ≤ 15 := by omega
  have off : Disjoint (D ∩ T) S := a.off.mono_left inter_subset_right
  have left : roots G col i S ⊆ D ∩ T := subset_inter ((roots_in reg sx).trans x.1) a.contains
  have right : roots G col j S ⊆ X \ (D ∩ T) := fun _ h => mem_sdiff.mpr
    ⟨roots_in reg sx h,fun m => disjoint_left.mp pair.dis (mem_inter.mp m).2 (b.contains h)⟩
  have aug : boundary G ((D ∩ T) ∪ S) ≤ 15 := by
    have := anchorCut16 anc
    have := joinCut16 reg off
    have := a.number
    have := (rootCut16 (col:=col) (i:=i) (S:=S) (G:=G) Subset.rfl).trans (crossSub G left Subset.rfl)
    omega
  have g : ∀ (i j : Fin 2), i ≠ j → ∀ B, B ⊆ D → S ⊆ B →
      roots G col i S ⊆ B → Disjoint B (roots G col j S) →
      (boundary G B ≤ 15 → 37 ≤ B.card) ∧ (B.card ≤ 20 → 18 ≤ boundary G B) := by
    intro i j ne B bd sb rb ds
    apply Mixed.fromSpread reg no lo hi anc ne sb rb ds
    exact fun w h e => Mixed.separate reg no x.1 swell hi anc sx (bd h) e
  have g₁ := g i j ne _ (union_subset inter_subset_left sd) subset_union_right
    (left.trans subset_union_left) (disjoint_left.mpr fun _ h m =>
      (mem_union.mp h).elim (fun l => (mem_sdiff.mp (right m)).2 l) (root_mem m).1)
  have wide := g₁.1 aug
  have q : Mixed.Q G D 15 ((D ∩ T) ∪ S) := ⟨union_subset inter_subset_left sd,aug,
    (Mixed.bigFloor aug).trans wide⟩
  have size := r.base _ q
  rw [card_union_of_disjoint off,anc.size] at size
  have y : Mixed.Q G D 15 (D ∩ T) := ⟨inter_subset_left,cy,(Mixed.bigFloor cy).trans (by omega)⟩
  have s : S ⊆ X \ (D ∩ T) := fun _ m => mem_sdiff.mpr ⟨sub m,disjoint_left.mp off.symm m⟩
  have g₂ := g j i ne.symm _ (sdiff_subset.trans x.1) s right
    (disjoint_left.mpr fun _ h m => (mem_sdiff.mp h).2 (left m))
  have cost : 16 ≤ boundary G (X \ (D ∩ T)) := by
    by_contra! e
    have l : boundary G (X \ (D ∩ T)) ≤ 15 := by omega
    have lev := r.lo
    have z : Mixed.Q G D 15 (X \ (D ∩ T)) :=
      ⟨sdiff_subset.trans x.1,l,(Mixed.bigFloor l).trans (g₂.1 l)⟩
    exact r.touch reg no (X:=X \ (D ∩ T)) ⟨z.1,by omega,(Tier.up z le_rfl).2.2⟩
      ⟨y.1,by omega,(Tier.up y le_rfl).2.2⟩ (disjoint_left.mpr fun _ m => (mem_sdiff.mp m).2)
  let Y := D ∩ T
  have v := Fourteen.posi reg X Y
  have wc := x.2.1
  have a1 := card_sdiff_add_card_inter X Y
  have a2 := card_sdiff_add_card_inter Y X
  rw [inter_comm Y X] at a2
  have tl : 3*k ≤ (X \ Y).card := by
    have d1 : Disjoint S (roots G col j S) := disjoint_left.mpr fun _ h m => (root_mem m).1 h
    have z := card_le_card (union_subset s right)
    rw [card_union_of_disjoint d1,anc.size,b.number] at z
    unfold Y;omega
  have big : 193 ≤ Y.card := r.base _ y
  have lt : Y.card < D.card := by
    have := card_le_card (sdiff_subset_sdiff x.1 (Subset.refl Y))
    have := card_sdiff_add_card_eq_card (show Y ⊆ D from inter_subset_left)
    omega
  change boundary G Y ≤ 15 at cy
  change 16 ≤ boundary G (X \ Y) at cost
  have min (B) (s : B ⊆ D) (b : 146 ≤ B.card) (c : boundary G B ≤ 18) : X.card ≤ B.card+14 := by
    apply near
    refine ⟨s,c,?_⟩
    unfold Tier.fits Tier.floorSize
    split_ifs <;> omega
  have more := trim reg r.top min (Y:=Y) inter_subset_left lt (k:=3) (by omega) (by omega)
  have cheap : boundary G (Y \ X) ≤ 11 := by omega
  have nf : ¬ Mixed.fits G (Y \ X) := fun f =>
    r.touch reg no (X:=Y \ X) (Y:=X)
      ⟨sdiff_subset.trans y.1,by omega,(Tier.up (show Mixed.Q G D 12 (Y \ X) from
        ⟨sdiff_subset.trans y.1,by omega,f⟩) (by decide)).2.2⟩
      ⟨x.1,by omega,(Tier.up x (by decide)).2.2⟩
      (disjoint_left.mpr fun _ m => (mem_sdiff.mp m).2)
  have cap := (Mixed.density_of_paths col reg no (Mixed.paths_valid col reg no)).few _ nf |>.1 cheap
  have dark := swell X Subset.rfl x.1 (by omega) le_rfl
  have opp : Disjoint (X \ Y) (roots G col i S) :=
    disjoint_left.mpr fun _ h m => (mem_sdiff.mp h).2 (left m)
  have lower : 18 ≤ boundary G (X \ Y) := by
    by_contra! h
    have := Mixed.deepBoth (B:=X \ Y) hi reg no dark anc sx ne.symm s right opp sdiff_subset
      (by omega) (by omega) (by omega)
    omega
  have := small col reg no (V:=Y \ X) (by omega) cap (by omega)
  have kk : k = 6 := by omega
  subst k
  have shape : X \ Y = S ∪ roots G col j S := by
    have dis : Disjoint S (roots G col j S) := disjoint_left.mpr fun _ h m => (root_mem m).1 h
    symm
    apply eq_of_subset_of_card_le (union_subset s right)
    rw [card_union_of_disjoint dis,anc.size,b.number]
    change (X \ Y).card ≤ 2*6+6
    omega
  have high : 19 ≤ boundary G (X ∩ Y) := by
    by_contra! h
    have := min (X ∩ Y) (inter_subset_left.trans x.1) (by omega) (by omega)
    omega
  have ex := Descent.exits reg (show X \ Y ⊆ X from sdiff_subset)
  rw [show X \ (X \ Y) = X ∩ Y by ext;simp] at ex
  have least' (B) (s : B ⊆ D) (l : 15 ≤ B.card) (c : boundary G B ≤ 12) : X.card ≤ B.card :=
    least B ⟨s,c,by unfold Mixed.fits; rwa [Mixed.smallFloor c]⟩
  have xm : Ten.Min G X :=
    ⟨(by have := r.long12 _ x;omega),wc,fun B s => least' B (s.trans x.1)⟩
  exact finish (Y:=Y) reg anc ne inter_subset_left x.1 xm least' left off shape (by omega) cy big (by omega)
set_option maxHeartbeats 2500000 in
theorem clear (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (no : long G 4) (bad : ¬ SplitFactor G) (r : Tier.Start G col D 18)
    (x : Mixed.Q G D 12 X) (least : Mixed.regionMin G D 12 X.card)
    (near : ∀ B, Tier.Q G D 18 B → X.card ≤ B.card + 14) : Mixed.Clear G X := by
  have h := swelling reg no bad r x least
  apply Mixed.clearOf col reg no bad (h X Subset.rfl x.1 (by omega) le_rfl)
  intro k d S T U lo hi anc ss pair
  obtain ⟨_,_,w,g⟩ := Mixed.orient r.top.linked x.1 ss pair
  exact sides r x least near h reg no lo hi anc ss w g
end ShortW
end

-- WPick
noncomputable section
namespace ExteriorFinal
open Finset SimpleGraph Classical Grove Alpine Canopy Ten Direct20
variable {n : ℕ} {G : SimpleGraph (Fin n)} {D B Y S T U X A V Z W : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i j : Fin 2}
set_option maxHeartbeats 2500000 in
theorem Small.seven [NeZero n] (r : Small G col D W)
    (reg : ∀ x, (G.neighborSet x).ncard = 3) (no : long G 4) (bad : ¬ SplitFactor G) :
    ∃ S T U d, S ⊆ Grove.inner G W ∧ Anchored G S 7 ∧
      (∀ i, cross G (roots G col i S) Wᶜ ≤ 3) ∧
      Ten.Pair G col S T U 7 d ∧ d ≤ 6 ∧ boundary G D ≤ boundary G (D ∪ T) := by
  let E := Ten.exits G W
  obtain ⟨L,l,m⟩ := exists_subset_card_eq (s:=E) (min_le_left E.card 9)
  have lw : L ⊆ W := l.trans (filter_subset _ _)
  let H := W \ L
  have hw : H ⊆ W := sdiff_subset
  have cap := r.q.2.1
  have sz := r.start.long12 _ r.q
  have count : cross G H Wᶜ ≤ 3 := by
    by_cases sm : E.card ≤ 9
    · have eq : L = E := eq_of_subset_of_card_le l (by omega)
      suffices cross G H Wᶜ = 0 by omega
      apply sum_eq_zero
      intro v h
      obtain ⟨a,b⟩ := mem_sdiff.mp h
      rw [eq] at b
      exact Nat.eq_zero_of_not_pos fun p => b (mem_filter.mpr ⟨a,p⟩)
    have pos : L.card ≤ cross G L Wᶜ := by
      rw [cross,show L.card = ∑ _x ∈ L, (1:ℕ) by simp]
      exact sum_le_sum fun x h => (mem_filter.mp (l h)).2
    have := splitLeft G Wᶜ (show Disjoint L H from disjoint_sdiff_self_right)
    rw [show L ∪ H = W from union_sdiff_of_subset lw,←outsideEdges] at this
    omega
  have tm := strip reg lw (fun x h => degreeOut reg (l h))
  have a : H.card + L.card = W.card := card_sdiff_add_card_eq_card lw
  have de : (fun a b : Fin n => Classical.propDecidable (a = b)) = instDecidableEqFin n := Subsingleton.elim _ _
  rw [de] at tm
  change boundary G H + H.card ≤ _ at tm
  have high := Descent.inside reg hw
  have cy : ringIn G (Grove.inner G H) (2*7) := by
    by_contra h
    have free : ∀ i ≤ 14, ¬ ringIn G (Grove.inner G H) i := by
      intro i le t
      obtain ⟨k,e⟩ := evenRing col t
      by_cases sm : i ≤ 12
      · exact r.free i sm (ring_mono high t)
      exact h (by rwa [show i = 2*7 by omega] at t)
    obtain ⟨_,u,c,_⟩ := layer reg H
    exact bad (.inr ⟨_,by omega,by omega,free⟩)
  obtain ⟨S,ss,anc⟩ := anchor reg (by decide) cy
    (fun l h => by by_contra! p; obtain ⟨k,e⟩ := evenRing col h; exact no _ _ (by omega : l ≤ 8) h)
  have := anc.size
  obtain ⟨i,j,A,B,U,V,d,ne,s,t,dj,all,l,u,_⟩ :=
    Force.divide col reg (Ten.blocked14 col reg anc (by decide) bad)
      (by omega : 7 ≤ S.card) anc.out anc.indep
  have p : Ten.Pair G col S (A ∪ B) (U ∪ V) 7 d := ⟨⟨j,i,ne.symm,
    Canopy.toShore reg anc ne s t all ⟨l,by omega⟩ (by simp),
    Canopy.toShore reg anc ne.symm t s ((union_comm _ _).trans all) ⟨l,by omega⟩ (by simp)⟩,dj,all⟩
  obtain ⟨T,U,z,g⟩ := Mixed.orient r.start.top.linked r.q.1 (ss.trans high) p
  exact ⟨_,T,U,_,ss.trans high,anc,fun i =>
    (crossSub G (roots_in reg ss) Subset.rfl).trans count,z,by omega,g⟩
end ExteriorFinal
end

-- WBound
noncomputable section
namespace ExteriorFinal
open Finset SimpleGraph Classical Grove Alpine Canopy Ten Direct20
variable {n : ℕ} {G : SimpleGraph (Fin n)} {D B Y S T U X A V Z W : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i j : Fin 2}
set_option maxHeartbeats 2500000 in
lemma Small.little (r : Small G col D W)
    (reg : ∀ x, (G.neighborSet x).ncard = 3) (no : long G 4) (bad : ¬ SplitFactor G)
    (anc : Anchored G S 7) (sx : S ⊆ Grove.inner G W) (ne : i ≠ j)
    (yd : Y ⊆ D) (price : boundary G Y ≤ 18)
    (off : Disjoint Y S) (ri : roots G col i S ⊆ Y)
    (dj : Disjoint Y (roots G col j S)) (ex : cross G (roots G col j S) Wᶜ ≤ 3) :
    (Y ∪ S).card ≤ 145 := by
  by_contra! h
  have sub := sx.trans (filter_subset _ _)
  have ws := r.q.1
  have wc := r.q.2.1
  have start := r.start
  have b := start.long12 _ r.q
  have qual (B) (s : B ⊆ D) (c : boundary G B ≤ 18) (big : 146 ≤ B.card) : Tier.Q G D 18 B := by
    refine ⟨s,c,?_⟩
    unfold Tier.fits Tier.floorSize
    split_ifs <;> omega
  have pack := (Descent.pack reg anc sx ri off).1
  have aug := r.near _ (qual _ (union_subset yd (sub.trans ws)) (by omega) (by omega))
  rw [card_union_of_disjoint off,anc.size] at aug
  have y := qual Y yd price (by omega)
  have more := r.near _ y
  have su : S ⊆ W \ Y := fun _ h => mem_sdiff.mpr ⟨sub h,disjoint_left.mp off.symm h⟩
  have rj : roots G col j S ⊆ W \ Y := fun _ h =>
    mem_sdiff.mpr ⟨roots_in reg sx h,disjoint_left.mp dj.symm h⟩
  have oc : Disjoint (W \ Y) (roots G col i S) :=
    disjoint_left.mpr fun _ h m => (mem_sdiff.mp h).2 (ri m)
  have low : 21 ≤ (W \ Y).card := by
    have z := card_le_card (union_subset su rj)
    have dis : Disjoint S (roots G col j S) := disjoint_left.mpr fun _ h m => (root_mem m).1 h
    rw [card_union_of_disjoint dis,anc.size,rootCount col j reg anc] at z
    omega
  have cut : 16 ≤ boundary G (W \ Y) := by
    by_contra! a
    have large := (Mixed.fromSpread reg no (by decide) (by decide) anc ne.symm su rj oc
      (fun z m out => Mixed.separate reg no (Subset.refl W)
        (fun T t l _ _ => (Subset.antisymm t l) ▸ r.dr)
        (by decide) anc sx (mem_sdiff.mp m).1 out)).1 (by omega)
    have q : Mixed.Q G D 15 (W \ Y) :=
      ⟨sdiff_subset.trans ws,by omega,(Mixed.bigFloor (by omega)).trans large⟩
    exact start.touch reg no y ⟨q.1,by omega,(Tier.up q le_rfl).2.2⟩
      (disjoint_left.mpr fun _ m l => (mem_sdiff.mp l).2 m)
  have pos := Fourteen.posi reg W Y
  have vd : Y \ W ⊆ D := sdiff_subset.trans yd
  have djv : Disjoint (Y \ W) W := disjoint_left.mpr fun _ m => (mem_sdiff.mp m).2
  have nf : ¬ Mixed.fits G (Y \ W) := fun f =>
    start.touch reg no ⟨vd,by omega,(Tier.up (show Mixed.Q G D 15 (Y \ W) from
      ⟨vd,by omega,f⟩) le_rfl).2.2⟩ ⟨ws,by omega,(Tier.up r.q (by decide)).2.2⟩ djv
  have short := ((Mixed.density_of_paths col reg no (Mixed.paths_valid col reg no)).few _ nf).2.2.2
    (by omega)
  have aw := card_sdiff_add_card_inter W Y
  have ay := card_sdiff_add_card_inter Y W
  rw [inter_comm Y W] at ay
  have lower : 21 ≤ boundary G (W \ Y) := by
    by_contra! z
    have := Mixed.deepSeven reg no r.dr anc sx ne.symm su rj oc sdiff_subset (by omega)
    omega
  have cap := (r.tiny reg no bad vd djv (by omega)).1
  have := ShortW.small col reg no (V:=Y \ W) (by omega) (by omega) (by omega)
  have shape : W \ Y = S ∪ roots G col j S := by
    have dis : Disjoint S (roots G col j S) := disjoint_left.mpr fun _ h m => (root_mem m).1 h
    symm
    apply eq_of_subset_of_card_le (union_subset su rj)
    rw [card_union_of_disjoint dis,anc.size,rootCount col j reg anc]
    omega
  have out := (Descent.pack reg anc sx (Subset.refl (roots G col j S))
    (disjoint_left.mpr fun _ m => (root_mem m).1)).2
  rw [union_comm,←shape] at out
  have a := Descent.exits reg (show W \ Y ⊆ W from sdiff_subset)
  rw [show W \ (W \ Y) = W ∩ Y by ext;simp] at a
  have c := cutSubmod reg W Y
  have lowTop := Tier.lowerTop reg r.start.top (by decide : 3 ≤ 18)
    (Z:=W ∪ Y) ⟨union_subset ws yd,by omega,by
      have := card_le_card (show W ⊆ W ∪ Y from subset_union_left)
      unfold Mixed.fits Mixed.floorSize
      split_ifs <;> omega⟩
  have := lowTop.good.2.1
  have := r.base
  omega
set_option maxHeartbeats 2500000 in
theorem Small.wide [NeZero n] (r : Small G col D W)
    (reg : ∀ x, (G.neighborSet x).ncard = 3) (no : long G 4) (bad : ¬ SplitFactor G) :
    ∃ S T U d i j, S ⊆ Grove.inner G W ∧ Anchored G S 7 ∧
      (∀ a, cross G (roots G col a S) Wᶜ ≤ 3) ∧
      Ten.Pair G col S T U 7 d ∧ d ≤ 6 ∧ boundary G D ≤ boundary G (D ∪ T) ∧
      i ≠ j ∧ Shore G col ∅ S T i 7 d ∧ Shore G col ∅ S U j 7 d ∧
      let Y := D ∩ T
      let A := Y ∪ S
      boundary G Y ≤ 18 ∧ Y.card ≤ 131 ∧
      A ⊆ D ∧ boundary G A ≤ 18 ∧ A.card ≤ 145 ∧ S ⊆ A ∧
      roots G col i S ⊆ A ∧ Disjoint A (roots G col j S) := by
  obtain ⟨S,T,U,d,sx,anc,ex,p,c,o⟩ := r.seven reg no bad
  obtain ⟨i,j,ne,a,b⟩ := p.shores
  let Y := D ∩ T
  have off : Disjoint Y S := a.off.mono_left inter_subset_right
  have ri : roots G col i S ⊆ Y := subset_inter ((roots_in reg sx).trans r.q.1) a.contains
  have dj : Disjoint Y (roots G col j S) :=
    disjoint_left.mpr fun _ h m => disjoint_left.mp p.dis (mem_inter.mp h).2 (b.contains m)
  have cost : boundary G Y ≤ 18 := by
    have := a.edge
    have := cutSubmod reg D T
    unfold Y
    omega
  have small := r.little reg no bad anc sx ne inter_subset_left cost off ri dj (ex j)
  have short : Y.card ≤ 131 := by
    rw [card_union_of_disjoint off,anc.size] at small
    omega
  exact ⟨S,T,U,d,i,j,sx,anc,ex,p,c,o,ne,a,b,cost,short,
    union_subset inter_subset_left (sx.trans ((filter_subset _ _).trans r.q.1)),
    (Descent.pack reg anc sx ri off).1.trans cost,small,subset_union_right,ri.trans subset_union_left,
    disjoint_left.mpr fun _ h m => (mem_union.mp h).elim
      (fun z => disjoint_left.mp dj z m) (root_mem m).1⟩
end ExteriorFinal
end

-- WNear
noncomputable section
namespace Descent
open Finset SimpleGraph Classical Grove Alpine Canopy Ten Direct20
variable {n : ℕ} {G : SimpleGraph (Fin n)} {D X W : Finset (Fin n)}
    {col : G.Coloring (Fin 2)}
def Bound18 (G : SimpleGraph (Fin n)) (col : G.Coloring (Fin 2)) : Prop :=
  ∀ (A S W : Finset (Fin n)) (i j : Fin 2), Anchored G S 7 →
    S ⊆ Grove.inner G W → i ≠ j → S ⊆ A → roots G col i S ⊆ A →
    Disjoint A (roots G col j S) →
    ((∀ x ∈ A, x ∉ S → (nbr G (roots G col i S) x).card ≤ 1) →
      ¬ Mixed.Light G col A →
      (∀ x ∈ W, (∃ z ∈ A, G.Adj z x) → ¬ Mixed.Light G col (insert x A)) →
      boundary G A ≤ 18 → 47 ≤ A.card)
theorem Survivor.near (sur : Survivor G col D X) (est : Bound18 G col) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (no : long G 4) (bad : ¬ SplitFactor G) (q : Mixed.Q G D 12 W)
    (least : Mixed.regionMin G D 12 W.card) (near : W.card ≤ X.card + 14) : False := by
  have large := sur.core.start.long12 _ q
  have sz := card_le_univ W
  rw [Fintype.card_fin] at sz
  haveI : NeZero n := ⟨by omega⟩
  have close (B) (b : Tier.Q G D 18 B) : W.card ≤ B.card + 14 :=
    near.trans (Nat.add_le_add_right (sur.core.least B b) _)
  have sw := ShortW.swelling reg no bad sur.core.start q least
  have r : ExteriorFinal.Small G col D W :=
    ⟨sur.core.start,q,least,close,sw W Subset.rfl q.1 (by omega) le_rfl,
      ShortW.clear reg no bad sur.core.start q least close,sur.lo⟩
  obtain ⟨S,T,U,d,i,j,sx,anc,_,_,_,_,ne,_,_,_,_,ad,ac,hi,sa,ra,off⟩ := r.wide reg no bad
  obtain ⟨size,dark,one,_⟩ := r.range reg no bad ad ac hi anc sx ne sa ra off sw
  have large := est _ S W i j anc sx ne sa ra off
    (fun x hx outside => Mixed.separate reg no q.1 sw (by decide) anc sx (ad hx) outside)
    dark one ac
  omega
end Descent
end

-- FarSwell
noncomputable section
namespace Descent
open Finset SimpleGraph Classical Grove Alpine Canopy Ten Direct20 LocalMinimum ExteriorFinal
variable {n : ℕ} {G : SimpleGraph (Fin n)} {D B Y W X C Z : Finset (Fin n)}
    {col : G.Coloring (Fin 2)}
set_option maxHeartbeats 1500000 in
lemma Survivor.far (s : Survivor G col D X) (est : Bound18 G col) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (no : long G 4) (bad : ¬ SplitFactor G) : Mixed.regionMin G D 12 (X.card + 15) := by
  have t := s.core.start.top.good
  obtain ⟨Y,y,l⟩ := Mixed.leastQ (p:=12) (D:=D) (G:=G) (X:=D) ⟨t.1,s.hi.trans (by decide),t.2.2⟩
  have : X.card + 15 ≤ Y.card := by by_contra! h; exact s.near est reg no bad y l (by omega)
  exact fun B b => this.trans (l B b)
end Descent
end
noncomputable section
namespace Descent
open Finset SimpleGraph Classical Grove Alpine Canopy Ten Direct20
variable {n : ℕ} {G : SimpleGraph (Fin n)} {A D X B S : Finset (Fin n)}
lemma selectFrom (size : 15 ≤ A.card) (linked : Fourteen.Linked G A) (c : boundary G A ≤ 12) :
    ∃ D, Mixed.Top G D 18 ∧ D ⊆ A := by
  let F := A.powerset.filter (fun Y => Mixed.Q G A 18 Y ∧ Fourteen.Linked G Y)
  have fits : Mixed.fits G A := by
    unfold Mixed.fits Mixed.floorSize
    rw [if_pos c]
    exact size
  obtain ⟨D,m,minimal⟩ := exists_min_image F Finset.card (show F.Nonempty from
    ⟨A,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,⟨Subset.rfl,by omega,fits⟩,linked⟩⟩)
  obtain ⟨_,⟨sub,cut,h⟩,l⟩ := mem_filter.mp m
  refine ⟨D,⟨⟨Subset.rfl,cut,h⟩,l,?_⟩,sub⟩
  intro B b u
  exact minimal B (mem_filter.mpr ⟨mem_powerset.mpr (b.1.trans sub),⟨b.1.trans sub,b.2⟩,u⟩)

theorem descendFrom [NeZero n] (col : G.Coloring (Fin 2)) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (no : long G 4) (bad : ¬ SplitFactor G)
    (six : ∀ B : Finset (Fin n), 4 ≤ B.card → B.card+4 ≤ n →
      6 ≤ boundary G B)
    (a : 15 ≤ A.card) (linked : Fourteen.Linked G A) (b : 15 ≤ Aᶜ.card) (c : boundary G A ≤ 12) :
    ∃ D X, Survivor G col D X := by
  obtain ⟨D,t,s⟩ := selectFrom a linked c
  have high := (shell col reg no bad t).1
  have low : 6 ≤ boundary G D := by
    have sz : 4 ≤ D.card := by
      have lo := t.good.2.2
      unfold Mixed.fits Mixed.floorSize at lo
      split_ifs at lo <;> omega
    have l := b
    rw [card_compl,Fintype.card_fin] at l
    have := card_le_card s
    exact six D (by omega) (by omega)
  obtain ⟨X,r⟩ := LocalMinimum.pick col reg no bad t (by omega)
  exact ⟨D,X,r,low,high⟩
end Descent
end

noncomputable section
open Finset SimpleGraph Classical Grove Alpine Canopy Ten
theorem OMA.solution : OMA.R_arxiv_2504_12095_R1_H2_R2_H2_R1_H3_R1_H3_R1.H1 := by
  intro n inst G col Part b free
  have hb : b = boundary G := by
    funext V
    unfold b boundary nbr
    refine sum_congr rfl ?_
    intro x _
    congr 1
    ext y
    simp
  rw [hb]
  intro reg no
  change long G 4 at no
  intro disconnected absent q linked low
  have bad : ¬ SplitFactor G := fun h => h.elim disconnected absent
  intro six T t u c bounds
  let F := univ.filter (fun V : Finset (Fin n) => 15 ≤ V.card ∧ 15 ≤ Vᶜ.card)
  have ok : T ∈ F := mem_filter.mpr ⟨mem_univ _,t,u⟩
  obtain ⟨A,m,l⟩ := exists_min_image F (boundary G) (show F.Nonempty from ⟨_,ok⟩)
  obtain ⟨s,r⟩ := (mem_filter.mp m).2
  have low := (l T ok).trans c
  have lc : boundary G Aᶜ ≤ 12 := by rwa [Fourteen.complement]
  have lb := big col reg no (D:=Aᶜ) (X:=Aᶜ) ⟨Subset.rfl,r,lc⟩
  have best (V : Finset (Fin n)) (a : 15 ≤ V.card) (b : 15 ≤ Vᶜ.card) :=
    l V (mem_filter.mpr ⟨mem_univ _,a,b⟩)

  obtain ⟨D,X,sur⟩ := Descent.descendFrom col reg no bad six s (Ten.linkedMin s lb best) r low
  have estimates : Descent.Bound18 G col := by
    intro A S W i j anc sx ne sa ra off
    have dark {B : Finset (Fin n)} (h : ¬ Mixed.Light G col B) :
        ¬ ∃ T : Finset (Fin n), (T.card = 10 ∧
          (∃ (_ : NeZero 10) (f : Fin 10 ↪ Fin n), T=univ.image f ∧ ∀ i, G.Adj (f i) (f (i+1))) ∧
          (∀ x ∈ T, (G.neighborSet x \ (T : Set (Fin n))).ncard = 1) ∧
          ∀ {x y z}, G.Adj x y → G.Adj x z → ¬(x ∈ T ↔ y ∈ T) → ¬(x ∈ T ↔ z ∈ T) → y=z) ∧
          T ⊆ B ∧ ∀ i, 3 ≤ (roots G col i T ∩ B).card := by
      rintro ⟨T,⟨sz,ring,out,ind⟩,sub,count⟩
      exact h ⟨T,⟨sz,ring,out,ind⟩,sub,count⟩
    have v := bounds A S W i j ⟨anc.size,anc.ring,anc.out,anc.indep⟩ sx ne sa ra off
    exact fun spread dr sw => v spread (dark dr) (fun x xw adj => dark (sw x xw adj))
  have a := sur.core.start
  exact ⟨D,X,a.top.good,a.top.linked,a.top.least,a.base,a.long12,a.prev,sur.core.q,
    sur.core.large,sur.core.least,sur.lo,sur.hi,sur.far estimates reg no bad⟩
end
