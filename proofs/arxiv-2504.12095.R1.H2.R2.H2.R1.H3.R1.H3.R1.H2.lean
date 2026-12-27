import OMAReductions.R_arxiv_2504_12095_R1_H2_R2_H2_R1_H3_R1_H3_R1

-- Credit: @ArneDeutsch
/-!
# Order bounds from a marked cycle of length fourteen

Part 2 of the descent from a cut of size at most twelve.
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
end Grove
end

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
end Force
namespace Force
open SimpleGraph Classical _root_.Direct20.FourCut
variable {n : ℕ} {S X Y Z W : Finset (Fin n)} {G : SimpleGraph (Fin n)}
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
end Direct20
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

-- Exits10
noncomputable section
namespace Ten
open Finset SimpleGraph Classical Grove Alpine
variable {n : ℕ} {G : SimpleGraph (Fin n)} {D X A N Z : Finset (Fin n)} {x y : Fin n}
def exits (G : SimpleGraph (Fin n)) (X : Finset (Fin n)) :=
  X.filter (fun v => 0 < (nbr G Xᶜ v).card)
lemma degreeOut (reg : ∀ x, (G.neighborSet x).ncard = 3) (m : x ∈ exits G X) :
    (nbr G X x).card ≤ 2 := by
  have := (mem_filter.mp m).2
  have := degreeSplit reg X x
  omega
end Ten
end

-- Induction15
noncomputable section
namespace Mixed
open Finset SimpleGraph Classical Grove Alpine Canopy Ten
variable {n P p : ℕ} {G : SimpleGraph (Fin n)} {D X Y : Finset (Fin n)}
def Light (G : SimpleGraph (Fin n)) (col : G.Coloring (Fin 2)) (X : Finset (Fin n)) :=
  ∃ S, Anchored G S 5 ∧ S ⊆ X ∧ ∀ i, 3 ≤ (roots G col i S ∩ X).card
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
def rot (z : Wheel V) (i : Fin 10) : Wheel V := fun j => z (i+j)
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
def others (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (p : Route n 5) :=
  (paths G A 5).filter (fun q => ends p = ends q ∧ p ≠ q)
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
end Path15
end

-- TrailPack
noncomputable section
namespace Path15
open Finset SimpleGraph Classical Grove
variable {n k : ℕ} {G : SimpleGraph (Fin n)} {A : Finset (Fin n)} {b : Bool} {x y s : ℤ}
def targets (G : SimpleGraph (Fin n)) (col : G.Coloring (Fin 2)) (A : Finset (Fin n)) :=
  (A ×ˢ A).filter (fun u => col u.1 ≠ col u.2)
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
end Path15
end

-- Swell
noncomputable section
namespace Mixed
open Finset SimpleGraph Classical Grove Alpine Canopy Ten
variable {n k : ℕ} {G : SimpleGraph (Fin n)} {D X W S : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i : Fin 2}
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
end Mixed
end

-- CasesG
noncomputable section
namespace Mixed
open Finset SimpleGraph Classical Grove Alpine Canopy Ten
variable {n k : ℕ} {G : SimpleGraph (Fin n)} {D X W S : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i : Fin 2}
variable {B A R F : Finset (Fin n)} {j : Fin 2}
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
end Mixed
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
end Mixed
end
noncomputable section
namespace Descent
open Finset SimpleGraph Classical Grove Alpine Canopy Ten Direct20
variable {n : ℕ} {G : SimpleGraph (Fin n)} {D B Y S T U X A V : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i j : Fin 2}
variable {k d : ℕ}
end Descent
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
set_option maxHeartbeats 1800000 in
lemma inner_of_all (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (am : x ∈ A) (all : ∀ v, G.Adj x v → v ∈ A) : x ∈ Grove.inner G A := by
  apply mem_filter.mpr
  refine ⟨am,le_antisymm (smallNbr reg A x) ?_⟩
  rw [← Grove.degree reg x]
  exact card_le_card fun v m => mem_filter.mpr ⟨all _ (mem_filter.mp m).2,(mem_filter.mp m).2⟩
set_option maxHeartbeats 1800000 in
lemma fill (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (anc : Anchored G S 7) (sx : S ⊆ Grove.inner G W)
    (sa : S ⊆ A) (sm : x ∈ S) :
    ∃ t ∈ W, G.Adj x t ∧ x ∈ Grove.inner G (insert t A) := by
  have one : (nbr G Sᶜ x).card = 1 := by
    rw [← Set.ncard_coe_finset,show (↑(nbr G Sᶜ x) : Set (Fin n)) =
      G.neighborSet x \ (S : Set (Fin n)) by ext;simp [nbr,and_comm],anc.out _ sm]
  obtain ⟨t,m⟩ := card_pos.mp (by omega : 0 < (nbr G Sᶜ x).card)
  have tw : t ∈ W := by
    by_contra h
    have low : 0 < (nbr G Wᶜ x).card := card_pos.mpr ⟨t,mem_filter.mpr ⟨mem_compl.mpr h,(mem_filter.mp m).2⟩⟩
    have := degreeSplit reg W x
    have := (mem_filter.mp (sx sm)).2
    omega
  refine ⟨t,tw,(mem_filter.mp m).2,inner_of_all reg (mem_insert_of_mem (sa sm)) ?_⟩
  intro v e
  by_cases q : v ∈ S
  · exact mem_insert_of_mem (sa q)
  have eq := card_le_one.mp one.le v (mem_filter.mpr ⟨mem_compl.mpr q,e⟩) t m
  exact mem_insert.mpr (.inl eq)
set_option maxHeartbeats 1800000 in
lemma insideOpp (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (sa : S ⊆ A) (ra : roots G col i S ⊆ A)
    (xs : x ∈ S) (neq : col x ≠ i) : x ∈ Grove.inner G A := by
  apply inner_of_all reg (sa xs)
  intro v e
  by_cases q : v ∈ S
  · exact sa q
  exact ra (mem_filter.mpr ⟨mem_compl.mpr q,by have := col.valid e;omega,
    fun z => mem_compl.mp (z x e.symm) xs⟩)
set_option maxHeartbeats 1800000 in
lemma fourth (a b : Fin 14) (lim : (b-a).val ≤ 4) {n : ℕ} (f : Fin 14 ↪ Fin n)
    (r : Fin n) (m : r ∈ arcSet f a b) :
    r=f a ∨ r=f (a+1) ∨ r=f (a+2) ∨ r=f (a+3) ∨ r=f (a+4) := by
  unfold arcSet at m
  have de : (fun a b : Fin n => Classical.propDecidable (a = b)) = instDecidableEqFin n := Subsingleton.elim _ _
  rw [de] at m
  obtain ⟨s,_,rfl⟩ := mem_image.mp m
  let t : Fin 14 := ⟨s.val,by omega⟩
  change f (a + t) = f a ∨ f (a+t)=f (a+1) ∨ f (a+t)=f (a+2) ∨ f (a+t)=f (a+3) ∨ f (a+t)=f (a+4)
  have e : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by
    have : t.val ≤ 4 := by change s.val ≤ 4;omega
    omega
  rcases e with h|h|h|h|h <;> simp [h]
set_option maxHeartbeats 1800000 in
lemma shortArc (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (no : long G 4) (dark : SwellOne G col A W)
    (anc : Anchored G S 7) (sx : S ⊆ Grove.inner G W)
    (sa : S ⊆ A) (ra : roots G col i S ⊆ A)
    (center : x ∈ Grove.inner G A) (ya : y ∈ A) (za : z ∈ A)
    (ua : u ∈ A) (va : v ∈ A)
    (cy : col y = i) (cz : col z = i) (cu : col u ≠ i) (cv : col v ≠ i)
    (full : y ∈ Grove.inner G A ∨ z ∈ Grove.inner G A)
    (mem : ∀ r, f r ∈ S)
    (p : Meeting (k:=7) G Sᶜ f a b y z [y,u,x] [z,v,x] 2 2) :
    6 ≤ (b-a).val := by
  by_contra! h
  have e0 := col.valid p.first
  have e1 := col.valid (p.cyc a)
  have e2 := col.valid (p.cyc (a+1))
  have e3 := col.valid (p.cyc (a+2))
  have e4 := col.valid (p.cyc (a+3))
  have e5 := col.valid (p.cyc (a+4))
  rw [add_assoc,show (1:Fin 14)+1=2 by decide] at e2
  rw [add_assoc,show (2:Fin 14)+1=3 by decide] at e3
  rw [add_assoc,show (3:Fin 14)+1=4 by decide] at e4
  rw [add_assoc,show (4:Fin 14)+1=5 by decide] at e5
  have small : (b-a).val ≤ 4 := by
    by_contra! n
    have eq : b = a+5 := by
      have u : b-a = 5 := Fin.ext (by omega)
      exact (sub_eq_iff_eq_add'.mp u)
    have h := col.valid p.second
    rw [eq] at h;omega
  have de : (fun a b : Fin n => Classical.propDecidable (a = b)) = instDecidableEqFin n := Subsingleton.elim _ _
  have len : (arcSet f a b).card ≤ 5 := by
    unfold arcSet
    rw [de]
    exact card_image_le.trans (by simp;omega)
  have ext : ([y,u,x].toFinset ∪ [z,v,x].toFinset).card ≤ 5 := by
    have m := card_union_add_card_inter [y,u,x].toFinset [z,v,x].toFinset
    have low : 0 < ([y,u,x].toFinset ∩ [z,v,x].toFinset).card := card_pos.mpr ⟨x,by simp⟩
    have := List.toFinset_card_le [y,u,x]
    have := List.toFinset_card_le [z,v,x]
    simp only [List.length_cons,List.length_nil] at *
    omega
  obtain ⟨m,le,⟨j,eq⟩,ring⟩ := Grove.cycle col
    (arcCycle p.cyc p.diff p.dis p.left p.right p.first p.second p.route₁ p.route₂ p.eq)
  rw [de] at le ring
  have := card_union_le (arcSet f a b) ([y,u,x].toFinset ∪ [z,v,x].toFinset)
  have low : 8 < m := lt_of_not_ge (fun e => no _ _ e ring)
  rw [show m=2*5 by omega] at ring
  obtain ⟨C,c,d⟩ := anchor reg (by omega) ring
    (fun t w => by by_contra! p;exact no _ _ (by omega : t ≤ 2*4) w)
  obtain ⟨t,tw,et,one⟩ := fill reg anc sx sa (mem (a+1))
  let P := insert t A
  have ap : A ⊆ P := subset_insert _ _
  have extmem {r : Fin n} (q : r ∈ [y,u,x].toFinset ∪ [z,v,x].toFinset) :
      r=y ∨ r=u ∨ r=x ∨ r=z ∨ r=v := by simp at q;tauto
  have cp : C ⊆ P := by
    intro r h
    apply ap
    rcases mem_union.mp (c h) with l|l
    · unfold arcSet at l
      rw [de] at l
      obtain ⟨b,_,rfl⟩ := mem_image.mp l
      exact sa (mem _)
    · have xx := (mem_filter.mp center).1; rcases extmem l with rfl|rfl|rfl|rfl|rfl <;> assumption
  refine dark t tw ⟨_,sa (mem _),et⟩ ⟨C,d,cp,Mixed.fewmissing reg col d cp ?_⟩
  intro k
  let J := C.filter fun r => r ∈ Ten.exits G P ∧ col r ≠ k
  have cover (r) (rm : r ∈ J) : (r=f (a+3) ∨ r=y ∨ r=u ∨ r=z ∨ r=v) ∧ col r ≠ k ∧
      r ∉ Grove.inner G A := by
    obtain ⟨cm,ex,neq⟩ := mem_filter.mp rm
    have low := degreeOut reg ex
    have off : r ∉ Grove.inner G A := by
      intro inn
      have := (mem_filter.mp inn).2
      have high := card_le_card (filter_subset_filter (G.Adj r) ap)
      change (nbr G A r).card ≤ (nbr G P r).card at high
      omega
    refine ⟨?_,neq,off⟩
    rcases mem_union.mp (c cm) with arc|other
    · rcases fourth a b (by omega) f r arc with h|h|h|h|h
      · subst r; exact (off (insideOpp reg sa ra (mem _) (by omega))).elim
      · subst r; have m : (nbr G P (f (a+1))).card = 3 := (mem_filter.mp one).2;omega
      · subst r; exact (off (insideOpp reg sa ra (mem _) (by omega))).elim
      · exact .inl h
      · subst r; exact (off (insideOpp reg sa ra (mem _) (by omega))).elim
    · rcases extmem other with h|h|h|h|h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact (off (h.symm ▸ center)).elim
      · exact .inr (.inr (.inr (.inl h)))
      · exact .inr (.inr (.inr (.inr h)))
  change J.card ≤ 2
  by_cases eq : k=i
  · have s : J ⊆ {u,v} := by
      intro r h
      obtain ⟨p,q,_⟩ := cover r h
      simp only [mem_insert,mem_singleton]
      rcases p with h|h|h|h|h <;> subst r <;> first | omega | simp
    exact (card_le_card s).trans card_le_two
  · let r := if y ∈ Grove.inner G A then z else y
    have s : J ⊆ {f (a+3),r} := by
      intro w h
      obtain ⟨p,q,o⟩ := cover w h
      simp only [mem_insert,mem_singleton,r]
      rcases p with h|h|h|h|h
      · exact .inl h
      · subst w;rw [if_neg o];simp
      · subst w;omega
      · subst w;rw [if_pos (full.resolve_right o)];simp
      · subst w;omega
    exact (card_le_card s).trans card_le_two
end ExteriorFinal
end

-- WSingle
noncomputable section
namespace Mixed
open ExteriorFinal Finset SimpleGraph Classical Grove Alpine Canopy Ten
variable {n k : ℕ} {G : SimpleGraph (Fin n)} {D X W S : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i : Fin 2}
variable {x y u v z w a b : Fin n} {F A P : Finset (Fin n)}
variable {R : Finset (Fin n)} {j : Fin 2}
set_option maxHeartbeats 1300000 in
lemma classGap {r s t : Fin 14} (p : 6 ≤ (s-r).val) (q : 6 ≤ (t-r).val)
    (u : 6 ≤ (r-s).val) (v : 6 ≤ (r-t).val) (h : 4 ≤ (s-t).val) (g : 4 ≤ (t-s).val) :
    False := by
  have a : r ≠ s := by intro e;subst r;simp at p
  have b : r ≠ t := by intro e;subst r;simp at q
  have := Grove.gaps r s a
  have := Grove.gaps r t b
  rcases le_total (s-r) (t-r) with l|l
  · have eq : t-s = t-r-(s-r) := (sub_sub_sub_cancel_right _ _ _).symm
    rw [eq,Fin.sub_val_of_le l] at g
    omega
  · have eq : s-t = s-r-(t-r) := (sub_sub_sub_cancel_right _ _ _).symm
    rw [eq,Fin.sub_val_of_le l] at h
    omega
set_option maxHeartbeats 1300000 in
lemma ShoreParts.single (s : ShoreParts G col i j S R A F 7)
    (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (no : long G 4) (dark : SwellOne G col X W)
    (sx : S ⊆ Grove.inner G W) (sb : S ⊆ X) (rb : roots G col i S ⊆ X)
    (ax : A ⊆ X) (fx : F ⊆ X)
    (xa : x ∈ A) (h : 2 < reach G R F x) (yr : y ∈ R) (via : 0 < count2 G F y x) :
    (nbr G F y).card ≤ 1 := by
  by_contra! tall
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
      4 ≤ (pos z l - pos y m).val ∧
        (y ∈ Grove.inner G X ∨ z ∈ Grove.inner G X → 6 ≤ (pos z l - pos y m).val) := by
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
    have hit : Meeting G Sᶜ f (pos y m) (pos z l) y z [y,u,x] [z,v,x] 2 2 :=
      ⟨cyc,diff,out,mem_compl.mpr ey,mem_compl.mpr ez,a,b,p,q,rfl⟩
    refine ⟨by have := hit.girth col no;omega,fun full => ?_⟩
    exact shortArc reg no dark s.cycle sx sb rb center (rb (root m)) (rb (root l))
      (fx uf) (fx vf) (root_mem (root m)).2.1 (root_mem (root l)).2.1
      (by rw [s.right _ uf];exact s.other.symm)
      (by rw [s.right _ vf];exact s.other.symm) full mem hit
  have ly : y ∈ L := mem_filter.mpr ⟨yr,via⟩
  have full : y ∈ Grove.inner G X := by
    have d : Disjoint S F := s.off.mono_right subset_union_right
    have e := nb_union G y d
    have some : 0 < (nbr G S y).card := card_pos.mpr
      ⟨_,mem_filter.mpr ⟨mem (pos y ly),(edge y ly).symm⟩⟩
    have bound : (nbr G (S ∪ F) y).card ≤ (nbr G X y).card :=
      card_le_card (filter_subset_filter _ (union_subset sb fx))
    exact mem_filter.mpr ⟨rb (root ly),le_antisymm (smallNbr reg X y) (by omega)⟩
  have big : 1 < (L.erase y).card := by rw [card_erase_of_mem ly];omega
  obtain ⟨z,zm,t,tm,ne⟩ := one_lt_card.mp big
  obtain ⟨zy,zl⟩ := mem_erase.mp zm
  obtain ⟨ty,tl⟩ := mem_erase.mp tm
  exact classGap ((gap ly zl zy.symm).2 (.inl full)) ((gap ly tl ty.symm).2 (.inl full))
    ((gap zl ly zy).2 (.inr full)) ((gap tl ly ty).2 (.inr full))
    (gap tl zl ne.symm).1 (gap zl tl ne).1
end Mixed
end

-- SevenTree
noncomputable section
namespace Mixed
open Finset SimpleGraph Classical Grove Alpine Canopy Ten
variable {n : ℕ} {G : SimpleGraph (Fin n)} {S R A F : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i j : Fin 2}
set_option maxHeartbeats 1300000 in
lemma Safe.eightEdges (s : Safe G) (a : A.card = 7) (f : F.card = 8)
    (two : ∀ b ∈ F, (nbr G A b).card = 2) (x) (m : x ∈ A) :
    2 ≤ reach G A F x := by
  let B := A.erase x
  have num : B.card = 6 := by unfold B;rw [card_erase_of_mem m,a]
  have axis := s.axis B F
  rw [num] at axis
  have low : 7 ≤ Pairs G B F 2 → False := by omega
  by_contra! thin
  have eq : reach G A F x = (nbr G F x).card := by
    rw [reach_sum,nbr,card_filter]
    refine sum_congr rfl fun b bm => ?_
    rw [asLeft m, two b bm,adj_comm]
  have many : F \ nbr G F x ⊆ F.filter (fun b => (nbr G B b).card = 2) := by
    intro b l
    obtain ⟨bf,o⟩ := mem_sdiff.mp l
    have e : nbr G B b = nbr G A b := by
      ext z
      simp only [nbr,B,mem_filter,mem_erase]
      exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨fun q => o (mem_filter.mpr
        ⟨bf,q ▸ h.2.symm⟩),h.1⟩,h.2⟩⟩
    exact mem_filter.mpr ⟨bf,e.symm ▸ two b bf⟩
  have sz := card_sdiff_add_card_eq_card (show nbr G F x ⊆ F from filter_subset _ _)
  apply low
  exact le_trans (by omega) (card_le_card many)
set_option maxHeartbeats 1300000 in
theorem Safe.sevenTree (s : Safe G) (h : ShoreParts G col i j S R A F 7)
    (a : A.card = 7) (f : F.card = 8) (m : cross G F R = 8)
    (_l : cross G F A = 16) (q : Pairs G A F 2 = 8) : False := by
  have two : ∀ b ∈ F, (nbr G A b).card = 2 := by
    have e : F.filter (fun b => (nbr G A b).card = 2) = F :=
      eq_of_subset_of_card_le (filter_subset _ _) (by unfold Pairs at q;omega)
    exact fun b bf => (mem_filter.mp (e.symm ▸ bf : b ∈ F.filter _)).2
  have sz : R.card = 7 := by rw [h.eq];exact Direct20.rootCount col i s.reg h.cycle
  obtain ⟨x,xr,big⟩ : ∃ x ∈ R, 2 ≤ (nbr G F x).card := by
    by_contra! sm
    rw [swapCross] at m
    have d : cross G R F ≤ ∑ _x ∈ R, (1:ℕ) := sum_le_sum fun x u => by have := sm x u;omega
    simp [sz,m] at d
  have t := s.row x F A A
  have r : 2*(nbr G F x).card = reach G A F x := by
    rw [reach_sum,nbr,card_filter,mul_sum]
    refine sum_congr rfl fun b bf => ?_
    have nx : x ∉ nbr G A b := fun y => disjoint_left.mp h.adj xr (mem_filter.mp y).1
    rw [fan_eq,erase_eq_of_notMem nx,two b bf]
    split <;> simp
  have low : 2*reach G A F x ≤ ∑ z ∈ A, count2 G F x z * reach G A F z := by
    rw [reach,mul_sum]
    refine sum_le_sum fun z za => ?_
    rw [count_sym,mul_comm]
    exact Nat.mul_le_mul_left _ (s.eightEdges a f two z za)
  have reduce : (∑ z ∈ A, ∑ b ∈ F, hop G x z b * fan G A z b) ≤ reach G A F x := by
    refine sum_le_sum fun z za => ?_
    rw [count_sym]
    refine sum_le_sum fun b bf => ?_
    rw [asLeft za,two b bf]
    split <;> simp
  omega
end Mixed
end

-- WLimit
noncomputable section
namespace Mixed
open ExteriorFinal Finset SimpleGraph Classical Grove Alpine Canopy Ten Direct20
variable {n : ℕ} {G : SimpleGraph (Fin n)} {D B Y S T U X A V Z W : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i j : Fin 2}
variable {R P F : Finset (Fin n)}
set_option maxHeartbeats 2200000 in
lemma reachLe (s : ShoreParts G col i j S R A F 7) (sub : P ⊆ F)
    {x} (xa : x ∈ A) :
    reach G R P x ≤ (nbr G P x).card := by
  rw [reach_sum];unfold nbr;rw [card_filter]
  refine sum_le_sum fun b m => ?_
  have := s.few _ (sub m)
  rw [s.asRoot xa,adj_comm]
  split_ifs <;> omega
set_option maxHeartbeats 2200000 in
lemma ShoreParts.limit (s : ShoreParts G col i j S R A F 7)
    (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (no : long G 4) (dark : SwellOne G col X W)
    (sx : S ⊆ Grove.inner G W) (sb : S ⊆ X) (rb : roots G col i S ⊆ X)
    (ax : A ⊆ X) (fx : F ⊆ X) (many : 8 ≤ cross G F R) :
    (∑ x ∈ A, reach G R F x) ≤ 2*A.card + 2 := by
  let L := R.filter fun y => (nbr G F y).card ≤ 1
  let P := F.filter fun b => 0 < (nbr G L b).card
  let Q := A.filter fun x => 2 < reach G R F x
  have bound : L.card ≤ 6 := by
    have sz : R.card = 7 := by rw [s.eq]; exact rootCount col i reg s.cycle
    by_contra! h
    have eq : L = R := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
    rw [swapCross,←eq] at many;rw [←eq] at sz
    have z : cross G L F ≤ L.card := by
      simpa [cross] using sum_le_sum (s:=L) (fun x m => (mem_filter.mp m).2)
    omega
  have tiny : P.card ≤ 6 := by
    have z : P.card ≤ cross G P L := by
      simpa [cross] using sum_le_sum (s:=P) (fun x m => show 1 ≤ (nbr G L x).card from (mem_filter.mp m).2)
    rw [swapCross] at z
    have u : cross G L F ≤ L.card := by
      simpa [cross] using sum_le_sum (s:=L) (fun x m => (mem_filter.mp m).2)
    have := crossSub G (Subset.refl L) (show P ⊆ F from filter_subset _ _)
    omega
  have big (x) (m : x ∈ Q) : 3 ≤ (nbr G P x).card := by
    obtain ⟨xa,h⟩ := mem_filter.mp m
    apply le_trans h
    refine le_trans ?_ (reachLe s (filter_subset _ _) xa)
    unfold reach
    apply sum_le_sum
    intro y yr
    unfold count2
    rw [sum_filter]
    refine sum_le_sum fun b bf => ?_
    by_cases q : 0 < hop G y x b
    · have ly := s.single reg no dark sx sb rb ax fx xa h yr (cpos.mpr ⟨b,bf,q⟩)
      have good := card_pos.mpr (show (nbr G L b).Nonempty from
        ⟨y,mem_filter.mpr ⟨mem_filter.mpr ⟨yr,ly⟩,(hop_pos.mp q).1.symm⟩⟩)
      rw [if_pos good]
    split <;> omega
  have small : Q.card ≤ 2 := by
    by_contra! h
    obtain ⟨U,uq,len⟩ := exists_subset_card_eq (by omega : 3 ≤ Q.card)
    have ua : U ⊆ A := uq.trans (filter_subset _ _)
    have pf : P ⊆ F := filter_subset _ _
    have dis : Disjoint U P := disjoint_left.mpr fun x u p =>
      s.other ((s.left x (ua u)).symm.trans (s.right x (pf p)))
    have e : 3*U.card ≤ cross G U P := by
      simpa [cross,mul_comm] using sum_le_sum (s:=U) (fun x m => big x (uq m))
    have low := joinCut16 reg dis
    rw [monoCost reg U (col:=col) (i:=i) (fun x m => s.left _ (ua m)),
        monoCost reg P (col:=col) (i:=j) (fun x m => s.right _ (pf m))] at low
    have sz := card_union_of_disjoint dis
    have rest : (U ∪ P).card + 2 ≤ boundary G (U ∪ P) := by
      apply forest_cut reg (by omega) (by omega)
      intro B sub _
      have := card_le_card sub
      by_contra clash
      obtain ⟨m,le,⟨j,eq⟩,ring⟩ := Grove.cycle col clash
      exact no B m (by omega) ring
    omega
  refine le_trans ?_ (Nat.add_le_add_left small (2*A.card))
  rw [show 2*A.card = ∑ _x ∈ A, (2:ℕ) by simp [mul_comm],show Q = A.filter _ from rfl,
    card_filter,←sum_add_distrib]
  apply sum_le_sum
  intro x m
  have := (reachLe s (Subset.refl F) m).trans (smallNbr reg F x)
  split <;> omega
set_option maxHeartbeats 2200000 in
set_option maxHeartbeats 4500000 in
lemma finalRows {a b l m q t : ℕ}
    (small : a+b ≤ 16) (cheap : 21+3*(a+b) ≤ 18+2*(m+l))
    (h : m+t ≤ b) (d : l ≤ 3*a) (r : l ≤ b+q+2*t)
    (cap : q+t ≤ b)
    (proj : 10*q+24*t ≤ a*a+5*a)
    (label : 4*(l+2*m)+21 ≤ 49+6*a+8*b+4*t)
    (tight : 8 ≤ m → l+2*m ≤ 2*a+2*b+t+2) :
    a = 7 ∧ b = 8 ∧ m = 8 ∧ l = 16 ∧ q = 8 := by
  have u : a ≤ 7 := by omega
  interval_cases e : a <;> omega
set_option maxHeartbeats 2200000 in
theorem wideThirtyEight (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (no : long G 4) (dark : SwellOne G col X W)
    (anc : Anchored G S 7) (sx : S ⊆ Grove.inner G W)
    (ne : i ≠ j) (sb : S ⊆ X) (rb : roots G col i S ⊆ X)
    (off : Disjoint X (roots G col j S))
    (spread : ∀ x ∈ X, x ∉ S → (nbr G (roots G col i S) x).card ≤ 1)
    (cheap : boundary G X ≤ 18) : 38 ≤ X.card := by
  obtain ⟨R,A,F,h,size,cut,ab,fb⟩ := partitionPlus reg anc ne sb rb off spread
  have safe : Safe G := ⟨reg,forest_of_no_ring col (no univ)⟩
  have proj := safe.axis A F
  have dual := safe.dual h
  have l := h.rootLow reg
  obtain ⟨p,q,r,c⟩ := h.units reg
  by_contra! less
  obtain ⟨a,b,m,d,u⟩ := finalRows (by omega) (by omega) p q r c (by omega) (by omega)
    (fun z => by have := h.limit reg no dark sx sb rb ab fb z;omega)
  exact safe.sevenTree h a b m d u
end Mixed
end

-- WMarks
noncomputable section
namespace Shore18
open Finset SimpleGraph Classical Grove Alpine Canopy Ten Direct20 Path15
variable {n k : ℕ} {G : SimpleGraph (Fin n)} {D B Y S T U X A V Z W : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i j : Fin 2} {x y z u v : Fin n}
structure Local (G : SimpleGraph (Fin n)) (col : G.Coloring (Fin 2)) (i : Fin 2)
    (A S W : Finset (Fin n)) : Prop where
  reg : ∀ x, (G.neighborSet x).ncard = 3
  no : long G 4
  anc : Anchored G S 7
  sx : S ⊆ Grove.inner G W
  sa : S ⊆ A
  ra : roots G col i S ⊆ A
  off : ∀ j, i ≠ j → Disjoint A (roots G col j S)
  spread : ∀ x ∈ A, x ∉ S → (nbr G (roots G col i S) x).card ≤ 1
  dark : ¬ Mixed.Light G col A
  swell : ExteriorFinal.SwellOne G col A W
variable (r : Local G col i A S W)
include r
set_option maxHeartbeats 1500000 in
lemma Local.sdegree (m : x ∈ S) : (nbr G S x).card = 2 := by
  have one : (nbr G Sᶜ x).card = 1 := by
    rw [← Set.ncard_coe_finset,show (↑(nbr G Sᶜ x) : Set (Fin n)) =
      G.neighborSet x \ (S : Set (Fin n)) by ext;simp [nbr,and_comm],r.anc.out _ m]
  have := degreeSplit r.reg S x
  omega
set_option maxHeartbeats 1500000 in
lemma Local.onlyS (m : x ∈ S) (c : col x = i) (a : y ∈ A) (e : G.Adj x y) :
    y ∈ S := by
  by_contra h
  exact disjoint_left.mp (r.off (col y) (c ▸ col.valid e)) a
    (mem_filter.mpr ⟨mem_compl.mpr h,rfl,fun z => mem_compl.mp (z x e.symm) m⟩)
set_option maxHeartbeats 1500000 in
lemma Local.ad (m : x ∈ S) (c : col x = i) : (nbr G A x).card = 2 := by
  have eq : nbr G A x = nbr G S x := by
    apply Subset.antisymm _ (filter_subset_filter _ r.sa)
    exact fun y u => mem_filter.mpr ⟨r.onlyS m c (mem_filter.mp u).1 (mem_filter.mp u).2,(mem_filter.mp u).2⟩
  rw [eq,r.sdegree m]
set_option maxHeartbeats 1500000 in
lemma Local.bd (m : x ∈ S) (c : col x ≠ i) : (nbr G A x).card = 3 :=
  (mem_filter.mp (ExteriorFinal.insideOpp r.reg r.sa r.ra m c)).2
set_option maxHeartbeats 1500000 in
lemma Local.noreturn (xs : x ∈ S) (xt : G.Adj x y) (yz : G.Adj y z)
    (zu : G.Adj z u) (uv : G.Adj u v) (vs : v ∈ S)
    (ya : y ∈ A) (za : z ∈ A) (ua : u ∈ A)
    (out : y ∉ S) (p : x ≠ z) (q : y ≠ u) : False := by
  have zo : z ∉ S := fun zm => p (r.anc.indep xt.symm yz
    (fun h => out (h.mpr xs)) (fun h => out (h.mpr zm)))
  have uo : u ∉ S := by
    intro um
    have ne : col x ≠ i := fun e => out (r.onlyS xs e ya xt)
    exact zo (r.onlyS um (by have := col.valid xt;have := col.valid yz;have := col.valid zu;omega) za zu.symm)
  have yr : y ∈ roots G col i S := by
    have := col.valid xt
    have ne : col x ≠ i := fun e => out (r.onlyS xs e ya xt)
    exact mem_filter.mpr ⟨mem_compl.mpr out,by omega,fun h => mem_compl.mp (h x xt.symm) xs⟩
  have ur : u ∈ roots G col i S := by
    have := col.valid uv
    have ne : col v ≠ i := fun e => uo (r.onlyS vs e ua uv.symm)
    exact mem_filter.mpr ⟨mem_compl.mpr uo,by omega,fun h => mem_compl.mp (h v uv) vs⟩
  exact q (card_le_one.mp (r.spread z za zo) y (mem_filter.mpr ⟨yr,yz.symm⟩) u (mem_filter.mpr ⟨ur,zu⟩))
end Shore18
end

-- ShoreRate
noncomputable section
namespace Shore18
open Finset Path15
abbrev Letter := Fin 12
abbrev Word (k : ℕ) := Seq Letter k
def ColorA (c : Letter) : Prop := c.val < 5 ∨ c = 10
instance (c : Letter) : Decidable (ColorA c) := by unfold ColorA; infer_instance
def valence (c : Letter) : ℤ :=
  if c=0 ∨ c=5 ∨ c=11 then 3 else if c=1 ∨ c=7 ∨ c=10 then 2 else
  if c=3 ∨ c=8 then 1 else 0
def value (c : Letter) : ℤ :=
  104076 - 145572 * (3-valence c) + (if c=10 then 37840 else 0) -
    (if ColorA c then 14112 else 0)
def Valid (c : Letter) : Prop := c ≠ 2 ∧ c ≠ 6
def Edge (x y : Letter) : Prop :=
  (ColorA x ↔ ¬ ColorA y) ∧ 1 ≤ valence x ∧ 1 ≤ valence y ∧
  (x=10 → y=11) ∧ (y=10 → x=11)
def Triple (x y z : Letter) : Prop :=
  2 ≤ valence y ∧ (y=11 → x=10 ∨ z=10) ∧ (x=11 → y≠10 → z≠11)
def Five (x y _z _t u : Letter) : Prop := x=11 → y≠10 → u≠11
def Good {k} (w : Word k) : Prop :=
  (∀ i, Valid (w i)) ∧
  (∀ i j, i.val+1=j.val → Edge (w i) (w j)) ∧
  (∀ i j l, i.val+1=j.val → j.val+1=l.val → Triple (w i) (w j) (w l)) ∧
  (∀ i j l m r, i.val+1=j.val → j.val+1=l.val → l.val+1=m.val → m.val+1=r.val →
      Five (w i) (w j) (w l) (w m) (w r))
def tally (w : Wheel Letter) (c : Letter) := (univ.filter fun i => w i=c).card
def Heavy (w : Wheel Letter) : Prop :=
  3 ≤ tally w 1 ∨ 3 ≤ tally w 7 ∨ 4 ≤ tally w 1 + tally w 10
def prevA {k} (w : Word k) : ℤ :=
  if 0 < k ∧ w ⟨k-1,by omega⟩=10 then 1 else 0
def credit (k : ℕ) (f g : Word k → ℤ) (w : Word k) : ℤ :=
  (valence (tip w) - (if k=0 then 0 else 1)) * f w +
  (if tip w=11 then 2-prevA w else 0) * g w
def arrive (k : ℕ) (f g : Word k → ℤ) (w : Word (k+1)) : ℤ :=
  f (trim w) + if tip (trim w)=11 ∧ tip w=10 then g (trim w) else 0
def input (k : ℕ) (f g : Word k → ℤ) (w : Word (k+1)) : ℤ :=
  2 * (arrive k f g w + arrive k f g (rev w))
def same (w u : Word 5) : Prop := w 0 = u 0 ∧ tip w = tip u
structure Rate where
  cost : (k : ℕ) → Word k → ℤ
  bonus : (k : ℕ) → Word k → ℤ
  extra : Word 5 → Word 5 → ℤ
  base : ∀ w : Word 0, Good w → value (w 0) ≤ credit 0 (cost 0) (bonus 0) w
  step : ∀ k ≤ 3, ∀ w : Word (k+1), Good w →
    input k (cost k) (bonus k) w ≤ 2*(credit (k+1) (cost (k+1)) (bonus (k+1)) w +
      credit (k+1) (cost (k+1)) (bonus (k+1)) (rev w)) + (if k%2=0 then 7280 else 0)
  one : ∀ w, Good w → input 4 (cost 4) (bonus 4) w ≤ 7280
  two : ∀ w u, Good w → Good u → same w u →
    input 4 (cost 4) (bonus 4) w + input 4 (cost 4) (bonus 4) u +
    extra w u + extra u w ≤ 7280
  three : ∀ w u v, Good w → Good u → Good v → same w u → same w v →
    valence (w 0) = 3 → valence (tip w) = 3 →
    input 4 (cost 4) (bonus 4) w + input 4 (cost 4) (bonus 4) u + input 4 (cost 4) (bonus 4) v +
    extra w u + extra u w + extra w v + extra v w + extra u v + extra v u ≤ 7280
  rotation : ∀ z : Wheel Letter, (∀ i, Good (forth (rot z i))) → Heavy z →
    0 ≤ ∑ i : Fin 10, extra (forth (rot z i)) (back (rot z i))
end Shore18
end

-- WTag
noncomputable section
namespace Shore18
open Finset SimpleGraph Classical Grove Alpine Canopy Ten Direct20 Path15
variable {n k : ℕ} {G : SimpleGraph (Fin n)} {D B Y S T U X A V Z W : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i j : Fin 2} {x y z u v : Fin n}
def tag (col : G.Coloring (Fin 2)) (i : Fin 2) (A S : Finset (Fin n)) (x : Fin n) : Letter :=
  if x ∈ S then (if col x = i then 10 else 11)
  else if col x = i then
    (if (nbr G A x).card = 3 then 0 else if (nbr G A x).card = 2 then 1 else
     if (nbr G A x).card = 1 then 3 else 4)
  else
    (if (nbr G A x).card = 3 then 5 else if (nbr G A x).card = 2 then 7 else
     if (nbr G A x).card = 1 then 8 else 9)
set_option maxHeartbeats 1500000 in
lemma validTag : Valid (tag col i A S x) := by
  unfold tag Valid;split_ifs <;> decide
set_option maxHeartbeats 1500000 in
lemma color : ColorA (tag col i A S x) ↔ col x = i := by
  unfold tag;split_ifs <;> simp_all [ColorA]
set_option maxHeartbeats 1500000 in
lemma ten : tag col i A S x = 10 ↔ x ∈ S ∧ col x = i := by
  unfold tag;split_ifs <;> simp_all
set_option maxHeartbeats 1500000 in
lemma eleven : tag col i A S x = 11 ↔ x ∈ S ∧ col x ≠ i := by
  unfold tag;split_ifs <;> simp_all
variable (r : Local G col i A S W)
include r
set_option maxHeartbeats 1500000 in
lemma Local.val : valence (tag col i A S x) = ((nbr G A x).card : ℤ) := by
  by_cases xs : x ∈ S
  · by_cases c : col x = i
    · rw [ten.mpr ⟨xs,c⟩,r.ad xs c];rfl
    rw [eleven.mpr ⟨xs,c⟩,r.bd xs c];rfl
  have := smallNbr r.reg A x
  unfold tag
  rw [if_neg xs]
  interval_cases h : (nbr G A x).card <;> split <;> rfl
set_option maxHeartbeats 1500000 in
lemma Local.edge (a : x ∈ A) (b : y ∈ A) (h : G.Adj x y) :
    Edge (tag col i A S x) (tag col i A S y) := by
  have c := col.valid h
  unfold Edge
  rw [color,color,r.val,r.val,ten,eleven,ten,eleven]
  refine ⟨by omega,?_,?_,fun ⟨m,e⟩ => ⟨r.onlyS m e b h,by omega⟩,
    fun ⟨m,e⟩ => ⟨r.onlyS m e a h.symm,by omega⟩⟩
  · exact_mod_cast (card_pos.mpr (show (nbr G A x).Nonempty from ⟨y,mem_filter.mpr ⟨b,h⟩⟩) :
      1 ≤ (nbr G A x).card)
  · exact_mod_cast (card_pos.mpr (show (nbr G A y).Nonempty from ⟨x,mem_filter.mpr ⟨a,h.symm⟩⟩) :
      1 ≤ (nbr G A y).card)
set_option maxHeartbeats 1500000 in
lemma Local.triple (a : x ∈ A) (b : z ∈ A) (h : G.Adj x y) (l : G.Adj y z) (ne : x ≠ z) :
    Triple (tag col i A S x) (tag col i A S y) (tag col i A S z) := by
  have c := col.valid h
  have d := col.valid l
  unfold Triple
  simp only [r.val,ne_eq,ten,eleven]
  refine ⟨?_,?_,?_⟩
  · have e := one_lt_card.mpr (show ∃ r ∈ nbr G A y, ∃ t ∈ nbr G A y, r ≠ t from
      ⟨x,mem_filter.mpr ⟨a,h.symm⟩,z,mem_filter.mpr ⟨b,l⟩,ne⟩)
    omega
  · rintro ⟨m,n⟩
    by_cases q : x ∈ S
    · exact .inl ⟨q,by omega⟩
    by_cases p : z ∈ S
    · exact .inr ⟨p,by omega⟩
    exact (ne (r.anc.indep h.symm l (fun e => q (e.mp m)) (fun e => p (e.mp m)))).elim
  · rintro ⟨m,n⟩ t ⟨p,_⟩
    have q : y ∉ S := fun e => t ⟨e,by omega⟩
    exact ne (r.anc.indep h.symm l (fun e => q (e.mpr m)) (fun e => q (e.mpr p)))
set_option maxHeartbeats 1500000 in
lemma Local.good {p : Route n k} (h : Walks G A p) : Good (tag col i A S ∘ p) := by
  refine ⟨fun _ => validTag,fun a b e => r.edge (h.mem _) (h.mem _) (h.edge a b e),
    fun a b c e f => r.triple (h.mem _) (h.mem _) (h.edge a b e) (h.edge b c f)
      (h.step a c (by omega)),?_⟩
  intro a b c d t e f g j q l m
  obtain ⟨ma,na⟩ := eleven.mp q
  exact r.noreturn ma (h.edge a b e) (h.edge b c f) (h.edge c d g) (h.edge d t j) (eleven.mp m).1
    (h.mem _) (h.mem _) (h.mem _) (fun u => l (ten.mpr ⟨u,by have := col.valid (h.edge a b e);omega⟩))
    (h.step a c (by omega)) (h.step b d (by omega))
end Shore18
end

-- WHeavy
noncomputable section
namespace Shore18
open Finset SimpleGraph Classical Grove Alpine Canopy Ten Direct20 Path15
variable {n k : ℕ} {G : SimpleGraph (Fin n)} {D B Y S T U X A V Z W : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i j : Fin 2} {x y z u v : Fin n}
variable {w : Wheel (Fin n)} (r : Local G col i A S W)
include r
set_option maxHeartbeats 1500000 in
lemma Local.scar (a : Around G A w) (h : A ⊆ X) (t : Fin 10)
    (exc : w t ∈ Ten.exits G X) :
    (tag col i A S (w t) = 1 ∨ tag col i A S (w t) = 10) ∧ col (w t) = i ∨
    tag col i A S (w t) = 7 ∧ col (w t) ≠ i := by
  have eq : t-1+1=t := sub_add_cancel _ _
  have low := (r.triple (a.mem (t-1)) (a.mem (t+1))
    (show G.Adj (w (t-1)) (w t) by simpa [eq] using a.edge (t-1)) (a.edge t)
    (fun h => (show ∀ x : Fin 10,x-1 ≠ x+1 by decide) t (a.inj h))).1
  rw [r.val] at low
  have := degreeOut r.reg exc
  have high : (nbr G A (w t)).card ≤ (nbr G X (w t)).card :=
    card_le_card (filter_subset_filter _ h)
  have size : (nbr G A (w t)).card = 2 := by omega
  by_cases m : w t ∈ S
  · have c : col (w t) = i := by by_contra q;have := r.bd m q;omega
    exact .inl ⟨.inr (ten.mpr ⟨m,c⟩),c⟩
  by_cases c : col (w t) = i
  · exact .inl ⟨.inl (by simp [tag,m,c,size]),c⟩
  exact .inr ⟨by simp [tag,m,c,size],c⟩
set_option maxHeartbeats 1500000 in
lemma Local.heavy (a : Around G A w) : Heavy (tag col i A S ∘ w) := by
  let L (c : Letter) := univ.filter fun t => tag col i A S (w t) = c
  have pick : ∃ t : Fin 10, ∃ X, A ⊆ X ∧ ¬ Mixed.Light G col X ∧
      ((L 10).erase t).card = (L 10).card - 1 ∧
      (t ∈ L 10 → w t ∈ Grove.inner G X) := by
    rcases (L 10).eq_empty_or_nonempty with h|⟨t,m⟩
    · exact ⟨0,A,Subset.rfl,r.dark,by simp [h],by simp [h]⟩
    have d := (ten.mp (mem_filter.mp m).2).1
    obtain ⟨u,uw,e,g⟩ := ExteriorFinal.fill r.reg r.anc r.sx r.sa d
    exact ⟨t,insert u A,subset_insert _ _,r.swell u uw ⟨_,r.sa d,e⟩,card_erase_of_mem m,fun _ => g⟩
  obtain ⟨t,X,ax,dark,er,full⟩ := pick
  let C := univ.image w
  let f : Fin 10 ↪ Fin n := ⟨w,a.inj⟩
  have anchor : Anchored G C 5 := by
    obtain ⟨l,s⟩ := clean (f:=f) (S:=C) (by decide) r.reg a.edge
      (fun j h => by by_contra! p;exact r.no _ _ (by omega) h) rfl
    exact ⟨by simp [C,card_image_of_injective _ a.inj],⟨inferInstance,f,rfl,a.edge⟩,l,s⟩
  have cx : C ⊆ X := image_subset_iff.mpr (fun _ _ => ax (a.mem _))
  by_contra h
  change ¬ (3 ≤ (L 1).card ∨ 3 ≤ (L 7).card ∨ 4 ≤ (L 1).card + (L 10).card) at h
  refine dark ⟨C,anchor,cx,Mixed.fewmissing r.reg col anchor cx ?_⟩
  intro j
  let J := C.filter fun x => x ∈ Ten.exits G X ∧ col x ≠ j
  have cover : J ⊆ (if j=i then L 7 else (L 1 ∪ (L 10).erase t)).image w := by
    intro x m
    obtain ⟨c,e,p⟩ := mem_filter.mp m
    obtain ⟨u,_,rfl⟩ := mem_image.mp c
    refine mem_image.mpr ⟨u,?_,rfl⟩
    rcases r.scar a ax u e with ⟨q,d⟩|⟨q,d⟩
    · rw [if_neg (by omega)]
      rcases q with q|q
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,q⟩)
      have good : u ∈ L 10 := mem_filter.mpr ⟨mem_univ _,q⟩
      refine mem_union_right _ (mem_erase.mpr ⟨?_,good⟩)
      intro eq;subst u
      have := (mem_filter.mp (full good)).2
      have := degreeOut r.reg e
      omega
    rw [if_pos (by omega)]
    exact mem_filter.mpr ⟨mem_univ _,q⟩
  refine (card_le_card cover).trans (card_image_le.trans ?_)
  split
  · omega
  exact (card_union_le _ _).trans (by omega)
end Shore18
end

-- WBin
noncomputable section
namespace Shore18
open Finset SimpleGraph Classical Grove Alpine Canopy Ten Direct20 Path15
variable {n k : ℕ} {G : SimpleGraph (Fin n)} {D B Y S T U X A V Z W : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i j : Fin 2} {x y z u v : Fin n}
variable (r : Local G col i A S W)
include r
def pairedCost (col : G.Coloring (Fin 2)) (i : Fin 2) (A S : Finset (Fin n)) (P : Rate) (p q : Route n 5) :=
    P.extra (tag col i A S ∘ p) (tag col i A S ∘ q)
set_option maxHeartbeats 1500000 in
lemma Local.rotates (P : Rate) :
    0 ≤ ∑ z ∈ circles G A, pairedCost col i A S P (forth z) (back z) := by
  let F (z : Wheel (Fin n)) := pairedCost col i A S P (forth z) (back z)
  have h : 0 ≤ ∑ z ∈ circles G A, ∑ i : Fin 10, F (rot z i) :=
    sum_nonneg fun z m => P.rotation (tag col i A S ∘ z)
      (fun t => r.good ((mem_circles.mp m).spin t).first) (r.heavy (mem_circles.mp m))
  rw [sum_comm] at h
  simp_rw [rotate_sum] at h
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  change 0 ≤ ∑ z ∈ circles G A, F z
  omega
set_option maxHeartbeats 1500000 in
lemma Local.correction (P : Rate) :
    0 ≤ ∑ p ∈ paths G A 5, ∑ q ∈ others G A p, pairedCost col i A S P p q := by
  refine (r.rotates P).trans (le_of_eq ?_)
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
  refine ⟨arc p q,mem_circles.mpr (paired col r.no (mem_paths.mp a) (mem_paths.mp d) e f),?_⟩
  simp only [forth_arc,back_arc (p:=p) (q:=q) e]
def bundlePrice (col : G.Coloring (Fin 2)) (i : Fin 2) (A S : Finset (Fin n)) (P : Rate) (p : Route n 5) :=
    input 4 (P.cost 4) (P.bonus 4) (tag col i A S ∘ p) + ∑ q ∈ others G A p, pairedCost col i A S P p q
set_option maxHeartbeats 1500000 in
lemma Local.chargeBound (P : Rate) {u : Fin n × Fin n} :
    ∑ p ∈ bin G A 5 u, bundlePrice col i A S P p ≤ 7280 := by
  let B := bin G A 5 u
  let w (p : Route n 5) := tag col i A S ∘ p
  let E (p q : Route n 5) := P.extra (w p) (w q)
  let W (p : Route n 5) := input 4 (P.cost 4) (P.bonus 4) (w p)
  have ex (p) (m : p ∈ B) : ends p = u := (mem_filter.mp m).2
  have co (p q) (mp : p ∈ B) (mq : q ∈ B) : same (w p) (w q) := by
    obtain ⟨a,c⟩ := Prod.mk.inj ((ex p mp).trans (ex q mq).symm)
    exact ⟨congrArg (tag col i A S) a,congrArg (tag col i A S) c⟩
  have eq (p) (m : p ∈ B) : others G A p = B.erase p := by
    ext q
    simp [others,B,bin,ex p m,eq_comm,and_comm,and_assoc]
  have rewrite : (∑ p ∈ B, bundlePrice col i A S P p) = ∑ p ∈ B, (W p + ∑ q ∈ B.erase p, E p q) :=
    by

    apply sum_congr rfl;intro p m
    unfold bundlePrice;rw [eq p m];rfl
  have good (p) (m : p ∈ B) : Good (w p) := r.good (mem_paths.mp (mem_filter.mp m).1)
  change (∑ p ∈ B, bundlePrice col i A S P p) ≤ _
  rw [rewrite]
  have r' (v) : (nbr G A v).card ≤ 3 := by have := degreeSplit r.reg A v;omega
  have c := capEnds (A:=A) (u:=u) col r.no
  change B.card ≤ _ ∧ B.card ≤ _ at c
  have cases : B.card=0 ∨ B.card=1 ∨ B.card=2 ∨ B.card=3 := by have := r' u.1;omega
  rcases cases with h|h|h|h
  · rw [card_eq_zero.mp h,sum_empty];omega
  · obtain ⟨p,hp⟩ := card_eq_one.mp h
    simpa [hp,W] using P.one (w p) (good p (by simp [hp]))
  · obtain ⟨p,q,d,e⟩ := card_eq_two.mp h
    have z := P.two (w p) (w q) (good _ (by simp [e])) (good _ (by simp [e])) (co p q (by simp [e]) (by simp [e]))
    rw [e]
    simp [d,d.symm]
    change W p+W q+E p q+E q p≤_ at z
    omega
  · obtain ⟨p,q,t,d,f,g,e⟩ := card_eq_three.mp h
    have mp : p ∈ B := by simp [e]

    have a : valence (w p 0) = 3 ∧ valence (tip (w p)) = 3 := by
      have l := congrArg Prod.fst (ex p mp)
      have v := congrArg Prod.snd (ex p mp)
      change p 0 = _ at l
      change tip p = _ at v
      change valence (tag col i A S (p 0)) = _ ∧ valence (tag col i A S (tip p)) = _
      rw [l,v,r.val,r.val]
      have := r' u.1
      have := r' u.2
      omega
    have z := P.three (w p) (w q) (w t) (good _ mp) (good _ (by simp [e])) (good _ (by simp [e]))
      (co p q mp (by simp [e])) (co p t mp (by simp [e])) a.1 a.2
    rw [e]
    simp [d,d.symm,f,f.symm,g,g.symm]
    change W p+W q+W t+E p q+E q p+E p t+E t p+E q t+E t q ≤ _ at z
    omega
end Shore18
end

-- WPack
noncomputable section
namespace Shore18
open Finset SimpleGraph Classical Grove Alpine Canopy Ten Direct20 Path15
variable {n k : ℕ} {G : SimpleGraph (Fin n)} {D B Y S T U X A V Z W : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i j : Fin 2} {x y z u v : Fin n}
variable (r : Local G col i A S W)
include r
set_option maxHeartbeats 1500000 in
lemma Local.target_bound (P : Rate) (u : Fin n × Fin n) :
    (∑ _p ∈ bin G A 1 u, (7280:ℤ)) + (∑ _p ∈ bin G A 3 u, (7280:ℤ)) +
    (∑ p ∈ bin G A 5 u, bundlePrice col i A S P p) ≤ (7280:ℤ) := by
  have no := r.no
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
      exact r.chargeBound P
    rw [vanish (j:=5) p h (by decide) (by decide) (by decide),sum_empty,add_zero]
    have m : (bin G A 3 u).card=1 := le_antisymm (low (by decide) (by decide)) (card_pos.mpr ⟨p,h⟩)
    simp [m]
  rw [vanish (j:=5) p h (by decide) (by decide) (by decide),
    vanish (j:=3) p h (by decide) (by decide) (by decide)]
  have m : (bin G A 1 u).card=1 := le_antisymm (low (by decide) (by decide)) (card_pos.mpr ⟨p,h⟩)
  simp [m]
def countA (col : G.Coloring (Fin 2)) (i : Fin 2) (A : Finset (Fin n)) :=
  (A.filter fun t => col t = i).card
set_option maxHeartbeats 1500000 in
omit r in
lemma cap (col : G.Coloring (Fin 2)) (i : Fin 2) :
    ((targets G col A).card : ℤ) ≤ 2*countA col i A*((A.card:ℤ)-countA col i A) := by
  let L := A.filter (fun v => col v = i)
  let R := A.filter (fun v => ¬ col v = i)
  have size : L.card+R.card=A.card := card_filter_add_card_filter_not _
  have split : targets G col A ⊆ (L ×ˢ R) ∪ (R ×ˢ L) := by
    rintro ⟨x,y⟩ h
    obtain ⟨m,e⟩ := mem_filter.mp h
    obtain ⟨l,r⟩ := mem_product.mp m
    change col x ≠ col y at e
    simp [L,R,l,r]
    omega
  have cmp := (card_le_card split).trans (card_union_le _ _)
  rw [card_product,card_product,mul_comm R.card,←two_mul,←mul_assoc] at cmp
  change _ ≤ 2*L.card*((A.card:ℤ)-L.card)
  rw [show (A.card:ℤ)-L.card = R.card by omega]
  exact_mod_cast cmp
set_option maxHeartbeats 1500000 in
lemma Local.upper (P : Rate) :
    (∑ _p ∈ paths G A 1, (7280:ℤ)) + (∑ _p ∈ paths G A 3, (7280:ℤ)) +
    (∑ p ∈ paths G A 5, input 4 (P.cost 4) (P.bonus 4) (tag col i A S ∘ p)) ≤
      14560*countA col i A*((A.card:ℤ)-countA col i A) := by
  have q := sum_le_sum (s:=targets G col A) (fun u _ => r.target_bound P u)
  rw [sum_add_distrib,sum_add_distrib,mass col (by decide),mass col (by decide),mass col (by decide)] at q
  simp only [bundlePrice,sum_add_distrib] at q
  have z := r.correction P
  have cmp := cap (A:=A) col i
  simp only [sum_const,nsmul_eq_mul] at q ⊢
  linarith only [q,cmp,z]
end Shore18
end

-- WGain
noncomputable section
namespace Shore18
open Finset SimpleGraph Classical Grove Alpine Canopy Ten Direct20 Path15
variable {n k : ℕ} {G : SimpleGraph (Fin n)} {D B Y S T U X A V Z W : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i j : Fin 2} {x y z u v : Fin n}
variable {p : Route n k} (r : Local G col i A S W)
include r
set_option maxHeartbeats 1500000 in
lemma Local.bonus (a : Walks G A p) (isB : tag col i A S (tip p) = 11) :
    (((nexts G A p).filter (fun v => tag col i A S v = 10)).card : ℤ)
      = 2-prevA (tag col i A S ∘ p) := by
  let R := (nbr G A (tip p)).filter fun v => tag col i A S v = 10
  have two : R.card = 2 := by
    obtain ⟨m,c⟩ := eleven.mp isB
    rw [show R = nbr G S (tip p) by
      ext t
      simp only [R,nbr,mem_filter,ten]
      constructor
      · exact fun ⟨⟨_,e⟩,s,_⟩ => ⟨s,e⟩
      rintro ⟨s,e⟩
      exact ⟨⟨r.sa s,e⟩,s,by have := col.valid e;omega⟩]
    exact r.sdegree m
  unfold nexts prevA
  split
  next h =>
    rw [if_neg (by omega)]
    change (R.card:ℤ) = _
    omega
  next h =>
    let v := p ⟨k-1,by omega⟩
    have vm : v ∈ nbr G A (tip p) :=
      mem_filter.mpr ⟨a.mem _,(a.edge _ _ (by simp;omega)).symm⟩
    rw [show ((nbr G A (tip p)).erase v).filter (fun v => tag col i A S v = 10) =
        R.erase v by ext; simp [R,and_assoc]]
    by_cases q : tag col i A S v = 10
    · rw [card_erase_of_mem (mem_filter.mpr ⟨vm,q⟩ : v ∈ R),if_pos ⟨by omega,q⟩]
      rw [two];norm_num
    rw [erase_eq_of_notMem (show v ∉ R from fun m => q (mem_filter.mp m).2),
      if_neg (fun m => q m.2)]
    rw [two];norm_num
set_option maxHeartbeats 1500000 in
lemma Local.cost (a : Walks G A p) :
    ((nexts G A p).card:ℤ) =
      valence (tip (tag col i A S ∘ p)) - (if k=0 then 0 else 1) := by
  change _ = valence (tag col i A S (tip p)) - _
  rw [r.val]
  unfold nexts
  split
  · simp
  next h =>
    have y : p ⟨k-1,by omega⟩ ∈ nbr G A (tip p) :=
      mem_filter.mpr ⟨a.mem _,(a.edge _ _ (by simp;omega)).symm⟩
    rw [card_erase_of_mem y]
    have := card_pos.mpr (show (nbr G A (tip p)).Nonempty from ⟨_,y⟩)
    omega
set_option maxHeartbeats 1500000 in
lemma Local.stepCredit (a : Walks G A p) (f g : Word k → ℤ) :
    (∑ v ∈ nexts G A p, arrive k f g (tag col i A S ∘ append p v)) =
      credit k f g (tag col i A S ∘ p) := by
  let w := tag col i A S ∘ p
  have m (v) : trim (tag col i A S ∘ append p v) = w := by
    change tag col i A S ∘ trim (append p v) = _
    rw [trim_append]
  have t (v) : tip (tag col i A S ∘ append p v) = tag col i A S v := by
    change tag col i A S (tip (append p v)) = _
    rw [tip_append]
  simp only [arrive,m,t,sum_add_distrib,sum_const,nsmul_eq_mul,r.cost a,credit]
  by_cases h : tip w = 11
  · simp only [h,true_and,if_true,←sum_filter,sum_const,nsmul_eq_mul,r.bonus a h,w]
  simp only [h,false_and,if_false,sum_const_zero,zero_mul,w]
set_option maxHeartbeats 1500000 in
lemma Local.growCost (f g : Word k → ℤ) :
    (∑ u ∈ paths G A (k+1), input k f g (tag col i A S ∘ u)) =
      4 * ∑ u ∈ paths G A k, credit k f g (tag col i A S ∘ u) := by
  let F (u : Route n (k+1)) := arrive k f g (tag col i A S ∘ u)
  change (∑ u ∈ paths G A (k+1), 2*(F u + F (rev u))) = _
  rw [←mul_sum,sum_add_distrib,sum_rev,←two_mul,←mul_assoc]
  have h : (∑ u ∈ paths G A (k+1), F u) = ∑ u ∈ paths G A k, ∑ v ∈ nexts G A u, F (append u v) := by
    rw [sum_sigma']
    refine sum_bij' (fun u _ => ⟨trim u,tip u⟩) (fun u _ => append u.1 u.2) ?_ ?_ ?_ ?_ ?_
    · intro u m
      exact mem_sigma.mpr ⟨mem_paths.mpr (cutWalk (mem_paths.mp m)),closeWalk (mem_paths.mp m)⟩
    · intro u m
      exact mem_paths.mpr (Path15.extend (mem_paths.mp (mem_sigma.mp m).1) (mem_sigma.mp m).2)
    · intro u _
      exact Fin.snoc_init_self u
    · rintro ⟨u,v⟩ _
      simp
    intro u _
    exact congrArg F (Fin.snoc_init_self u).symm
  rw [h]
  exact congrArg (fun t : ℤ => 4*t) (sum_congr rfl fun _ m => r.stepCredit (mem_paths.mp m) f g)
end Shore18
end

-- ShoreFinish
namespace Shore18
lemma finish {n a p : ℕ} (lo : 38 ≤ n) (hi : n ≤ 46) (cut : p ≤ 18) (_le : a ≤ n)
    (c : 104076*(n:ℤ)-145572*p+37840*7-14112*a ≤ 3640*a*((n:ℤ)-a)) : False := by
  have x : (0:ℤ) ≤ ((n:ℤ)-38)*(46-n) := mul_nonneg (by omega) (by omega)
  have y := sq_nonneg (7280*(a:ℤ)-14112-3640*n)
  have z : (n:ℤ) ≥ 38 := by omega
  have u : (p:ℤ) ≤ 18 := by omega
  linarith only [c,x,y,z,u]
end Shore18

-- WTotal
noncomputable section
namespace Shore18
open Finset SimpleGraph Classical Grove Alpine Canopy Ten Direct20 Path15
variable {n k : ℕ} {G : SimpleGraph (Fin n)} {D B Y S T U X A V Z W : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i j : Fin 2} {x y z u v : Fin n}
def creditSum (col : G.Coloring (Fin 2)) (i : Fin 2) (A S : Finset (Fin n)) (P : Rate) (k : ℕ) :=
  ∑ p ∈ paths G A k, credit k (P.cost k) (P.bonus k) (tag col i A S ∘ p)
variable (r : Local G col i A S W)
include r
set_option maxHeartbeats 1500000 in
lemma Local.step_bound (P : Rate) (h : k≤3) :
    4*creditSum col i A S P k ≤ 4*creditSum col i A S P (k+1) +
    ∑ _p ∈ paths G A (k+1), (if k%2=0 then (7280:ℤ) else 0) := by
  let F (u : Route n (k+1)) := credit (k+1) (P.cost (k+1)) (P.bonus (k+1)) (tag col i A S ∘ u)
  have a : (∑ u ∈ paths G A (k+1), input k (P.cost k) (P.bonus k) (tag col i A S ∘ u)) ≤
      ∑ u ∈ paths G A (k+1), (2*(F u + F (rev u)) + (if k%2=0 then 7280 else 0)) :=
    sum_le_sum fun u m => P.step _ h (tag col i A S ∘ u) (r.good (mem_paths.mp m))
  rw [r.growCost, sum_add_distrib,←mul_sum,sum_add_distrib,sum_rev,←two_mul,←mul_assoc] at a
  exact a
set_option maxHeartbeats 1500000 in
lemma Local.total :
    (∑ x ∈ A, value (tag col i A S x)) =
      104076*(A.card:ℤ)-145572*boundary G A+37840*7-14112*countA col i A := by
  let I := S.filter fun x => col x = i
  have small : I.card = 7 := by
    have a := (Direct20.Force.exterior_count col i r.reg r.anc.out r.anc.indep).1
    have b := (Direct20.Force.exterior_count (S:=∅) col i r.reg (by simp) (by simp)).1
    simp only [compl_empty,card_empty,add_zero] at b
    have eq : I.card + (Sᶜ.filter fun z => col z = i).card =
        (univ.filter fun z => col z = i).card := by
      have := card_filter_add_card_filter_not (s:=univ.filter fun z => col z = i) (fun z => z ∈ S)
      have j (A : Finset (Fin n)) : ((univ.filter fun z => col z = i).filter (fun z => z ∈ A)) = A.filter (fun z => col z = i) := by ext;simp [and_comm]
      rw [j,show ((univ.filter fun z => col z = i).filter (fun z => z ∉ S)) = Sᶜ.filter (fun z => col z = i) by ext; simp [and_comm]] at this
      exact this
    have := r.anc.size
    omega
  have cost (x) : 3-valence (tag col i A S x) = (((nbr G univ x) \ A).card:ℤ) := by
    rw [r.val,show (nbr G univ x) \ A = nbr G Aᶜ x by ext; simp [nbr,and_comm]]
    have := degreeSplit r.reg A x
    omega
  have inside : (A.filter fun x => x ∈ S ∧ col x = i) = I := by
    ext x; simp only [mem_filter,I]; exact ⟨fun h => h.2,fun h => ⟨r.sa h.1,h⟩⟩
  simp only [value,cost,color,ten,sum_sub_distrib,sum_add_distrib,←mul_sum,←sum_filter,inside,
    sum_const,nsmul_eq_mul,small]
  simp [countA,boundary,mul_comm]
  apply sum_congr rfl;intro x _;congr 2;ext;simp [nbr]
set_option maxHeartbeats 1500000 in
lemma Local.start_bound (P : Rate) :
    104076*(A.card:ℤ)-145572*boundary G A+37840*7-14112*countA col i A
      ≤ creditSum col i A S P 0 := by
  rw [←r.total]
  let val x := value (tag col i A S x)
  have z : (∑ a ∈ A, val a) = ∑ p ∈ paths G A 0, val (p 0) := by
    refine sum_bij' (fun a _ => fun _ : Fin 1 => a) (fun p _ => p 0) ?_ ?_ (fun _ _ => rfl) ?_ (fun _ _ => rfl)
    · intro a m
      exact mem_paths.mpr ⟨fun _ => m,fun i j e => by omega,fun i j e => by omega⟩
    · exact fun _ m => (mem_paths.mp m).mem _
    intro p _;funext i; exact congrArg p (Fin.ext (by omega))
  change (∑ a ∈ A, val a) ≤ _
  rw [z]
  exact sum_le_sum fun p m => P.base (tag col i A S ∘ p) (r.good (mem_paths.mp m))
set_option maxHeartbeats 1500000 in
lemma Local.impossible (P : Rate) (lo : 38 ≤ A.card) (hi : A.card ≤ 46) (cut : boundary G A ≤ 18) : False := by
  have a := r.start_bound P
  have c := r.step_bound P (k:=0) (by decide)
  have d := r.step_bound P (k:=1) (by decide)
  have e := r.step_bound P (k:=2) (by decide)
  have f := r.step_bound P (k:=3) (by decide)
  have g := r.upper P
  rw [r.growCost] at g
  change _ + 4*creditSum col i A S P 4 ≤ _ at g
  simp only [show 0%2=0 by decide,show 1%2≠0 by decide,
    if_true,if_false,sum_const_zero,add_zero] at c d e f
  apply finish (a:=countA col i A) lo hi cut (card_le_card (filter_subset _ _))
  linarith only [a,c,d,e,f,g]
end Shore18
namespace ExteriorFinal
open Finset SimpleGraph Classical Grove Alpine Canopy Ten Direct20
variable {n : ℕ} {G : SimpleGraph (Fin n)} {D S A W : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i j : Fin 2}
end ExteriorFinal
end

-- ShoreData
noncomputable section
namespace Shore18
open Path15
def prime (k : ℕ) : ℕ :=
  match k with
  | 0 => 12
  | 1 => 68
  | 2 => 180
  | 3 => 827
  | 4 => 2485
  | 5 => 7713
  | _ => 0
def hashMap (k : ℕ) : ℕ :=
  match k with
  | 0 => 0x90408070600050302000100
  | 1 => 0x150014130b00000a09000800001900001200111018001716000000000c000000000000000700000605000400000000000f000e0d030000020100000000000000
  | 2 => 0x22002100000000000000000000000000130012110900080700000000000000000000000000000036350034000000000010000f0e00000033320031000000000005000403000000003700000000000000000000003000002f2e002d0000000000020d01002c00002b2a0029000000000000000000000000000000000000140000000000002018001f1e001d0017001615000000001c00001b1a0019000000000028000027260025000c000b0a0006000024000023
  | 3 => 0x400000000000000000000000000000000000000000003837003600000000000000000000000035340033000000000000006f006e6d0000000000000000000000000000000000003f003e3d0000004e00006c006b6a0000000000000000000000000000000000003c003b3a000000000000000000005c000000000000000000000000000000000000000000000000000000000000004d004c4b000073000000000000720071700000000000000000000000000000004a0049480000005b005a5900000000000000000000000000000000000000000000000000000000580057560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006900686700000010000000000000000000000000000000000000000000000000660765640605000400000000000021000003000002010000000000000000000000000000000000001800001716001500000000000000000014000013120011000000000000000000000000000000000000000000000000000000000032000000000000000000000000000000000000000000000000002900002827002600000000000000000025000024230022000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000470000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000046004544000000550000000f00000e0d000c0000000000000000000b00000a094308424100000000000000000000630000002000001f1e001d0000003900000000001c00001b1a0019000000000054005352000000000000000000000000000000000000000000000000000000005100504f0000006200616000000000000000310000302f002e0000000000000000002d00002c2b5f2a5e5d000000000000000000000000000000000000000000000000
  | 4 => 0x68006766000000000000000000b20000b1b000af003400000000000000ae0000adac00ab0000000000000000000000000000000000000000000000000000000000000000000000000000000000006f0000000000006e006d6c000000330032310000000000000000000000000000000000000000000000000000000030002f2e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006500646300000000000000000000000000000000000000000000000000000000620061600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005b0000000000d5000000e1e000df000000000000000000000000dedd00dc00000000000000000000000000000000000000000000000000000000a20000000000000000000000005a00595800000000000000000000000000000000000000000000000000000000572d56550000000000000000000000000000000000f40000aa0000a9a800a7000000000000000000a60000a5a400a3000000000000000000000000000000000000000000000000002c002b2a0000000000000000000000000000000000000000000000000000000029002827000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000540000000000000000000000000000f3f200f1000000000000000000000000f0ef00ee00001b000000000091c30000c2c100c0000000000000000000bf0000bebd00bc00000000530052510000000000000000000000000000000000000000000000000000000050264f4e001a00191800000000000000000000000000000000000000000000000000000000170016150000000000000000000000000000000000000000000000000000000000000025002423000000000000000000000000000000000000000000000000000000002200212000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dbda00d9000000000000000000000000d8d700d600000000000000140000000000000000003f0000000000003e003d3c00000000000000000000000000000000000000000000007f00007e7d007c0000000000000000007b00007a79007800000000130012110000000000000000000000000000000000000000000000000000000010000f0e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004c004b4abb0000bab900b8000000000000000000b70000b6b500b400000000004900484700000000000000000000000000000000000000000000000000000000000000000000000000000000edec00eb000000000000000000000000eae900e800000000000000000000000000000000000000000000000000000000b3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000460000000000000000000000000000000000000000000000000000000000000000000000000d000000000000000000000000000000000000000000000000000000000000000000450044430000000000000000000000000000000000000000000000000000000042004140000c000b0a770000767500740000000000000000007300007271007000000000000900080700000000000000000000000000000000000000000000000000000000000000000000000000d40000d3d200d1000000000000000000d0005fcfce00cd00005e005d5c0000000000000000000000000000000000000000000000a10000a09f009e0000000000000000009d00009c9b009a000000000000000000000000000000000000000000000000000000000000000000000000000600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050004030000000000000000000000000000000000000000000000000000000002000100000000e7e600e5000000000000000000000000e4e300e20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009000008f8e008d0000000000000000008c001f8b8a008900001e001d1c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cc0000cbca00c9000000000000000000c80000c7c600c500000000000000000000000000000000000000000000000000000000009900009897009600000000000000000095000094930092000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000003a00393800000000000000000000000000000000000000000000000000000000370036350000000000000000000000000000000000000000880000878600850000000000000000008400008382008100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006b006a690000000000000000000000000000
  | 5 => 0x1111001100000000000000000000000010100010000000000000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b000b0b0000000000000000000000000000000000000000000000000000000003000303000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d000d0d000000000000000000000000000000000800000000000010001010000500050500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007000000000000000000000000000000000000000000090009090000000000000000000000000000000000000000000000000000000001000101000000000000000000000000000f000f0f0000000000000000000000000000000000000000000000000000000007000707000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b000b0b0000000000000000000000040000000000000000000000000000000003000303000000000000000000000000000000000000000000000000000000000e07000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f000f0f00000000000000000000000005000000000000000000000000000000070007070000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d000d0d0000000000000000000000000000000008000000000000100010100005000505000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b000b0b0000000000000000000000040100000000000000000000000000000003000303000000000000000000000000000000000000000000000000000000000e00000000000000000000000000000000000000000000090009090000000000000000000000000000000000000000000000000000000001000101000000000000000000000000000000000000000000000000000000000005000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d000d0d000000000000000000000000000000000800000000000010001010000500050500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000090009090000000000000000000000000000000000000000000000000000000001000101000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000707000700000000000000000000000006060006000000000000030000030300030004000000000000000200000202000200000000000000000000000000000000000000000000000000000d00000b0b000b000e000000000000000c00000a0a000a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000120012120000000000000000000000000000000000000000000000000000000008000808000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d000d0d000000030000030300030000000000000000000200000202000200000300030300000000000000000000000000000000000000000d00000b0b000b0000000000000000000c00000a0a000a000000000000000000000000000000000000000000000505000500000000000000000000000004040004000000000000010000010100010000000000000000000000000000000000000000000000000000000000000000000000000000000000000b0000090900090000000000000000000a000008080008000000000000000000000000000000000000000000000000100010100000000000000000000000000000000000000000000000000000000006000606000000000000000909000900000000000000000000000008080008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b000b0b000000000000000000000000140014140000000000000000000000000100010100000000010000010100010000000000000000000000000000000000000000000000000000000000000000000000000000000000000b0000090900090000000000000000000a0000080800080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000030300030000000000000000000200000202000200000000000000000000000000000000000000000000000000000d00000b0b000b0000000000000000000c00000a0a000a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e000e0e000000000000000000000000000000000000000000000000000000000600060600000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000010100010000000000000000000000000000000000000000000000000000000000000000000000000000000000000b0000090900090000000000000000000a0000080800080000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a000a0a0000000000000000000000000000000000000000000000000000000002000202000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c000c0c000000000000000000000000000000000000000000000000000000000400040400000000000000000000000000000000000000000000000000000000000000000009000000000000110011110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006000000000000000000000000000000000000000000080008080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e000e0e0000000000000000000000000000000000000000000000000000000006000606000000000000000000000000000000000000000009000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000130000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a000a0a0000000000000000000000000000000000000000000000000000000002000202000000000000000000000000000000000000000000000000000000000006000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e000e0e00000000000000000000000004000000000000000000000000000000060006060000000000000000000000000000000000000000090000000000000000000000000000000000000000000000000000000000000c000c0c0000000000000000000000000000130000000000000000000000000004000404000000000000000000000000000000000000000000000000000000000000000000090000000000001100111100000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a000a0a0000000000000000000000000000000000000000000000000000000002000202000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080008080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000130013130000000000000000000000000c000c0c00000000000000000000000009000909000000000000000000000000040004040000000000000000000000000000000000000000000000000000000000000000000900000000000011001111000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e000e0e00000000000000000000000008000808000000000000000000000000040004040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000070700070009000000000000000700000606000600000000000000000000000000000000000000000000000000001200000f0f000f0013000000000000001100000e0e000e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000110011110000000000000000000000000000000000000000000000000000000007000707000000000000000000000000080000070700070000000000000000000700000606000600000000000000000000000000000000000000000000000000001200000f0f000f0000000000030300031100000e0e000e000000000002020002000000000000000000000000000000000000000000000000000000000000000000000000000000060000050500050000000000000000000500000404000400000000000000000000000000000000000000000000000000001000000d0d000d0000000000000000000f00000c0c000c000000000000000000000000000000000c000c0c0000000000000000000000000000000000000000000000000000000002000202000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f000f0f1111001100000000000000000000000010100010000000000000000005000505000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000060000050500050000000000000000000500000404000400000000000000000000000000000000000000000000000000001000000d0d000d0000000000010100010f00000c0c000c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000140000000000000a000a0a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000070700070000000000000000000700000606000600000000000000000000000000000000000000001111001100001200000f0f000f0000001010001000001100000e0e000e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000060000050500050000000000000000000500000404000400000000000000000000000000000000000000000000000000001000000d0d000d0000000000000000000f00000c0c000c00000000000000000000000000000000000000000000000000000000000000000000000000000000000007000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014000000000000000000000000000000000f000f0f000000000000000000000000000000000000000000000000000000000700070700000000000000000000000000000000000000000000000000000000
  | _ => 0
def cashMap (k : ℕ) : ℕ :=
  match k with
  | 0 => 0xa1e12000022e91aef4a1e11dd4c80000984464d927524
  | 1 => 0x80002000083f023c28800019c085e5220000670220000800020cb080002330c733d200005440188c87f9e200006606200008ec420000857827738
  | 2 => 0x81c720000800020e38800023c2880001dcb480002000075171dab880002000074a71dcb4800020000751720000800020000800020000800020000819621e1480002000080002238c8000231848ce0200008000200006cdc200007cd42000080002000080001cfe08000200008aaa2071c800020e3882bc20000887a23b9c
  | 3 => 0x828e2000080002000080002000080002000080002000080002000080002000082df200008000200008000200008000200007d01a00008000200008000200007f512000080002000080002000080001e3907d01a254880002000080002000080002000081b72000080002000080001f82080af237e080002000080002000082fea0000808020000800020e38800020000816f9fe0080002000080002000080002000080001d29c7efa2000080001f5b87e90a000080001f8e480002000080002000080002000080002000078352000080002000080002087a800021c70820ee0000800020000800020000871c200007f2e1fe5c843d20000800020a4885aca00008b59216b2
  | 4 => 0x2051c800020000810620000827620e388000200008000200008000200008000200008292200008000205fd80002000080002000080002000080002000081c72000080002000080002000080002000080002000080002000080002000080002000080002000080001f48480002000080002000080002000080002000080002000080002000080002000080002000080002000080002000080002000080002000080002000080001f1c880002000080002000080001f484800020e3880002000080002000080002000080002069080002000080002000080002000080002000080002000080002000080002000080002000080001f1c88000200007f04200008000202bc800fe0e388000200008000200008000200007cb82000080002000080002071c800020000800020000808020000800020100800020000800020000838e20e38800020000838e20000838e20e3880002000080002000080002000080002000080002000080002000080002000080002000080002000082882000080002000080001f5b88000200008000200008000200008047e07cb7eb9200008000200008000200008000200008000200008000200008000200008000200007f512071c80002000080002000080002000081c72000080002000081ea20000820ee0e388000200008000200008000200008000200008000200008000200008000200007f972000082df20e3880af2000080002000080001fc1081492000080002000081ea20000809f60b59
  | _ => 0
def addMap (k : ℕ) : ℕ :=
  match k with
  | 0 => 0x800020000800020000800020000800020000800020000
  | 1 => 0x80002000080002000080002000080002000080002000080002000080001f080800020000800020000800020000800020000800020000800020000
  | 2 => 0x7c7220000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000
  | 3 => 0x8000200008000200008000200008000200008000200008000200008000200008000200008000200008000200008000200008000200008000200008000200008000200008000200008000200008000200008000200008000200008000200008000200008000200008000200008000200008000200008000200008000200008000200008000200008000200008000200008000200008000200008000200008000200008000200008000200008000200008000200008000200007e3920000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000
  | 4 => 0x2000080002000080002000080002000080002000080002000080002000080002000080002000080002000080002000080002000080002000080002000080002000080002000080002000080002000080002000080002000080002000080002000080002000080002000080002000080002000080002000080002000080002000080002000080002000080002000080002000080002000080002000080002000080002000080002000080002000080002000080002000080001ff008000200008000200008000200008000200008000200008000200008000200008000200007fab2000080002000080002000080002000080002000080002000080002000080002000080001ff00800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000
  | _ => 0
def num (k : ℕ) : ℕ :=
  match k with
  | 0 => 10
  | 1 => 26
  | 2 => 56
  | 3 => 116
  | 4 => 245
  | _ => 0
def decodeMap (k : ℕ) : ℕ :=
  match k with
  | 0 => 0xb00000900000800000700000500000a000004000003000001000000
  | 1 => 0xba0000b30000b10000b00000830000810000800000730000710000700000530000510000500000ab00003b00003800003700003500001b00001800001700001500000b000008000007000005
  | 2 => 0xbab000b18000b17000b15000b08000b07000b0500081b00081800081700081500080b00080800080700080500071b00071800071700071500070b00070800070700070500051b00051800051700051500050b000508000507000505000aba000ab3000ab1000ab00003ba0003730003710003700003530003510003500001ba0001730001710001700001530001510001500000ba000073000071000070000053000051000050
  | 3 => 0xbaba00bab300bab100bab000b17300b17100b17000b15300b15100b15000b07300b07100b07000b05300b05100b0500081ba0081730081710081700081530081510081500080ba0080730080710080700080530080510080500071ba0071730071710071700071530071510071500070ba0070730070710070700070530070510070500051ba0051730051710051700051530051510051500050ba00507300507100507000505300505100505000abab00ab1800ab1700ab1500ab0800ab0700ab05003bab00371b00371800371700371500370b00370800370700370500351b00351800351700351500350b003508003507003505001bab00171b00171800171700171500170b00170800170700170500151b00151800151700151500150b001508001507001505000bab00071b00071800071700071500070b00070800070700070500051b00051800051700051500050b000508000507000505
  | 4 => 0xbabab0bab180bab170bab150bab080bab070bab050b17180b17170b17150b17080b17070b17050b15180b15170b15150b15080b15070b15050b07180b07170b07150b07080b07070b07050b05180b05170b05150b05080b05070b0505081bab08171b08171808171708171508170b08170808170708170508151b08151808151708151508150b081508081507081505080bab08071b08071808071708071508070b08070808070708070508051b08051808051708051508050b080508080507080505071bab07171b07171807171707171507170b07170807170707170507151b07151807151707151507150b071508071507071505070bab07071b07071807071707071507070b07070807070707070507051b07051807051707051507050b070508070507070505051bab05171b05171805171705171505170b05170805170705170505151b05151805151705151505150b051508051507051505050bab05071b05071805071705071505070b05070805070705070505051b05051805051705051505050b0505080505070505050ababa0abab30abab10abab00ab1730ab1710ab1700ab1530ab1510ab1500ab0730ab0710ab0700ab0530ab0510ab05003baba03bab303bab103bab00371ba0371730371710371700371530371510371500370ba0370730370710370700370530370510370500351ba0351730351710351700351530351510351500350ba03507303507103507003505303505103505001baba01bab301bab101bab00171ba0171730171710171700171530171510171500170ba0170730170710170700170530170510170500151ba0151730151710151700151530151510151500150ba01507301507101507001505301505101505000baba00bab300bab100bab00071ba0071730071710071700071530071510071500070ba0070730070710070700070530070510070500051ba0051730051710051700051530051510051500050ba005073005071005070005053005051005050
  | _ => 0
def endpointMap : ℕ := 0xababab000000000000000000000000000000000000000000000000000000000000000000abab18abab08ab1718ab1708ab1518ab1508ab0718ab0708ab0518ab0508000000000000000000000000000000000000000000000000000000000000000000abab17abab07ab1717ab1707ab1517ab1507ab0717ab0707ab0517ab0507000000000000000000000000000000000000000000000000000000000000000000abab15abab05ab1715ab1705ab1515ab1505ab0715ab0705ab0515ab05053babab371bab37171b37170b37151b37150b370bab37071b37070b37051b37050b351bab35171b35170b35151b35150b350bab35071b35070b35051b35050b0000000000000000003bab183bab083717183717083715183715083707183707083705183705083517183517083515183515083507183507083505183505080000000000000000003bab173bab073717173717073715173715073707173707073705173705073517173517073515173515073507173507073505173505070000000000000000003bab153bab053717153717053715153715053707153707053705153705053517153517053515153515053507153507053505153505051babab171bab17171b17170b17151b17150b170bab17071b17070b17051b17050b151bab15171b15170b15151b15150b150bab15071b15070b15051b15050b0000000000000000001bab181bab081717181717081715181715081707181707081705181705081517181517081515181515081507181507081505181505080000000000000000001bab171bab071717171717071715171715071707171707071705171705071517171517071515171515071507171507071505171505070000000000000000001bab151bab051717151717051715151715051707151707051705151705051517151517051515151515051507151507051505151505050babab071bab07171b07170b07151b07150b070bab07071b07070b07051b07050b051bab05171b05170b05151b05150b050bab05071b05070b05051b05050b0000000000000000000bab180bab080717180717080715180715080707180707080705180705080517180517080515180515080507180507080505180505080000000000000000000bab170bab070717170717070715170715070707170707070705170705070517170517070515170515070507170507070505170505070000000000000000000bab150bab05071715071705071515071505070715070705070515070505051715051705051515051505050715050705050515050505
def incomingMap : ℕ := 0x80002000080002000080002000080002000080002000080002000080002000080002000080002000080002000081c720000800020000800020000800020000800020000800020000800020100800020000838e20e38800020e38838e20e38800020000800020000800020000800020000800020000800020000838e20000800020000838e20000838e20e38838e200008000200008000200008000200008000200008000200007fab20e38800020000800020e38800020e38838e20e38814720000800020000800020000827620000800020000800020e3880002000080002071c838e2000080002071c81f2e00008000200008000200008000200008000200008000200007d21200008000200007d6e200008000200008047e07cb800020000800020000838e2000080002000080002000080001f48480002000080001f5b880002000081a42011f81f2e0000800020000800020e3880002000080002000080001f2e080af200008000200007c722071c8000200008057a07cb80002000080002000080002000082762000080001fd4481c720418800020000829220e38838e2000081ea20e38838e200008000200008000200008000200008000200008000200007c722071c80002000080002071c8000207a8820ee0e38800020000800020000838e2000080002000080002000080001f1c881c72000080002000081c720000838e2083b838e20000800020000800020e3880002000080002000080001f2e080002071c8000200007f0420e388000207a8821ea0e388147200008000200008000200008276200007f9720b7c838e206d4800020000819620c40838e2000081ea2087a82d66000080002000080002000080002000080002000080001fe5c800020e388000200007f04205248000207a8809f60b59800020000800020000838e200008000200008000200007f9720000838e2000080001fc10814920000838e2027d82d660000800020000800020e3880002000080002000080001f13c838e20e388000200007e0820c408000207a880af20b59
def pairMap (k : ℕ) : ℕ :=
  match k with
  | 0 => 0x100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080000f2c2000100008000417a20001000080000f2c2000100008000439807961000080000f2c20001000080004000200003cb08000400007961000080004000079603cb080004000079603cb080000f2c079603cb080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000417a079610000800040002000100008000400007961000080004000200010000800040000796100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020000f970800041c720001071c800040002000115548000400020001000080000f2c0796100008000400020001000080000f2c079610000800040000796100001e580f2c07961000080004000200003cb080004000079610000800041c7079603cb080004000079603cb080000f2c079603cb0800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001071c8000400020001000080004000200003cb08000400020001000080004398079610000800040002000100008000400007961000080003f82213b10000800041c707961000080004000079603cb08000400020001000080004000079603cb080004000213b03cb080000f2c079603cb080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080000f2c200010000800040002000115541e580f2c200003cb080000f2c200003cb01e580f2c20001000080000f2c0796100008000400020001000080000f2c079610000800041c70796100001e58400007961000080004000200003cb08000400007961000080004000079603cb080004000079603cb080000f2c079603cb0
  | 1 => 0x1000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200003cb08000400020001000080004069200003cb080004000200003cb080000f2c079603cb0800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040692000100008000400020001000080004069200010000800041c72000101a480004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200003cb0800040002000100008000406920000f1c880004000200003cb080003c72079603cb08000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200003cb080004000200010000800041c7200003cb08000400020001000080000f2c200003cb080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080000f2c200010000800040002000101a480003c7220001000080000f2c20000f1c81e580f2c200010000800040000796100008000400020001000080004000079610000800040002000100001e58400020001000080004000200003cb08000400020001000080004000200003cb080004000200003cb080000f2c200003cb0
  | 2 => 0x10000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200003cb080004000200003cb080000f2c079603cb080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200003cb08000400020001000080004000200003cb0800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080000f2c20001000080004000200003cb080000f2c2000100008000400020001000080004000200010000800040000796100008000400020001000080004000200010000800040002000100008000400020001000080004000200003cb080004000200003cb080000f2c200003cb0
  | 3 => 0x3cb08000400020001000080000f2c2000100001e580f2c079610000800040b1079603cb080000f2c079603cb0800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080000f2c20001000080004000200003cb08000415e079603cb01e584000200003cb01e580f2c200003cb01e580f2c2000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000415e200003cb08000400020001000080004000200010000800040002000100001e5840002000100008000400007961000080000f2c079603cb080004000079603cb01e584000079603cb01e580f2c20001000080004000200003cb080004000079603cb01e584000200003cb01e580f2c200003cb01e580f2c079610000800040002000100001e584000200003cb01e583f612000100007f2d0f2c0796100001e580f2c07961000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040b120001000080004000200003cb080004000079603cb07f2d4000200003cb01e580f2c200003cb01e580f2c079610000800040002000100001e584000200003cb01e580f2c2000100001e580f2c0796100001e580f2c079603cb08000400020001000080000f2c2000100001e580f2c07961000080000f2c079603cb080000f2c079603cb0800040002000100008000400020001000080004000200010000800040002000100008000400020001000080000f2c20001000080004000200003cb080004000079603cb01e584000200003cb01e580f2c200003cb01e580f2c079610000800040002000100001e584000200003cb01e580f2c2000100001e580f2c0796100001e580f2c079603cb08000400020001000080000f2c2000100001e580f2c07961000080000f2c079603cb080000f2c079603cb0
  | 4 => 0x10000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400a2000100008000416fa0001000080004000200003cb08000400020001000080004000200003cb080004000200003cb080000f2c079603cb08000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002023f000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004047e0001000080004000200003cb0800040002000100008000400020001000080004000200003cb080000f2c079603cb080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400a2000100008000400020001000080004000200010000800040002000100008000403f20001000080004000200003cb08000400020001000080004000200003cb08000400020000f1c880000f2c1ef0c3cb080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080000f2c2000100008000400020001000080000f2c20001000080000f2c200003cb01e580f2c2000100008000416f879610000800040002023f000080004047c796100008000403f1ef0d00001e583f5107961000080004000200003cb08000400020001000080004000200003cb080004000200003cb080000f2c079603cb0
  | 5 => 0x1000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200003cb08000400020001000080004000200003cb080004000200003cb080000f2c079603cb08000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200003cb080004000200010000800040002000100008000400020001000080003e39079603cb08000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200003cb080004000200010000800040002000100008000400020001000080000f2c1fdc23cb080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080000f2c2000100008000400020001000080003e3920001000080000f2c20000f1c81e580f2c200010000800040000796100008000400020001000080004000079610000800040001fdc300001e583f7087961000080004000200003cb08000400020001000080004000200003cb080004000200003cb080000f2c079603cb0
  | 6 => 0x100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080000f2c079603cb0800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080000f2c079603cb0800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080000f2c20001000080000f2c200003cb01e580f2c200010000800040002000100008000400020001000080004000079610000800040000796100001e580f2c079610000800040002000100008000400020001000080004000200003cb080004000200003cb080000f2c079603cb0
  | 7 => 0x10000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200003cb080004000200003cb08000400020000fa181e580f2c200003cb01e580f2c2000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200003cb08000400020001000080004000200003cb01e580f2c200003cb01e580f2c2000100008000400020001000080004000200010000800040002000100007fec3efa1f7d1000080003efa07961000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020000fa1880004000200003cb07fec4000200003cb01e583d6e200003cb01e580f2c200010000800040002000100001e5840002000100001e583efa2000100001e580f2c0796100001e580f2c0796100008000400020001000080000f2c20001000080000f2c1f7d1000080003d6e079603cb080000f2c079603cb080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200003cb080004000200003cb080004000200003cb01e580f2c200003cb01e580f2c200010000800040002000100001e5840002000100001e583efa2000100001e580f2c0796100001e580f2c0796100008000400020001000080000f2c20001000080000f2c07961000080000f2c079603cb080000f2c079603cb0
  | 8 => 0x1000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200003cb0800040002000100008000400007961000080004000200003cb080004000079603cb08000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040000796100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200003cb080004000200010000800040002000100008000400020001000080004000200003cb08000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040000796100008000400020001000080004000200010000800040002000100008000400020001000080004000200003cb0800040002000100008000400020001000080004000200003cb080004000200003cb0
  | 9 => 0x1000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200003cb080004000200010000800040002000100008000400020001000080000f2c079603cb080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080000f2c20001000080004000200010000800040002000100008000400020001000080000f2c200010000800040000796100008000400020001000080004000200010000800040002000100008000400020001000080004000200003cb080004000200010000800040002000100008000400020001000080000f2c200003cb0
  | 10 => 0x100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200003cb0
  | 11 => 0x100008000400020001000080000f2c2000100008000400007961000080004000200003cb080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080000f2c20001000080004000200003cb0800040002000100001e5840002000100001e580f2c2000100001e580f2c200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000079610000800040002000100001e58400020001000080000f2c20001000080000f2c07961000080000f2c07961000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100001e58400020001000080000f2c2000100008000400007961000080004000079603cb08000400020001000080000f2c2000100008000400007961000080004000079603cb080004000079603cb08000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100001e58400020001000080000f2c20001000080004000079610000800040000796100008000400020001000080000f2c2000100008000400007961000080004000079603cb080004000079603cb0
  | 12 => 0x1000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002027d000080004055200010000800040002000100008000400020001000080004000200003cb080004000200003cb080000f2c079603cb0800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002027c3cb080004000200003cb080000f2c079603cb0800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080000f2c20001000080000f2c200003cb01e580f2c200010000800040002000100008000400020001000080004055079610000800040000796100001e580f2c079610000800040002000100008000400020001000080004000200003cb080004000200003cb080000f2c079603cb0
  | 13 => 0x10000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200003cb080004000200003cb080000f2c079603cb080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200003cb080004000200003cb080000f2c079603cb0800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080000f2c20001000080000f2c20000f1c81e580f2c200010000800040002000100008000400020001000080004000079610000800040000796100001e580f2c079610000800040002000100008000400020001000080004000200003cb080004000200003cb080000f2c079603cb0
  | 14 => 0x1000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000079603cb080000f2c079603cb0800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400007961000080000f2c0796100001e580f2c079610000800040002000100008000400020001000080004000200003cb080004000079603cb080000f2c079603cb0800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080000f2c2000100001e580f2c200003cb01e580f2c20001000080004000200010000800040002000100008000400007961000080000f2c0796100001e580f2c079610000800040002000100008000400020001000080004000200003cb080004000079603cb080000f2c079603cb0
  | 15 => 0x100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000
  | _ => 0
end Shore18
end

-- ShoreKeys
noncomputable section
namespace Shore18
open Path15
instance (x : Letter) : Decidable (Valid x) := by unfold Valid; infer_instance
instance (x y : Letter) : Decidable (Edge x y) := by unfold Edge; infer_instance
instance (x y z : Letter) : Decidable (Triple x y z) := by unfold Triple; infer_instance
instance (x y z t u : Letter) : Decidable (Five x y z t u) := by unfold Five; infer_instance
instance (z : Wheel Letter) : Decidable (Heavy z) := by unfold Heavy; infer_instance
def get (a n i : ℕ) := (a >>> (n*i)) % (1 <<< n)
def code : (k : ℕ) → Word k → ℕ
 | 0,w => (w 0).val
 | k+1,w => 16*code k (trim w) + (tip w).val
def ix (k : ℕ) (w : Word k) := get (hashMap k) 8 (code k w % prime k)
def pay (k : ℕ) (w : Word k) : ℤ := (get (cashMap k) 18 (ix k w) : ℤ) - 131072
def add (k : ℕ) (w : Word k) : ℤ := (get (addMap k) 18 (ix k w) : ℤ) - 131072
def readWord (k x : ℕ) : Word k := fun j => ⟨get x 4 (k-j.val)%12,by omega⟩
def pool (k : ℕ) (i : ℕ) : Word k := readWord k (get (decodeMap k) 24 i)
def rank (x : Letter) : ℕ :=
  if x=0 ∨ x=5 then 0 else if x=1 ∨ x=7 then 1 else if x=3 ∨ x=8 then 2 else 3
def face (w : Word 5) := decide (ColorA (w 0))
def tier (w : Word 5) : Fin 16 :=
  let x := rank (w 0)
  let y := rank (tip w)
  ⟨(if face w then 4*x+y else 4*y+x)%16,by omega⟩
def seat (w : Word 5) : Fin 21 := ⟨ix 5 w % 21,by omega⟩
def endWord (d : Fin 16) (i : Fin 21) (b : Bool) : Word 5 :=
  let w := readWord 5 (get endpointMap 24 (d.val*21+i.val))
  if b then w else rev w
def due (d : Fin 16) (i : Fin 21) : ℤ :=
  (get incomingMap 18 (d.val*21+i.val) : ℤ) - 131072
def adj (d : Fin 16) (i j : Fin 21) : ℤ :=
  (get (pairMap d.val) 17 (i.val*21+j.val) : ℤ) - 65536
def extra (w u : Word 5) : ℤ := adj (tier w) (seat w) (seat u)
def extend {k} (w : Word k) (x : Letter) : Word (k+1) :=
  fun i => if h : i.val ≤ k then w ⟨i.val,by omega⟩ else x
def next {k} (w : Word k) (x : Letter) : Prop :=
  Valid x ∧ Edge (tip w) x ∧
  (1 ≤ k → Triple (w ⟨k-1,by omega⟩) (tip w) x) ∧
  (3 ≤ k → Five (w ⟨k-3,by omega⟩) (w ⟨k-2,by omega⟩) (w ⟨k-1,by omega⟩) (tip w) x)
instance {k} (w : Word k) (x : Letter) : Decidable (next w x) := by unfold next;infer_instance
def Packed (k : ℕ) (w : Word k) :=
  ix k w < num k ∧ ∀ j, pool k (ix k w) j = w j
instance (k) (w : Word k) : Decidable (Packed k w) := by unfold Packed;infer_instance
def Check (k : ℕ) (w : Word (k+1)) :=
  Packed (k+1) w ∧ input k (pay k) (add k) w ≤ 2*(credit (k+1) (pay (k+1)) (add (k+1)) w +
  credit (k+1) (pay (k+1)) (add (k+1)) (rev w)) + (if k%2=0 then 7280 else 0)
instance (k) (w : Word (k+1)) : Decidable (Check k w) := by unfold Check;infer_instance
def Last (w : Word 5) :=
  (∀ j, endWord (tier w) (seat w) (face w) j = w j) ∧
  input 4 (pay 4) (add 4) w = 2*due (tier w) (seat w) ∧
  (valence (w 0)=3 → valence (tip w)=3 → tier w=0 ∨ tier w=3)
instance (w) : Decidable (Last w) := by unfold Last;infer_instance
lemma goodTrim {k} {w : Word (k+1)} (h : Good w) : Good (trim w) := by
  exact ⟨fun i => h.1 i.castSucc,fun i j => h.2.1 i.castSucc j.castSucc,
    fun i j l => h.2.2.1 i.castSucc j.castSucc l.castSucc,
    fun i j l m r => h.2.2.2 i.castSucc j.castSucc l.castSucc m.castSucc r.castSucc⟩
lemma goodNext {k} {w : Word (k+1)} (h : Good w) : next (trim w) (tip w) := by
  exact ⟨h.1 _,h.2.1 _ _ rfl,fun _ => h.2.2.1 _ _ _ (by simp;omega) rfl,
    fun _ => h.2.2.2 _ _ _ _ _ (by simp;omega) (by simp;omega) (by simp;omega) rfl⟩
lemma glue {k} (w : Word (k+1)) : extend (trim w) (tip w) = w := by
  funext i;unfold extend trim tip
  split <;> exact congrArg w (Fin.ext (by simp <;> omega))
end Shore18
end

-- ShoreStep
noncomputable section
namespace Shore18
open Path15
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma beginCheck : ∀ x : Letter, Valid x → Packed 0 (fun _ => x) ∧
  value x ≤ credit 0 (pay 0) (add 0) (fun _ => x) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma step0 : ∀ i : Fin (num 0), ∀ x, next (pool 0 i) x → Check 0 (extend (pool 0 i) x) :=
  by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma step1 : ∀ i : Fin (num 1), ∀ x, next (pool 1 i) x → Check 1 (extend (pool 1 i) x) :=
  by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma step2 : ∀ i : Fin (num 2), ∀ x, next (pool 2 i) x → Check 2 (extend (pool 2 i) x) :=
  by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma step3 : ∀ i : Fin (num 3), ∀ x, next (pool 3 i) x → Check 3 (extend (pool 3 i) x) :=
  by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma step4 : ∀ i : Fin (num 4), ∀ x, next (pool 4 i) x → Last (extend (pool 4 i) x) :=
  by decide +kernel
end Shore18
end

-- ShorePair
noncomputable section
namespace Shore18
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma singles : ∀ (d : Fin 16) (i : Fin 21), 2*due d i ≤ 7280 :=
  by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma doubles : ∀ (d : Fin 16) (i j : Fin 21),
    2*due d i + 2*due d j + adj d i j + adj d j i ≤ 7280 := by
  intro d
  fin_cases d <;> decide +kernel
def Tri (d : Fin 16) (i j k : Fin 21) :=
    2*due d i + 2*due d j + 2*due d k + adj d i j + adj d j i + adj d i k +
    adj d k i + adj d j k + adj d k j ≤ 7280
instance (d i j k) : Decidable (Tri d i j k) := by unfold Tri;infer_instance
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma triples0 : ∀ i j k, Tri 0 i j k := by
  intro i
  fin_cases i <;> decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma triples3 : ∀ i j k, Tri 3 i j k := by
  intro i
  fin_cases i <;> decide +kernel
end Shore18
end

-- ShoreBound
noncomputable section
namespace Shore18
open Path15
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma stepReverse : ∀ i : Fin (num 4), ∀ x, next (pool 4 i) x →
    Last (rev (extend (pool 4 i) x)) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma atZero {w : Word 0} (h : Good w) :
    Packed 0 w ∧ value (w 0) ≤ credit 0 (pay 0) (add 0) w := by
  have eq : (fun _ : Fin 1 => w 0) = w := by
    funext j;fin_cases j;rfl
  have := beginCheck (w 0) (h.1 0)
  rw [eq] at this
  exact this
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma lift {k} {w : Word (k+1)} (h : Good w) (a : Packed k (trim w)) {P : Word (k+1) → Prop}
    (b : ∀ i : Fin (num k), ∀ x, next (pool k i) x → P (extend (pool k i) x)) : P w := by
  have t := b ⟨_,a.1⟩ (tip w)
  change next (pool k (ix k (trim w))) (tip w) →
    P (extend (pool k (ix k (trim w))) (tip w)) at t
  rw [funext a.2,glue] at t
  exact t (goodNext h)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma close {k} (m : k ≤ 3) {w : Word (k+1)} (h : Good w)
    (a : Packed k (trim w)) : Check k w := by
  refine lift h a ?_
  rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 by omega) with rfl|rfl|rfl|rfl
  · exact step0
  · exact step1
  · exact step2
  · exact step3
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma packed {k} (m : k ≤ 4) {w : Word k} (h : Good w) : Packed k w := by
  induction k with
  | zero => exact (atZero h).1
  | succ k ih => exact (close (by omega) h (ih (by omega) (goodTrim h))).1
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma last {w : Word 5} (h : Good w) : Last w :=
  lift h (packed le_rfl (goodTrim h)) step4
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma lastRev {w : Word 5} (h : Good w) : Last (rev w) :=
  lift (P:=fun u => Last (rev u)) h (packed le_rfl (goodTrim h)) stepReverse
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma tierEq {w u} (h : same w u) : tier w = tier u := by
  apply Fin.ext; simp only [tier,face,h.1,h.2];rfl
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma bound2 (w u : Word 5) (m : Good w) (n : Good u) (h : same w u) :
    input 4 (pay 4) (add 4) w + input 4 (pay 4) (add 4) u + extra w u + extra u w ≤ 7280 := by
  unfold extra
  rw [(last m).2.1,(last n).2.1,←tierEq h]
  exact doubles _ _ _
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma bound3 (w u v : Word 5) (l : Good w) (m : Good u) (n : Good v)
    (h : same w u) (g : same w v) (p : valence (w 0)=3) (q : valence (tip w)=3) :
    input 4 (pay 4) (add 4) w + input 4 (pay 4) (add 4) u + input 4 (pay 4) (add 4) v +
    extra w u + extra u w + extra w v + extra v w + extra u v + extra v u ≤ 7280 := by
  unfold extra
  rw [(last l).2.1,(last m).2.1,(last n).2.1,←tierEq h,←tierEq g]
  rcases (last l).2.2 p q with a|a <;> rw [a]
  · exact triples0 (seat w) (seat u) (seat v)
  · exact triples3 (seat w) (seat u) (seat v)
end Shore18
end

-- ShoreCircle
noncomputable section
namespace Shore18
open Finset Path15
def weight (z : Wheel Letter) : ℤ := extra (forth z) (back z)
def orbit (z : Wheel Letter) : ℤ := ∑ i : Fin 10, weight (rot z i)
def join (z : Wheel Letter) :=
  Triple (z 4) (z 5) (z 6) ∧ Triple (z 9) (z 0) (z 1) ∧
  Five (z 9) (z 0) (z 1) (z 2) (z 3) ∧ Five (z 7) (z 8) (z 9) (z 0) (z 1) ∧
  Five (z 4) (z 5) (z 6) (z 7) (z 8) ∧ Five (z 2) (z 3) (z 4) (z 5) (z 6)
instance (z) : Decidable (join z) := by unfold join;infer_instance
def rotateCheck (d : Fin 16) (i j : Fin 21) :=
  adj d i j < 0 → ∀ b : Bool, let z := arc (endWord d i b) (endWord d j b)
                            join z → Heavy z → 0 ≤ orbit z
instance (d i j) : Decidable (rotateCheck d i j) := by unfold rotateCheck;infer_instance
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma cycleCheck : ∀ (d : Fin 16) (i j : Fin 21), rotateCheck d i j := by
  intro d
  fin_cases d <;> decide +kernel
end Shore18
end

-- ShoreValid
noncomputable section
namespace Shore18
open Finset Path15
set_option maxHeartbeats 1500000 in
lemma joins {z : Wheel Letter} (g : ∀ i, Good (forth (rot z i))) : join z := by
  have t i := (g i).2.2.1 0 1 2 rfl rfl
  have u i := (g i).2.2.2 0 1 2 3 4 rfl rfl rfl rfl
  exact ⟨t 4,t 9,u 9,u 7,u 4,u 2⟩
set_option maxHeartbeats 1500000 in
lemma negative {z : Wheel Letter} (g : ∀ i, Good (forth (rot z i)))
    (h : Heavy z) (m : weight z < 0) : 0 ≤ orbit z := by
  have zero : rot z 0 = z := by funext i; simp [rot]
  have a : Good (forth z) := zero ▸ g 0
  have e : rev (forth (rot z 5)) = back z := by funext i;fin_cases i <;> rfl
  have v : Last (back z) := e ▸ lastRev (g 5)
  have f : same (forth z) (back z) := ⟨rfl,rfl⟩
  have l : face (forth z) = face (back z) := by unfold face;rw [f.1]
  have aa := funext (last a).1
  have bb := funext v.1
  rw [←tierEq f,←l] at bb
  have c := cycleCheck (tier (forth z)) (seat (forth z)) (seat (back z)) m (face (forth z))
  have ee : arc (forth z) (back z) = z := by funext i;fin_cases i <;> rfl
  rw [aa,bb,ee] at c
  exact c (joins g) h
set_option maxHeartbeats 1500000 in
lemma rr (z : Wheel Letter) (i j : Fin 10) : rot (rot z i) j = rot z (i+j) := by
  funext k;simp [rot,add_assoc]
set_option maxHeartbeats 1500000 in
lemma turn (z : Wheel Letter) (i : Fin 10) : orbit (rot z i) = orbit z := by
  unfold orbit
  refine sum_bij' (fun j _ => i+j) (fun j _ => j-i) (by simp) (by simp)
    (by intro;simp) (by intro;simp) ?_
  intro j _;rw [rr]
set_option maxHeartbeats 1500000 in
lemma tallyTurn (z : Wheel Letter) (i : Fin 10) (c : Letter) : tally (rot z i) c = tally z c := by
  unfold tally
  rw [card_filter,card_filter]
  exact sum_bij' (fun j _ => i+j) (fun j _ => j-i) (by simp) (by simp)
    (by intro;simp) (by intro;simp) (fun _ _ => rfl)
set_option maxHeartbeats 1500000 in
lemma rotation (z : Wheel Letter) (g : ∀ i, Good (forth (rot z i)))
    (h : Heavy z) : 0 ≤ orbit z := by
  by_cases q : ∀ i : Fin 10, 0 ≤ weight (rot z i)
  · exact sum_nonneg fun i _ => q i
  push Not at q
  obtain ⟨i,m⟩ := q
  rw [←turn z i]
  exact negative (fun j => by rw [rr];exact g _) (by
    unfold Heavy at *;simp only [tallyTurn];exact h) m
def valid : Rate where
  cost := pay
  bonus := add
  extra := extra
  base := fun _ h => (atZero h).2
  step := fun _ e _ h => (close e h (packed (by omega) (goodTrim h))).2
  one := fun w h => by rw [(last h).2.1];exact singles _ _
  two := bound2
  three := bound3
  rotation := rotation
end Shore18
end

-- NoThirtySeven
noncomputable section
namespace Mixed
open Finset SimpleGraph Classical Grove Alpine Canopy Ten Direct20
variable {n k : ℕ} {G : SimpleGraph (Fin n)} {D B Y S T U X A V Z : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i j : Fin 2}
set_option maxHeartbeats 1500000 in
lemma cases37 {a b l m q t : ℕ}
    (size : 21+a+b = 37) (cut : 19+2*(m+l) = 21+3*(a+b))
    (h : m+t ≤ b) (d : l ≤ 3*a) (r : l ≤ b+q+2*t)
    (cap : q+t ≤ b) (proj : 10*q+24*t ≤ a*a+5*a)
    (label : l+2*m ≤ 2*a+2*b+t) :
    a = 7 ∧ b = 9 ∧ l = 17 ∧ m = 8 ∧ q = 6 ∧ t = 1 := by
  have : a ≤ 7 := by omega
  interval_cases a <;> omega
set_option maxHeartbeats 1500000 in
theorem no37 (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (no : long G 4) (dark : ¬ Light G col X)
    (anc : Anchored G S 7) (sx : S ⊆ Grove.inner G X)
    (ne : i ≠ j) (sb : S ⊆ B)
    (rb : roots G col i S ⊆ B) (off : Disjoint B (roots G col j S))
    (bx : B ⊆ X) (price : boundary G B = 19) (sz : B.card = 37) : False := by
  have spread (x) (h : x ∈ B) (out : x ∉ S) : (nbr G (roots G col i S) x).card ≤ 1 :=
    separate reg no (Subset.refl X) (fun W xw wx _ _ => (Subset.antisymm xw wx) ▸ dark)
      (by decide) anc sx (bx h) out
  obtain ⟨R,A,F,h,size,cut,ab,fb⟩ := partitionPlus reg anc ne sb rb off spread
  have safe : Safe G := ⟨reg,forest_of_no_ring col (no univ)⟩
  have proj := safe.axis A F
  have label : (∑ x ∈ A, reach G R F x) ≤ 2*A.card := by
    rw [mul_comm]
    exact sum_le_card_nsmul _ _ _ (fun x xa => h.twoBoth le_rfl reg no dark sx (ab.trans bx) (fb.trans bx) xa)
  have := h.rootLow reg
  obtain ⟨l,d,r,c⟩ := h.units reg
  obtain ⟨a,b,t,u,q,v⟩ := cases37 (by omega) (by omega) l d r c (by omega) (by omega)
  rw [a] at proj
  have zero : ∑ x ∈ A, slack (reach G A F x) = 0 := by omega
  have row (x) (m : x ∈ A) :
      arm G A F x 3 + reach G R F x ≤ 2 + arm G A F x 1 := by
    have := slack_top (sumzero zero m)
    have := h.arms reg m
    have := h.twoBoth le_rfl reg no dark sx (ab.trans bx) (fb.trans bx) m
    omega
  have p := sum_le_sum (s:=A) row
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,arm_sum,arm_sum,a] at p
  have := singles G A F
  omega
end Mixed
end

-- RootAxis
noncomputable section
namespace Mixed
open Finset SimpleGraph Classical Grove Alpine Canopy Ten Direct20
variable {n k : ℕ} {G : SimpleGraph (Fin n)} {D B Y S T U X A V Z : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i j : Fin 2}
variable {R F : Finset (Fin n)}
set_option maxHeartbeats 1500000 in
lemma Safe.plus (s : Safe G) (h : ShoreParts G col i j S R A F 7) :
    10*Pairs G A F 2 + 24*Pairs G A F 3 +
      (∑ z ∈ R, reach G A F z * reach G A F z) ≤
    A.card*A.card + 5*A.card + ∑ z ∈ R, ∑ b ∈ F, fan G A z b * fan G A z b := by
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
  have t := s.tot F A (A ∪ R)
  rw [sum_union h.adj.symm,sum_union h.adj.symm] at t
  have := Aggregate G A F
  omega
set_option maxHeartbeats 1500000 in
lemma ShoreParts.boundWing (s : ShoreParts G col i j S R A F 7)
    (reg : ∀ x, (G.neighborSet x).ncard = 3) :
    (∑ z ∈ R, ∑ b ∈ F, fan G A z b * fan G A z b) ≤
    2*(∑ z ∈ R, reach G A F z) ∧
    (∑ z ∈ R, ∑ b ∈ F, fan G A z b * fan G A z b) ≤
    (∑ z ∈ R, reach G A F z) + 2*Pairs G A F 2 := by
  simp_rw [reach_sum (G:=G) (F:=F) (P:=A)]
  rw [sum_comm (s:=R) (t:=F),sum_comm (s:=R) (t:=F),mul_sum,Pairs,card_filter,mul_sum,←sum_add_distrib]
  suffices ∀ b ∈ F, (∑ z ∈ R, fan G A z b * fan G A z b) ≤ 2*(∑ z ∈ R, fan G A z b) ∧
      (∑ z ∈ R, fan G A z b * fan G A z b) ≤ (∑ z ∈ R, fan G A z b) +
        2*(if (nbr G A b).card = 2 then 1 else 0) from
    ⟨sum_le_sum fun b m => (this b m).1,sum_le_sum fun b m => (this b m).2⟩
  intro b m
  have id (z) (l : z ∈ R) :
      fan G A z b = if G.Adj b z then (nbr G A b).card else 0 := by
    rw [fan_eq,adj_comm,erase_eq_of_notMem]
    exact fun p => disjoint_left.mp s.adj l (mem_filter.mp p).1
  have sq (z) (l : z ∈ R) : fan G A z b * fan G A z b =
      if G.Adj b z then (nbr G A b).card * (nbr G A b).card else 0 := by
    rw [id z l]
    split <;> simp
  rw [sum_congr rfl sq,sum_congr rfl id,←sum_filter,←sum_filter,sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul]
  have low := s.few b m
  have high := s.degree reg b
  have hi : (nbr G A b).card ≤ 3 := by omega
  unfold nbr at *
  interval_cases weight : (R.filter (G.Adj b)).card <;>
  interval_cases eq : (A.filter (G.Adj b)).card <;> split_ifs <;> omega
end Mixed
end

-- NoThirtyNine
noncomputable section
namespace Mixed
open Finset SimpleGraph Classical Grove Alpine Canopy Ten Direct20
variable {n k : ℕ} {G : SimpleGraph (Fin n)} {D B Y S T U X A V Z : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i j : Fin 2}
variable {R F : Finset (Fin n)}
set_option maxHeartbeats 1500000 in
lemma Safe.tight39 (s : Safe G) (h : ShoreParts G col i j S R A F 7) :
    10*Pairs G A F 2 + 24*Pairs G A F 3 + 3*(∑ z ∈ A, reach G R F z) ≤
      A.card*A.card + 5*A.card + 42 ∧
    10*Pairs G A F 2 + 24*Pairs G A F 3 + 2*(∑ z ∈ A, reach G R F z) ≤
      A.card*A.card + 5*A.card + 14 + 2*Pairs G A F 2 := by
  have cap := s.plus h
  have wing := h.boundWing s.reg
  have eq : (∑ z ∈ R, reach G A F z) = ∑ z ∈ A, reach G R F z := by
    unfold reach
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => count_sym
  have num : R.card = 7 := by rw [h.eq];exact rootCount col i s.reg h.cycle
  have q (z : ℕ) : 3*z ≤ z*z+2 := by
    by_cases sm : z ≤ 2
    · interval_cases z <;> decide
    nlinarith
  have u := sum_le_sum (s:=R) fun z _ => q (reach G A F z)
  have v := sum_le_sum (s:=R) fun z _ => dd (reach G A F z)
  rw [←mul_sum,sum_add_distrib,sum_const,num,nsmul_eq_mul] at u v
  omega
set_option maxHeartbeats 1500000 in
lemma cases39 {a b l m q t u : ℕ}
    (size : 21+a+b = 39) (cut : 19+2*(m+l) = 21+3*(a+b))
    (h : m+t ≤ b) (d : l ≤ 3*a) (r : l ≤ b+q+2*t)
    (cap : q+t ≤ b) (proj : 10*q+24*t ≤ a*a+5*a)
    (label : l+2*m ≤ u+2*b+t) (high : u ≤ 2*a)
    (g : 10*q+24*t+3*u ≤ a*a+5*a+42)
    (f : 10*q+24*t+2*u ≤ a*a+5*a+14+2*q) :
    a = 8 ∧ b = 10 ∧ u = 16 ∧ q = 7 ∧ t = 1 := by
  have : a ≤ 8 := by omega
  interval_cases a <;> omega
set_option maxHeartbeats 1500000 in
theorem no39 (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (no : long G 4) (dark : ¬ Light G col X)
    (anc : Anchored G S 7) (sx : S ⊆ Grove.inner G X)
    (ne : i ≠ j) (sb : S ⊆ B)
    (rb : roots G col i S ⊆ B) (off : Disjoint B (roots G col j S))
    (bx : B ⊆ X) (price : boundary G B = 19) (sz : B.card = 39) : False := by
  have spread (x) (h : x ∈ B) (out : x ∉ S) : (nbr G (roots G col i S) x).card ≤ 1 :=
    separate reg no (Subset.refl X) (fun W xw wx _ _ => (Subset.antisymm xw wx) ▸ dark)
      (by decide) anc sx (bx h) out
  obtain ⟨R,A,F,h,size,cut,ab,fb⟩ := partitionPlus reg anc ne sb rb off spread
  have safe : Safe G := ⟨reg,forest_of_no_ring col (no univ)⟩
  have proj := safe.axis A F
  have label : (∑ x ∈ A, reach G R F x) ≤ 2*A.card := by
    rw [mul_comm]
    exact sum_le_card_nsmul _ _ _ (fun x xa => h.twoBoth le_rfl reg no dark sx (ab.trans bx) (fb.trans bx) xa)
  have := h.rootLow reg
  obtain ⟨l,d,r,c⟩ := h.units reg
  obtain ⟨g,f⟩ := safe.tight39 h
  obtain ⟨a,b,t,q,v⟩ := cases39 (by omega) (by omega) l d r c (by omega) (h.rootLow reg) label g f
  have two (x) (m : x ∈ A) : 2 ≤ reach G R F x := by
    have le : (∑ z ∈ A, (2-reach G R F z)) + (∑ z ∈ A, reach G R F z) = 2*A.card := by
      rw [←sum_add_distrib,show 2*A.card = ∑ _x ∈ A, (2:ℕ) by simp [mul_comm]]
      exact sum_congr rfl fun z l => Nat.sub_add_cancel (h.twoBoth le_rfl reg no dark sx (ab.trans bx) (fb.trans bx) l)
    have zero : ∑ z ∈ A, (2-reach G R F z) = 0 := by omega
    have := sumzero zero m
    omega
  have row (x) (m : x ∈ A) : arm G A F x 3 ≤ arm G A F x 1 := by
    have := h.arms reg m
    have := two x m
    have := safe.localRow h m two
    omega
  have p := sum_le_sum (s:=A) row
  rw [arm_sum,arm_sum] at p
  have := singles G A F
  omega
end Mixed
end

-- InnerRate
noncomputable section
namespace Interior19
open Finset Path15
abbrev Letter := Fin 12
abbrev Word (k : ℕ) := Seq Letter k
def ColorA (c : Letter) : Prop := c.val < 5 ∨ c = 10
instance (c : Letter) : Decidable (ColorA c) := by unfold ColorA; infer_instance
def valence (c : Letter) : ℤ :=
  if c=0 ∨ c=5 ∨ c=11 then 3 else if c=1 ∨ c=7 ∨ c=10 then 2 else
  if c=3 ∨ c=8 then 1 else 0
def value (c : Letter) : ℤ :=
  20928 - 30656 * (3-valence c) + (if c=10 then 11328 else 0) -
    (if ColorA c then 1536 else 0)
def Valid (c : Letter) : Prop := c ≠ 2 ∧ c ≠ 6
def Edge (x y : Letter) : Prop :=
  (ColorA x ↔ ¬ ColorA y) ∧ 1 ≤ valence x ∧ 1 ≤ valence y ∧
  (x=10 → y=11) ∧ (y=10 → x=11)
def Triple (x y z : Letter) : Prop :=
  2 ≤ valence y ∧ (y=11 → x=10 ∨ z=10) ∧ (x=11 → y≠10 → z≠11)
def Five (x y _z _t u : Letter) : Prop := x=11 → y≠10 → u≠11
def Good {k} (w : Word k) : Prop :=
  (∀ i, Valid (w i)) ∧
  (∀ i j, i.val+1=j.val → Edge (w i) (w j)) ∧
  (∀ i j l, i.val+1=j.val → j.val+1=l.val → Triple (w i) (w j) (w l)) ∧
  (∀ i j l m r, i.val+1=j.val → j.val+1=l.val → l.val+1=m.val → m.val+1=r.val →
      Five (w i) (w j) (w l) (w m) (w r))
def tally (w : Wheel Letter) (c : Letter) := (univ.filter fun i => w i=c).card
def Heavy (w : Wheel Letter) : Prop :=
  3 ≤ tally w 1 ∨ 3 ≤ tally w 7
def prevA {k} (w : Word k) : ℤ :=
  if 0 < k ∧ w ⟨k-1,by omega⟩=10 then 1 else 0
def credit (k : ℕ) (f g : Word k → ℤ) (w : Word k) : ℤ :=
  (valence (tip w) - (if k=0 then 0 else 1)) * f w +
  (if tip w=11 then 2-prevA w else 0) * g w
def arrive (k : ℕ) (f g : Word k → ℤ) (w : Word (k+1)) : ℤ :=
  f (trim w) + if tip (trim w)=11 ∧ tip w=10 then g (trim w) else 0
def input (k : ℕ) (f g : Word k → ℤ) (w : Word (k+1)) : ℤ :=
  2 * (arrive k f g w + arrive k f g (rev w))
def same (w u : Word 5) : Prop := w 0 = u 0 ∧ tip w = tip u
structure Rate where
  cost : (k : ℕ) → Word k → ℤ
  bonus : (k : ℕ) → Word k → ℤ
  extra : Word 5 → Word 5 → ℤ
  base : ∀ w : Word 0, Good w → value (w 0) ≤ credit 0 (cost 0) (bonus 0) w
  step : ∀ k ≤ 3, ∀ w : Word (k+1), Good w →
    input k (cost k) (bonus k) w ≤ 2*(credit (k+1) (cost (k+1)) (bonus (k+1)) w +
      credit (k+1) (cost (k+1)) (bonus (k+1)) (rev w)) + (if k%2=0 then 1536 else 0)
  one : ∀ w, Good w → input 4 (cost 4) (bonus 4) w ≤ 1536
  two : ∀ w u, Good w → Good u → same w u →
    input 4 (cost 4) (bonus 4) w + input 4 (cost 4) (bonus 4) u +
    extra w u + extra u w ≤ 1536
  three : ∀ w u v, Good w → Good u → Good v → same w u → same w v →
    valence (w 0) = 3 → valence (tip w) = 3 →
    input 4 (cost 4) (bonus 4) w + input 4 (cost 4) (bonus 4) u + input 4 (cost 4) (bonus 4) v +
    extra w u + extra u w + extra w v + extra v w + extra u v + extra v u ≤ 1536
  rotation : ∀ z : Wheel Letter, (∀ i, Good (forth (rot z i))) → Heavy z →
    0 ≤ ∑ i : Fin 10, extra (forth (rot z i)) (back (rot z i))
end Interior19
end

-- InnerData
noncomputable section
namespace Interior19
open Path15
def prime (k : ℕ) : ℕ :=
  match k with
  | 0 => 12
  | 1 => 68
  | 2 => 180
  | 3 => 827
  | 4 => 2485
  | 5 => 7713
  | _ => 0
def hashMap (k : ℕ) : ℕ :=
  match k with
  | 0 => 0x90408070600050302000100
  | 1 => 0x150014130b00000a09000800001900001200111018001716000000000c000000000000000700000605000400000000000f000e0d030000020100000000000000
  | 2 => 0x22002100000000000000000000000000130012110900080700000000000000000000000000000036350034000000000010000f0e00000033320031000000000005000403000000003700000000000000000000003000002f2e002d0000000000020d01002c00002b2a0029000000000000000000000000000000000000140000000000002018001f1e001d0017001615000000001c00001b1a0019000000000028000027260025000c000b0a0006000024000023
  | 3 => 0x400000000000000000000000000000000000000000003837003600000000000000000000000035340033000000000000006f006e6d0000000000000000000000000000000000003f003e3d0000004e00006c006b6a0000000000000000000000000000000000003c003b3a000000000000000000005c000000000000000000000000000000000000000000000000000000000000004d004c4b000073000000000000720071700000000000000000000000000000004a0049480000005b005a5900000000000000000000000000000000000000000000000000000000580057560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006900686700000010000000000000000000000000000000000000000000000000660765640605000400000000000021000003000002010000000000000000000000000000000000001800001716001500000000000000000014000013120011000000000000000000000000000000000000000000000000000000000032000000000000000000000000000000000000000000000000002900002827002600000000000000000025000024230022000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000470000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000046004544000000550000000f00000e0d000c0000000000000000000b00000a094308424100000000000000000000630000002000001f1e001d0000003900000000001c00001b1a0019000000000054005352000000000000000000000000000000000000000000000000000000005100504f0000006200616000000000000000310000302f002e0000000000000000002d00002c2b5f2a5e5d000000000000000000000000000000000000000000000000
  | 4 => 0x68006766000000000000000000b20000b1b000af003400000000000000ae0000adac00ab0000000000000000000000000000000000000000000000000000000000000000000000000000000000006f0000000000006e006d6c000000330032310000000000000000000000000000000000000000000000000000000030002f2e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006500646300000000000000000000000000000000000000000000000000000000620061600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005b0000000000d5000000e1e000df000000000000000000000000dedd00dc00000000000000000000000000000000000000000000000000000000a20000000000000000000000005a00595800000000000000000000000000000000000000000000000000000000572d56550000000000000000000000000000000000f40000aa0000a9a800a7000000000000000000a60000a5a400a3000000000000000000000000000000000000000000000000002c002b2a0000000000000000000000000000000000000000000000000000000029002827000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000540000000000000000000000000000f3f200f1000000000000000000000000f0ef00ee00001b000000000091c30000c2c100c0000000000000000000bf0000bebd00bc00000000530052510000000000000000000000000000000000000000000000000000000050264f4e001a00191800000000000000000000000000000000000000000000000000000000170016150000000000000000000000000000000000000000000000000000000000000025002423000000000000000000000000000000000000000000000000000000002200212000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dbda00d9000000000000000000000000d8d700d600000000000000140000000000000000003f0000000000003e003d3c00000000000000000000000000000000000000000000007f00007e7d007c0000000000000000007b00007a79007800000000130012110000000000000000000000000000000000000000000000000000000010000f0e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004c004b4abb0000bab900b8000000000000000000b70000b6b500b400000000004900484700000000000000000000000000000000000000000000000000000000000000000000000000000000edec00eb000000000000000000000000eae900e800000000000000000000000000000000000000000000000000000000b3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000460000000000000000000000000000000000000000000000000000000000000000000000000d000000000000000000000000000000000000000000000000000000000000000000450044430000000000000000000000000000000000000000000000000000000042004140000c000b0a770000767500740000000000000000007300007271007000000000000900080700000000000000000000000000000000000000000000000000000000000000000000000000d40000d3d200d1000000000000000000d0005fcfce00cd00005e005d5c0000000000000000000000000000000000000000000000a10000a09f009e0000000000000000009d00009c9b009a000000000000000000000000000000000000000000000000000000000000000000000000000600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050004030000000000000000000000000000000000000000000000000000000002000100000000e7e600e5000000000000000000000000e4e300e20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009000008f8e008d0000000000000000008c001f8b8a008900001e001d1c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cc0000cbca00c9000000000000000000c80000c7c600c500000000000000000000000000000000000000000000000000000000009900009897009600000000000000000095000094930092000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000003a00393800000000000000000000000000000000000000000000000000000000370036350000000000000000000000000000000000000000880000878600850000000000000000008400008382008100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006b006a690000000000000000000000000000
  | 5 => 0x1111001100000000000000000000000010100010000000000000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b000b0b0000000000000000000000000000000000000000000000000000000003000303000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d000d0d000000000000000000000000000000000800000000000010001010000500050500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007000000000000000000000000000000000000000000090009090000000000000000000000000000000000000000000000000000000001000101000000000000000000000000000f000f0f0000000000000000000000000000000000000000000000000000000007000707000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b000b0b0000000000000000000000040000000000000000000000000000000003000303000000000000000000000000000000000000000000000000000000000e07000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f000f0f00000000000000000000000005000000000000000000000000000000070007070000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d000d0d0000000000000000000000000000000008000000000000100010100005000505000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b000b0b0000000000000000000000040100000000000000000000000000000003000303000000000000000000000000000000000000000000000000000000000e00000000000000000000000000000000000000000000090009090000000000000000000000000000000000000000000000000000000001000101000000000000000000000000000000000000000000000000000000000005000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d000d0d000000000000000000000000000000000800000000000010001010000500050500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000090009090000000000000000000000000000000000000000000000000000000001000101000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000707000700000000000000000000000006060006000000000000030000030300030004000000000000000200000202000200000000000000000000000000000000000000000000000000000d00000b0b000b000e000000000000000c00000a0a000a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000120012120000000000000000000000000000000000000000000000000000000008000808000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d000d0d000000030000030300030000000000000000000200000202000200000300030300000000000000000000000000000000000000000d00000b0b000b0000000000000000000c00000a0a000a000000000000000000000000000000000000000000000505000500000000000000000000000004040004000000000000010000010100010000000000000000000000000000000000000000000000000000000000000000000000000000000000000b0000090900090000000000000000000a000008080008000000000000000000000000000000000000000000000000100010100000000000000000000000000000000000000000000000000000000006000606000000000000000909000900000000000000000000000008080008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b000b0b000000000000000000000000140014140000000000000000000000000100010100000000010000010100010000000000000000000000000000000000000000000000000000000000000000000000000000000000000b0000090900090000000000000000000a0000080800080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000030300030000000000000000000200000202000200000000000000000000000000000000000000000000000000000d00000b0b000b0000000000000000000c00000a0a000a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e000e0e000000000000000000000000000000000000000000000000000000000600060600000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000010100010000000000000000000000000000000000000000000000000000000000000000000000000000000000000b0000090900090000000000000000000a0000080800080000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a000a0a0000000000000000000000000000000000000000000000000000000002000202000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c000c0c000000000000000000000000000000000000000000000000000000000400040400000000000000000000000000000000000000000000000000000000000000000009000000000000110011110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006000000000000000000000000000000000000000000080008080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e000e0e0000000000000000000000000000000000000000000000000000000006000606000000000000000000000000000000000000000009000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000130000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a000a0a0000000000000000000000000000000000000000000000000000000002000202000000000000000000000000000000000000000000000000000000000006000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e000e0e00000000000000000000000004000000000000000000000000000000060006060000000000000000000000000000000000000000090000000000000000000000000000000000000000000000000000000000000c000c0c0000000000000000000000000000130000000000000000000000000004000404000000000000000000000000000000000000000000000000000000000000000000090000000000001100111100000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a000a0a0000000000000000000000000000000000000000000000000000000002000202000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080008080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000130013130000000000000000000000000c000c0c00000000000000000000000009000909000000000000000000000000040004040000000000000000000000000000000000000000000000000000000000000000000900000000000011001111000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e000e0e00000000000000000000000008000808000000000000000000000000040004040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000070700070009000000000000000700000606000600000000000000000000000000000000000000000000000000001200000f0f000f0013000000000000001100000e0e000e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000110011110000000000000000000000000000000000000000000000000000000007000707000000000000000000000000080000070700070000000000000000000700000606000600000000000000000000000000000000000000000000000000001200000f0f000f0000000000030300031100000e0e000e000000000002020002000000000000000000000000000000000000000000000000000000000000000000000000000000060000050500050000000000000000000500000404000400000000000000000000000000000000000000000000000000001000000d0d000d0000000000000000000f00000c0c000c000000000000000000000000000000000c000c0c0000000000000000000000000000000000000000000000000000000002000202000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f000f0f1111001100000000000000000000000010100010000000000000000005000505000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000060000050500050000000000000000000500000404000400000000000000000000000000000000000000000000000000001000000d0d000d0000000000010100010f00000c0c000c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000140000000000000a000a0a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000070700070000000000000000000700000606000600000000000000000000000000000000000000001111001100001200000f0f000f0000001010001000001100000e0e000e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000060000050500050000000000000000000500000404000400000000000000000000000000000000000000000000000000001000000d0d000d0000000000000000000f00000c0c000c00000000000000000000000000000000000000000000000000000000000000000000000000000000000007000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014000000000000000000000000000000000f000f0f000000000000000000000000000000000000000000000000000000000700070700000000000000000000000000000000000000000000000000000000
  | _ => 0
def cashMap (k : ℕ) : ℕ :=
  match k with
  | 0 => 0x86d0200006e101ed0086d020020800019cc07a8021940
  | 1 => 0x80f6200008090218c080001e80079d0200007b0e20000800020000815f20a447ce82000077501da8080002000079f22012080002000080d021344
  | 2 => 0x80c020000800020120800020d6081939f8bc8000200007d00200008000200007e1b9f8bc8000200007d27205b08000200008000200008000203008000208d080002057c80afa0a44800020a4480c01fde48000200007c102000080001f6e280002000080001f58480002012080c0204448000200008068200008399209a2
  | 3 => 0x8180200008000202228000200008000200008000206008000200008000200008013a00788000200008000200008000200007feca00008000200008000200007e801ff8880002000080002000080001fe448000205b080002000080002000080002000081322000080002000080001fe20816ca08d080002000080002000080002000080872000080002013e80002000080002000080002000080002000080002000080001f95e7fc4200008000200008000200007f7c9fb508000200008000200008000200008000200007f001ffa08000200008000203008000200008057e00008000200008000200008180200007fa82020e8010a000080002000081802000081a8a04b0
  | 4 => 0x2030080002000080602000080c02030080002000080002000080002000080002000080002000080002000080002000080002000080002000080002004e80c020000801e2003c80002000080002000080002000080002000080002000080002000080002000080002000080002011180002000080002000080002000080002000080002000080002000080002000080002000080002000080002000080002000080002000080001ff228000200008000200008000200008000202e080002000080002000080002000080002008080c02000080002015980002000080002000080392000080002000080002000080002000080001ff228000200007fc420000800020300802f603008000200008000200008000200007fc02000080c02000080002021c80002000080002000080002000080872010e8000200008000200008037a000080002000080c02000080c0203008000200008000200008000200008000200008000200008000200008000200008000200008000200008013a00008000200008000200008000200008000200008000200008000200008000200008000200008000200008000200008000200008000200008000200008000200007f40201518000200008000200008000200008000200008000200008041e00008057e02c48000200008000200008000200008000200008000200008000200008000200007fd4200008000201d880602000080002000080002000080002000080002000080a0200008021e0258
  | _ => 0
def addMap (k : ℕ) : ℕ :=
  match k with
  | 0 => 0x800020000800020000800020000800020000800020000
  | 1 => 0x800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000
  | 2 => 0x7f7620000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000
  | 3 => 0x8000200008000200008000200008000200008000200008000200008000200008000200008000200008000200008000200008000200008000200008000200008000200008000200008000200008000200008000200008000200008000200008000200008000200008000200008000200008000200008000200008000200008000200007f792000080002000080002000080001fde4800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000
  | 4 => 0x2000080002000080002000080002000080002000080002000080002000080002000080002000080002000080002000080002000080002000080002000080002000080002000080002000080002000080002000080002000080002000080002000080002000080002000080002000080002000080002000080002000080002000080002000080002000080002000080002000080002000080002000080002000080002000080002000080002000080002000080002000080001ff1280002000080002000080002000080002000080002000080002000080002000080002000080002000080002000080002000080002000080002000080002000080002000080002000080001fef2800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000800020000
  | _ => 0
def num (k : ℕ) : ℕ :=
  match k with
  | 0 => 10
  | 1 => 26
  | 2 => 56
  | 3 => 116
  | 4 => 245
  | _ => 0
def decodeMap (k : ℕ) : ℕ :=
  match k with
  | 0 => 0xb00000900000800000700000500000a000004000003000001000000
  | 1 => 0xba0000b30000b10000b00000830000810000800000730000710000700000530000510000500000ab00003b00003800003700003500001b00001800001700001500000b000008000007000005
  | 2 => 0xbab000b18000b17000b15000b08000b07000b0500081b00081800081700081500080b00080800080700080500071b00071800071700071500070b00070800070700070500051b00051800051700051500050b000508000507000505000aba000ab3000ab1000ab00003ba0003730003710003700003530003510003500001ba0001730001710001700001530001510001500000ba000073000071000070000053000051000050
  | 3 => 0xbaba00bab300bab100bab000b17300b17100b17000b15300b15100b15000b07300b07100b07000b05300b05100b0500081ba0081730081710081700081530081510081500080ba0080730080710080700080530080510080500071ba0071730071710071700071530071510071500070ba0070730070710070700070530070510070500051ba0051730051710051700051530051510051500050ba00507300507100507000505300505100505000abab00ab1800ab1700ab1500ab0800ab0700ab05003bab00371b00371800371700371500370b00370800370700370500351b00351800351700351500350b003508003507003505001bab00171b00171800171700171500170b00170800170700170500151b00151800151700151500150b001508001507001505000bab00071b00071800071700071500070b00070800070700070500051b00051800051700051500050b000508000507000505
  | 4 => 0xbabab0bab180bab170bab150bab080bab070bab050b17180b17170b17150b17080b17070b17050b15180b15170b15150b15080b15070b15050b07180b07170b07150b07080b07070b07050b05180b05170b05150b05080b05070b0505081bab08171b08171808171708171508170b08170808170708170508151b08151808151708151508150b081508081507081505080bab08071b08071808071708071508070b08070808070708070508051b08051808051708051508050b080508080507080505071bab07171b07171807171707171507170b07170807170707170507151b07151807151707151507150b071508071507071505070bab07071b07071807071707071507070b07070807070707070507051b07051807051707051507050b070508070507070505051bab05171b05171805171705171505170b05170805170705170505151b05151805151705151505150b051508051507051505050bab05071b05071805071705071505070b05070805070705070505051b05051805051705051505050b0505080505070505050ababa0abab30abab10abab00ab1730ab1710ab1700ab1530ab1510ab1500ab0730ab0710ab0700ab0530ab0510ab05003baba03bab303bab103bab00371ba0371730371710371700371530371510371500370ba0370730370710370700370530370510370500351ba0351730351710351700351530351510351500350ba03507303507103507003505303505103505001baba01bab301bab101bab00171ba0171730171710171700171530171510171500170ba0170730170710170700170530170510170500151ba0151730151710151700151530151510151500150ba01507301507101507001505301505101505000baba00bab300bab100bab00071ba0071730071710071700071530071510071500070ba0070730070710070700070530070510070500051ba0051730051710051700051530051510051500050ba005073005071005070005053005051005050
  | _ => 0
def endpointMap : ℕ := 0xababab000000000000000000000000000000000000000000000000000000000000000000abab18abab08ab1718ab1708ab1518ab1508ab0718ab0708ab0518ab0508000000000000000000000000000000000000000000000000000000000000000000abab17abab07ab1717ab1707ab1517ab1507ab0717ab0707ab0517ab0507000000000000000000000000000000000000000000000000000000000000000000abab15abab05ab1715ab1705ab1515ab1505ab0715ab0705ab0515ab05053babab371bab37171b37170b37151b37150b370bab37071b37070b37051b37050b351bab35171b35170b35151b35150b350bab35071b35070b35051b35050b0000000000000000003bab183bab083717183717083715183715083707183707083705183705083517183517083515183515083507183507083505183505080000000000000000003bab173bab073717173717073715173715073707173707073705173705073517173517073515173515073507173507073505173505070000000000000000003bab153bab053717153717053715153715053707153707053705153705053517153517053515153515053507153507053505153505051babab171bab17171b17170b17151b17150b170bab17071b17070b17051b17050b151bab15171b15170b15151b15150b150bab15071b15070b15051b15050b0000000000000000001bab181bab081717181717081715181715081707181707081705181705081517181517081515181515081507181507081505181505080000000000000000001bab171bab071717171717071715171715071707171707071705171705071517171517071515171515071507171507071505171505070000000000000000001bab151bab051717151717051715151715051707151707051705151705051517151517051515151515051507151507051505151505050babab071bab07171b07170b07151b07150b070bab07071b07070b07051b07050b051bab05171b05170b05151b05150b050bab05071b05070b05051b05050b0000000000000000000bab180bab080717180717080715180715080707180707080705180705080517180517080515180515080507180507080505180505080000000000000000000bab170bab070717170717070715170715070707170707070705170705070517170517070515170515070507170507070505170505070000000000000000000bab150bab05071715071705071515071505070715070705070515070505051715051705051515051505050715050705050515050505
def incomingMap : ℕ := 0x80002000080002000080002000080002000080002000080002000080002000080002000080002000080002000080c02000080002000080002000080002000080002000080002000080872021f8000200008037a000080002030080c02030080002000080002000080002000080002000080002000080002021c80c02000080002000080c02000080c02030080c02000080002000080002000080002000080002000080002000080c02030080002000080002030080002030080c02030080c02000080002000080002004e80c020000800020000801e201ce80002000080002030080c020000800020000800f2000080002000080002011180002000080002000080002000080002000080002000080002000080002000080002000080002000080002000080b82000080002000080002000080002000080002000080002000080566000080202000080002000080002000080392030080002000080002000080001ff0080c0200008000200007fc42021c800020000802f6000080c02000080002000080002004e80c02000080001fd0080726018080002000080002030080c0200008041e015f80c0200008000200008000201118000200008000200008000200007f40201518000200008000200008000201078057e02c480002000080002000080b82000080002000080002000080001fd008054600008000200008056600008061e015f80b12000080002000080392030080002000080002000080001ff008000201518000200007fc42021c8000201078087202c480c02000080002000080002004e80c0200007fd42000080942030080002000080002030080c02000080a02008780a52000080002000080002011180002000080002000080001ff508000201d88000200008000200008000202808021e025880002000080002000080b8200008000200008000200007fd42000080762000080002000080566000080c02008780962000080002000080392030080002000080002000080001fe5080c0201d88000200007fc42021c800020280805120258
def pairMap (k : ℕ) : ℕ :=
  match k with
  | 0 => 0x100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080000f2c0796100008000400020001000080000f2c200010000800040600796100001e580f2c07961000080004000079603cb08000400020001000080004000079603cb080004000200003cb080000f2c079603cb0800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020000ff808003c060200010000800040002000102308000400020001000080000f2c0796100008000400020001000080038f2c079610000800040000796100001e580f2c07961000080004000200003cb08000400020001000080004060079603cb080004000079603cb080000f2c079603cb0800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004060200010000800040002000100008000400007961000080003fc7203a900008000402720001000080004000079603cb08000400020001000080004000079603cb080004000203a83cb080000f2c079603cb08000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100001e580f2c200010000800040002000102301e580f2c20001000080000f2c200003cb01e580f2c20001000080000f2c0796100008000400020001000080000f2c079610000800040270796100001e580f2c07961000080004000079603cb08000400020001000080004000079603cb080004000200003cb080000f2c079603cb0
  | 1 => 0x1000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200003cb08000400020001000080004034200003cb080004000200003cb080000f2c079603cb08000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000403420001000080004000200010000800040002000100008000400020001004080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200003cb0800040002000100008000400020000ff5080004000200003cb080003f8a200003cb08000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200003cb08000400020001000080004000200003cb08000400020001000080000f2c200003cb080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080000f2c2000100008000400020001004080003f8a20001000080000f2c20000fd001e580f2c200010000800040000796100008000400020001000080004000200010000800040002000100001e58400020001000080004000200003cb08000400020001000080004000200003cb080004000200003cb080000f2c200003cb0
  | 2 => 0x100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080000f2c200003cb080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200003cb08000400020001000080000f2c200003cb080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080000f2c2000100008000400020001000080000f2c20001000080004000200003cb01e580f2c200010000800040002000100008000400020001000080004000200010000800040002000100001e58400020001000080004000200003cb08000400020001000080004000200003cb08000400020001000080000f2c200003cb0
  | 3 => 0x3cb0800040002000100001e580f2c20001000080000f2c07961000080004000079603cb080000f2c079603cb08000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100001e5840002000100008000400007961000080004000200003cb080004000200003cb01e5840000796100001e580f2c20001000080004000079603cb08000402c200003cb01e5840002000100001e580f2c200003cb01e580f2c2000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000402c200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080000f2c20001000080004000200003cb080004000200003cb01e5840002000100001e580f2c200003cb01e580f2c07961000080004000200003cb01e5840002000100001e580f2c20001000080000f2c0796100001e580f2c0796100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400007961000080004000200003cb01e5840002000100001e580f2c20001000080000f2c0796100001e580f2c079603cb0800040002000100001e580f2c20001000080000f2c07961000080004000079603cb080000f2c079603cb0800040002000100008000400020001000080004000200010000800040002000100008000400020001000080000f2c20001000080004000079603cb080004000200003cb01e5840002000100001e580f2c200003cb01e580f2c079610000800040002000100001e5840002000100001e580f2c20001000080000f2c0796100001e580f2c079603cb0800040002000100001e580f2c20001000080000f2c07961000080004000079603cb080000f2c079603cb0
  | 4 => 0x1000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040000796100008000400020001000080004000200010000800040002000100008000400007961000080004000079603cb08000400020001000080004000200003cb080004000200003cb080000f2c079603cb08000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200003cb0800040002000100008000400020001000080004000200003cb080004000079603cb0800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200e500008000400020001000080004000200003cb08000400020001000080004000200003cb080004000200e4fec880000f2c1fd903cb080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080000f2c200010000800040002000100008000400020001000080000f2c2000100001e580f2c200010000800040000796100008000400020001000080004000079610000800040001fd9100001e583fb207961000080004000079603cb08000400020001000080004000200003cb080004000200003cb080000f2c079603cb0
  | 5 => 0x1000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200003cb08000400020001000080004000200003cb080004000200003cb080000f2c079603cb08000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200003cb080004000200010000800040002000100008000400020001000080004000200003cb08000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200003cb080004000200010000800040002000100008000400020001000080004000200003cb080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080000f2c20001000080004000200010000800040002000100008000400020000fff280000f2c200010000800040000796100008000400020001000080004000200010000800040002000100008000400007961000080004000200003cb08000400020001000080004000200003cb080004000200003cb080000f2c079603cb0
  | 6 => 0x100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200003cb0800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200003cb08000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080000f2c200010000800040002000100008000400020001000080004000200010000800040002000100008000400007961000080004000200003cb08000400020001000080004000200003cb08000400020001000080000f2c079603cb0
  | 7 => 0x3cb0800040002000100001e580f2c20001000080000f2c07961000080004000079603cb080000f2c079603cb08000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100001e584000200010000800040000796100008000400020001000080004000200003cb01e5840002000100001e580f2c20001000080004000079603cb080004000200003cb01e5840002000100001e580f2c200003cb01e580f2c20001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080000f2c20001000080004000200003cb080004000200003cb01e5840002000100001e580f2c2000100001e580f2c079610000800040002000100001e5840002000100001e58400020001000080003fa0079610000800040000796100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400007961000080004000200003cb01e5840002000100001e583fa020001000080000f2c0796100001e580f2c079603cb0800040002000100001e580f2c20001000080000f2c07961000080004000079603cb080000f2c079603cb0800040002000100008000400020001000080004000200010000800040002000100008000400020001000080000f2c20001000080004000200003cb080004000200010000800040002000100001e580f2c20001000080000f2c079610000800040002000100001e5840002000100001e58400020001000080000f2c07961000080004000079603cb0800040002000100001e580f2c20001000080000f2c07961000080004000079603cb080000f2c079603cb0
  | 8 => 0x1000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040000796100008000400020001000080000f2c200010000800040002000100008000400020001000080004000079603cb0800040002000100008000400007961000080004000200003cb080004000079610000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080000f2c0796100008000400020001000080000f2c2000100008000400007961000080000f2c20001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200003cb0800040002000100008000400007961000080004000200003cb0800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040000796100008000400020001000080000f2c20001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000
  | 9 => 0x1000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200003cb0800040002000100008000400020001000080004000200003cb080000f2c2000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200003cb08000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080000f2c2000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000
  | 10 => 0x100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000
  | 11 => 0x3cb0800040002000100001e580f2c20001000080000f2c07961000080004000079603cb080004000200003cb08000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100001e584000200010000800040000796100008000400020001000080004000200003cb01e58400020001000080000f2c20001000080004000079603cb080004000200003cb01e5840002000100001e580f2c20001000080000f2c20001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080000f2c20001000080004000200003cb080004000200010000800040002000100001e580f2c20001000080004000079610000800040002000100001e58400020001000080000f2c20001000080000f2c079610000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400007961000080004000200003cb01e5840002000100001e580f2c20001000080000f2c07961000080004000079603cb0800040002000100001e580f2c20001000080000f2c07961000080004000079603cb080004000200003cb080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200003cb08000400020001000080000f2c2000100008000400020001000080004000079603cb080004000200010000
  | 12 => 0x1000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080000f2c079610000800040000796100001e580f2c079610000800040002000100008000400020001000080004000079603cb080004000200003cb080000f2c079603cb080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000079603cb080004000200003cb080000f2c079603cb080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100001e580f2c20001000080000f2c200003cb01e580f2c200010000800040002000100008000400020001000080000f2c079610000800040000796100001e580f2c079610000800040002000100008000400020001000080004000079603cb080004000200003cb080000f2c079603cb0
  | 13 => 0x1000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080000f2c079610000800040000796100001e580f2c079610000800040002000100008000400020001000080004000079603cb080004000200003cb080000f2c079603cb080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000079603cb080004000200003cb080000f2c079603cb080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100001e580f2c20001000080000f2c20000fd001e580f2c200010000800040002000100008000400020001000080000f2c079610000800040000796100001e580f2c079610000800040002000100008000400020001000080004000079603cb080004000200003cb080000f2c079603cb0
  | 14 => 0x1000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080000f2c079610000800040002000100001e580f2c079610000800040002000100008000400020001000080004000079603cb08000400020001000080000f2c079603cb08000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100001e580f2c079610000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100001e580f2c2000100001e584000200003cb01e580f2c200010000800040002000100008000400020001000080000f2c07961000080000f2c2000100001e580f2c079610000800040002000100008000400020001000080004000079603cb08000400007961000080000f2c079603cb0
  | 15 => 0x100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200003cb0
  | _ => 0
end Interior19
end

-- InnerKeys
noncomputable section
namespace Interior19
open Path15
instance (x : Letter) : Decidable (Valid x) := by unfold Valid; infer_instance
instance (x y : Letter) : Decidable (Edge x y) := by unfold Edge; infer_instance
instance (x y z : Letter) : Decidable (Triple x y z) := by unfold Triple; infer_instance
instance (x y z t u : Letter) : Decidable (Five x y z t u) := by unfold Five; infer_instance
instance (z : Wheel Letter) : Decidable (Heavy z) := by unfold Heavy; infer_instance
def get (a n i : ℕ) := (a >>> (n*i)) % (1 <<< n)
def code : (k : ℕ) → Word k → ℕ
 | 0,w => (w 0).val
 | k+1,w => 16*code k (trim w) + (tip w).val
def ix (k : ℕ) (w : Word k) := get (hashMap k) 8 (code k w % prime k)
def pay (k : ℕ) (w : Word k) : ℤ := (get (cashMap k) 18 (ix k w) : ℤ) - 131072
def add (k : ℕ) (w : Word k) : ℤ := (get (addMap k) 18 (ix k w) : ℤ) - 131072
def readWord (k x : ℕ) : Word k := fun j => ⟨get x 4 (k-j.val)%12,by omega⟩
def pool (k : ℕ) (i : ℕ) : Word k := readWord k (get (decodeMap k) 24 i)
def rank (x : Letter) : ℕ :=
  if x=0 ∨ x=5 then 0 else if x=1 ∨ x=7 then 1 else if x=3 ∨ x=8 then 2 else 3
def face (w : Word 5) := decide (ColorA (w 0))
def tier (w : Word 5) : Fin 16 :=
  let x := rank (w 0)
  let y := rank (tip w)
  ⟨(if face w then 4*x+y else 4*y+x)%16,by omega⟩
def seat (w : Word 5) : Fin 21 := ⟨ix 5 w % 21,by omega⟩
def endWord (d : Fin 16) (i : Fin 21) (b : Bool) : Word 5 :=
  let w := readWord 5 (get endpointMap 24 (d.val*21+i.val))
  if b then w else rev w
def due (d : Fin 16) (i : Fin 21) : ℤ :=
  (get incomingMap 18 (d.val*21+i.val) : ℤ) - 131072
def adj (d : Fin 16) (i j : Fin 21) : ℤ :=
  (get (pairMap d.val) 17 (i.val*21+j.val) : ℤ) - 65536
def extra (w u : Word 5) : ℤ := adj (tier w) (seat w) (seat u)
def extend {k} (w : Word k) (x : Letter) : Word (k+1) :=
  fun i => if h : i.val ≤ k then w ⟨i.val,by omega⟩ else x
def next {k} (w : Word k) (x : Letter) : Prop :=
  Valid x ∧ Edge (tip w) x ∧
  (1 ≤ k → Triple (w ⟨k-1,by omega⟩) (tip w) x) ∧
  (3 ≤ k → Five (w ⟨k-3,by omega⟩) (w ⟨k-2,by omega⟩) (w ⟨k-1,by omega⟩) (tip w) x)
instance {k} (w : Word k) (x : Letter) : Decidable (next w x) := by unfold next;infer_instance
def Packed (k : ℕ) (w : Word k) :=
  ix k w < num k ∧ ∀ j, pool k (ix k w) j = w j
instance (k) (w : Word k) : Decidable (Packed k w) := by unfold Packed;infer_instance
def Check (k : ℕ) (w : Word (k+1)) :=
  Packed (k+1) w ∧ input k (pay k) (add k) w ≤ 2*(credit (k+1) (pay (k+1)) (add (k+1)) w +
  credit (k+1) (pay (k+1)) (add (k+1)) (rev w)) + (if k%2=0 then 1536 else 0)
instance (k) (w : Word (k+1)) : Decidable (Check k w) := by unfold Check;infer_instance
def Last (w : Word 5) :=
  (∀ j, endWord (tier w) (seat w) (face w) j = w j) ∧
  input 4 (pay 4) (add 4) w = 2*due (tier w) (seat w) ∧
  (valence (w 0)=3 → valence (tip w)=3 → tier w=0 ∨ tier w=3)
instance (w) : Decidable (Last w) := by unfold Last;infer_instance
lemma goodTrim {k} {w : Word (k+1)} (h : Good w) : Good (trim w) := by
  exact ⟨fun i => h.1 i.castSucc,fun i j => h.2.1 i.castSucc j.castSucc,
    fun i j l => h.2.2.1 i.castSucc j.castSucc l.castSucc,
    fun i j l m r => h.2.2.2 i.castSucc j.castSucc l.castSucc m.castSucc r.castSucc⟩
lemma goodNext {k} {w : Word (k+1)} (h : Good w) : next (trim w) (tip w) := by
  exact ⟨h.1 _,h.2.1 _ _ rfl,fun _ => h.2.2.1 _ _ _ (by simp;omega) rfl,
    fun _ => h.2.2.2 _ _ _ _ _ (by simp;omega) (by simp;omega) (by simp;omega) rfl⟩
lemma glue {k} (w : Word (k+1)) : extend (trim w) (tip w) = w := by
  funext i;unfold extend trim tip
  split <;> exact congrArg w (Fin.ext (by simp <;> omega))
end Interior19
end

-- InnerStep
noncomputable section
namespace Interior19
open Path15
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma beginCheck : ∀ x : Letter, Valid x → Packed 0 (fun _ => x) ∧
  value x ≤ credit 0 (pay 0) (add 0) (fun _ => x) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma step0 : ∀ i : Fin (num 0), ∀ x, next (pool 0 i) x → Check 0 (extend (pool 0 i) x) :=
  by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma step1 : ∀ i : Fin (num 1), ∀ x, next (pool 1 i) x → Check 1 (extend (pool 1 i) x) :=
  by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma step2 : ∀ i : Fin (num 2), ∀ x, next (pool 2 i) x → Check 2 (extend (pool 2 i) x) :=
  by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma step3 : ∀ i : Fin (num 3), ∀ x, next (pool 3 i) x → Check 3 (extend (pool 3 i) x) :=
  by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma step4 : ∀ i : Fin (num 4), ∀ x, next (pool 4 i) x → Last (extend (pool 4 i) x) :=
  by decide +kernel
end Interior19
end

-- InnerPair
noncomputable section
namespace Interior19
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma singles : ∀ (d : Fin 16) (i : Fin 21), 2*due d i ≤ 1536 :=
  by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma doubles : ∀ (d : Fin 16) (i j : Fin 21),
    2*due d i + 2*due d j + adj d i j + adj d j i ≤ 1536 := by
  intro d
  fin_cases d <;> decide +kernel
def Tri (d : Fin 16) (i j k : Fin 21) :=
    2*due d i + 2*due d j + 2*due d k + adj d i j + adj d j i + adj d i k +
    adj d k i + adj d j k + adj d k j ≤ 1536
instance (d i j k) : Decidable (Tri d i j k) := by unfold Tri;infer_instance
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma triples0 : ∀ i j k, Tri 0 i j k := by
  intro i
  fin_cases i <;> decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma triples3 : ∀ i j k, Tri 3 i j k := by
  intro i
  fin_cases i <;> decide +kernel
end Interior19
end

-- InnerBound
noncomputable section
namespace Interior19
open Path15
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma stepReverse : ∀ i : Fin (num 4), ∀ x, next (pool 4 i) x →
    Last (rev (extend (pool 4 i) x)) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma atZero {w : Word 0} (h : Good w) :
    Packed 0 w ∧ value (w 0) ≤ credit 0 (pay 0) (add 0) w := by
  have eq : (fun _ : Fin 1 => w 0) = w := by
    funext j;fin_cases j;rfl
  have := beginCheck (w 0) (h.1 0)
  rw [eq] at this
  exact this
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma lift {k} {w : Word (k+1)} (h : Good w) (a : Packed k (trim w)) {P : Word (k+1) → Prop}
    (b : ∀ i : Fin (num k), ∀ x, next (pool k i) x → P (extend (pool k i) x)) : P w := by
  have t := b ⟨_,a.1⟩ (tip w)
  change next (pool k (ix k (trim w))) (tip w) →
    P (extend (pool k (ix k (trim w))) (tip w)) at t
  rw [funext a.2,glue] at t
  exact t (goodNext h)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma close {k} (m : k ≤ 3) {w : Word (k+1)} (h : Good w)
    (a : Packed k (trim w)) : Check k w := by
  refine lift h a ?_
  rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 by omega) with rfl|rfl|rfl|rfl
  · exact step0
  · exact step1
  · exact step2
  · exact step3
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma packed {k} (m : k ≤ 4) {w : Word k} (h : Good w) : Packed k w := by
  induction k with
  | zero => exact (atZero h).1
  | succ k ih => exact (close (by omega) h (ih (by omega) (goodTrim h))).1
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma last {w : Word 5} (h : Good w) : Last w :=
  lift h (packed le_rfl (goodTrim h)) step4
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma lastRev {w : Word 5} (h : Good w) : Last (rev w) :=
  lift (P:=fun u => Last (rev u)) h (packed le_rfl (goodTrim h)) stepReverse
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma tierEq {w u} (h : same w u) : tier w = tier u := by
  apply Fin.ext; simp only [tier,face,h.1,h.2];rfl
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma bound2 (w u : Word 5) (m : Good w) (n : Good u) (h : same w u) :
    input 4 (pay 4) (add 4) w + input 4 (pay 4) (add 4) u + extra w u + extra u w ≤ 1536 := by
  unfold extra
  rw [(last m).2.1,(last n).2.1,←tierEq h]
  exact doubles _ _ _
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma bound3 (w u v : Word 5) (l : Good w) (m : Good u) (n : Good v)
    (h : same w u) (g : same w v) (p : valence (w 0)=3) (q : valence (tip w)=3) :
    input 4 (pay 4) (add 4) w + input 4 (pay 4) (add 4) u + input 4 (pay 4) (add 4) v +
    extra w u + extra u w + extra w v + extra v w + extra u v + extra v u ≤ 1536 := by
  unfold extra
  rw [(last l).2.1,(last m).2.1,(last n).2.1,←tierEq h,←tierEq g]
  rcases (last l).2.2 p q with a|a <;> rw [a]
  · exact triples0 (seat w) (seat u) (seat v)
  · exact triples3 (seat w) (seat u) (seat v)
end Interior19
end

-- InnerCircle
noncomputable section
namespace Interior19
open Finset Path15
def weight (z : Wheel Letter) : ℤ := extra (forth z) (back z)
def orbit (z : Wheel Letter) : ℤ := ∑ i : Fin 10, weight (rot z i)
def join (z : Wheel Letter) :=
  Triple (z 4) (z 5) (z 6) ∧ Triple (z 9) (z 0) (z 1) ∧
  Five (z 9) (z 0) (z 1) (z 2) (z 3) ∧ Five (z 7) (z 8) (z 9) (z 0) (z 1) ∧
  Five (z 4) (z 5) (z 6) (z 7) (z 8) ∧ Five (z 2) (z 3) (z 4) (z 5) (z 6)
instance (z) : Decidable (join z) := by unfold join;infer_instance
def rotateCheck (d : Fin 16) (i j : Fin 21) :=
  adj d i j < 0 → ∀ b : Bool, let z := arc (endWord d i b) (endWord d j b)
                            join z → Heavy z → 0 ≤ orbit z
instance (d i j) : Decidable (rotateCheck d i j) := by unfold rotateCheck;infer_instance
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma cycleCheck : ∀ (d : Fin 16) (i j : Fin 21), rotateCheck d i j := by
  intro d
  fin_cases d <;> decide +kernel
end Interior19
end

-- InnerFinish
namespace Interior19
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma finish {n a p : ℕ} (lo : 41 ≤ n) (hi : n ≤ 58) (cut : p ≤ 19) (le : a ≤ n)
    (c : 20928*(n:ℤ)-30656*p+11328*7-1536*a ≤ 768*a*((n:ℤ)-a)) : False := by
  have check : ∀ (n a : Fin 59), 41 ≤ n.val →
      768*(a.val:ℤ)*((n.val:ℤ)-a.val) <
        20928*(n.val:ℤ)-30656*19+11328*7-1536*a.val := by decide +kernel
  have := check ⟨n,by omega⟩ ⟨a,by omega⟩ lo
  simp only at this
  omega
end Interior19

-- InnerValid
noncomputable section
namespace Interior19
open Finset Path15
set_option maxHeartbeats 1500000 in
lemma joins {z : Wheel Letter} (g : ∀ i, Good (forth (rot z i))) : join z := by
  have t i := (g i).2.2.1 0 1 2 rfl rfl
  have u i := (g i).2.2.2 0 1 2 3 4 rfl rfl rfl rfl
  exact ⟨t 4,t 9,u 9,u 7,u 4,u 2⟩
set_option maxHeartbeats 1500000 in
lemma negative {z : Wheel Letter} (g : ∀ i, Good (forth (rot z i)))
    (h : Heavy z) (m : weight z < 0) : 0 ≤ orbit z := by
  have zero : rot z 0 = z := by funext i; simp [rot]
  have a : Good (forth z) := zero ▸ g 0
  have e : rev (forth (rot z 5)) = back z := by funext i;fin_cases i <;> rfl
  have v : Last (back z) := e ▸ lastRev (g 5)
  have f : same (forth z) (back z) := ⟨rfl,rfl⟩
  have l : face (forth z) = face (back z) := by unfold face;rw [f.1]
  have aa := funext (last a).1
  have bb := funext v.1
  rw [←tierEq f,←l] at bb
  have c := cycleCheck (tier (forth z)) (seat (forth z)) (seat (back z)) m (face (forth z))
  have ee : arc (forth z) (back z) = z := by funext i;fin_cases i <;> rfl
  rw [aa,bb,ee] at c
  exact c (joins g) h
set_option maxHeartbeats 1500000 in
lemma rr (z : Wheel Letter) (i j : Fin 10) : rot (rot z i) j = rot z (i+j) := by
  funext k;simp [rot,add_assoc]
set_option maxHeartbeats 1500000 in
lemma turn (z : Wheel Letter) (i : Fin 10) : orbit (rot z i) = orbit z := by
  unfold orbit
  refine sum_bij' (fun j _ => i+j) (fun j _ => j-i) (by simp) (by simp)
    (by intro;simp) (by intro;simp) ?_
  intro j _;rw [rr]
set_option maxHeartbeats 1500000 in
lemma tallyTurn (z : Wheel Letter) (i : Fin 10) (c : Letter) : tally (rot z i) c = tally z c := by
  unfold tally
  rw [card_filter,card_filter]
  exact sum_bij' (fun j _ => i+j) (fun j _ => j-i) (by simp) (by simp)
    (by intro;simp) (by intro;simp) (fun _ _ => rfl)
set_option maxHeartbeats 1500000 in
lemma rotation (z : Wheel Letter) (g : ∀ i, Good (forth (rot z i)))
    (h : Heavy z) : 0 ≤ orbit z := by
  by_cases q : ∀ i : Fin 10, 0 ≤ weight (rot z i)
  · exact sum_nonneg fun i _ => q i
  push Not at q
  obtain ⟨i,m⟩ := q
  rw [←turn z i]
  exact negative (fun j => by rw [rr];exact g _) (by
    unfold Heavy at *;simp only [tallyTurn];exact h) m
def valid : Rate where
  cost := pay
  bonus := add
  extra := extra
  base := fun _ h => (atZero h).2
  step := fun _ e _ h => (close e h (packed (by omega) (goodTrim h))).2
  one := fun w h => by rw [(last h).2.1];exact singles _ _
  two := bound2
  three := bound3
  rotation := rotation
end Interior19
end

-- InnerMarks
noncomputable section
namespace Interior19
open Finset SimpleGraph Classical Grove Alpine Canopy Ten Direct20 Path15
variable {n k : ℕ} {G : SimpleGraph (Fin n)} {D B Y S T U X A V Z W : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i j : Fin 2} {x y z u v : Fin n}
structure Local (G : SimpleGraph (Fin n)) (col : G.Coloring (Fin 2)) (i : Fin 2)
    (A S W : Finset (Fin n)) : Prop where
  reg : ∀ x, (G.neighborSet x).ncard = 3
  no : long G 4
  anc : Anchored G S 7
  sx : S ⊆ Grove.inner G W
  sa : S ⊆ A
  ra : roots G col i S ⊆ A
  off : ∀ j, i ≠ j → Disjoint A (roots G col j S)
  spread : ∀ x ∈ A, x ∉ S → (nbr G (roots G col i S) x).card ≤ 1
  dark : ¬ Mixed.Light G col W
  sub : A ⊆ W
variable (r : Local G col i A S W)
include r
set_option maxHeartbeats 1500000 in
lemma Local.sdegree (m : x ∈ S) : (nbr G S x).card = 2 := by
  have one : (nbr G Sᶜ x).card = 1 := by
    rw [← Set.ncard_coe_finset,show (↑(nbr G Sᶜ x) : Set (Fin n)) =
      G.neighborSet x \ (S : Set (Fin n)) by ext;simp [nbr,and_comm],r.anc.out _ m]
  have := degreeSplit r.reg S x
  omega
set_option maxHeartbeats 1500000 in
lemma Local.onlyS (m : x ∈ S) (c : col x = i) (a : y ∈ A) (e : G.Adj x y) :
    y ∈ S := by
  by_contra h
  exact disjoint_left.mp (r.off (col y) (c ▸ col.valid e)) a
    (mem_filter.mpr ⟨mem_compl.mpr h,rfl,fun z => mem_compl.mp (z x e.symm) m⟩)
set_option maxHeartbeats 1500000 in
lemma Local.ad (m : x ∈ S) (c : col x = i) : (nbr G A x).card = 2 := by
  have eq : nbr G A x = nbr G S x := by
    apply Subset.antisymm _ (filter_subset_filter _ r.sa)
    exact fun y u => mem_filter.mpr ⟨r.onlyS m c (mem_filter.mp u).1 (mem_filter.mp u).2,(mem_filter.mp u).2⟩
  rw [eq,r.sdegree m]
set_option maxHeartbeats 1500000 in
lemma Local.bd (m : x ∈ S) (c : col x ≠ i) : (nbr G A x).card = 3 :=
  (mem_filter.mp (ExteriorFinal.insideOpp r.reg r.sa r.ra m c)).2
set_option maxHeartbeats 1500000 in
lemma Local.noreturn (xs : x ∈ S) (xt : G.Adj x y) (yz : G.Adj y z)
    (zu : G.Adj z u) (uv : G.Adj u v) (vs : v ∈ S)
    (ya : y ∈ A) (za : z ∈ A) (ua : u ∈ A)
    (out : y ∉ S) (p : x ≠ z) (q : y ≠ u) : False := by
  have zo : z ∉ S := fun zm => p (r.anc.indep xt.symm yz
    (fun h => out (h.mpr xs)) (fun h => out (h.mpr zm)))
  have uo : u ∉ S := by
    intro um
    have ne : col x ≠ i := fun e => out (r.onlyS xs e ya xt)
    exact zo (r.onlyS um (by have := col.valid xt;have := col.valid yz;have := col.valid zu;omega) za zu.symm)
  have yr : y ∈ roots G col i S := by
    have := col.valid xt
    have ne : col x ≠ i := fun e => out (r.onlyS xs e ya xt)
    exact mem_filter.mpr ⟨mem_compl.mpr out,by omega,fun h => mem_compl.mp (h x xt.symm) xs⟩
  have ur : u ∈ roots G col i S := by
    have := col.valid uv
    have ne : col v ≠ i := fun e => uo (r.onlyS vs e ua uv.symm)
    exact mem_filter.mpr ⟨mem_compl.mpr uo,by omega,fun h => mem_compl.mp (h v uv) vs⟩
  exact q (card_le_one.mp (r.spread z za zo) y (mem_filter.mpr ⟨yr,yz.symm⟩) u (mem_filter.mpr ⟨ur,zu⟩))
end Interior19
end

-- InnerTag
noncomputable section
namespace Interior19
open Finset SimpleGraph Classical Grove Alpine Canopy Ten Direct20 Path15
variable {n k : ℕ} {G : SimpleGraph (Fin n)} {D B Y S T U X A V Z W : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i j : Fin 2} {x y z u v : Fin n}
def tag (col : G.Coloring (Fin 2)) (i : Fin 2) (A S : Finset (Fin n)) (x : Fin n) : Letter :=
  if x ∈ S then (if col x = i then 10 else 11)
  else if col x = i then
    (if (nbr G A x).card = 3 then 0 else if (nbr G A x).card = 2 then 1 else
     if (nbr G A x).card = 1 then 3 else 4)
  else
    (if (nbr G A x).card = 3 then 5 else if (nbr G A x).card = 2 then 7 else
     if (nbr G A x).card = 1 then 8 else 9)
set_option maxHeartbeats 1500000 in
lemma validTag : Valid (tag col i A S x) := by
  unfold tag Valid;split_ifs <;> decide
set_option maxHeartbeats 1500000 in
lemma color : ColorA (tag col i A S x) ↔ col x = i := by
  unfold tag;split_ifs <;> simp_all [ColorA]
set_option maxHeartbeats 1500000 in
lemma ten : tag col i A S x = 10 ↔ x ∈ S ∧ col x = i := by
  unfold tag;split_ifs <;> simp_all
set_option maxHeartbeats 1500000 in
lemma eleven : tag col i A S x = 11 ↔ x ∈ S ∧ col x ≠ i := by
  unfold tag;split_ifs <;> simp_all
variable (r : Local G col i A S W)
include r
set_option maxHeartbeats 1500000 in
lemma Local.val : valence (tag col i A S x) = ((nbr G A x).card : ℤ) := by
  by_cases xs : x ∈ S
  · by_cases c : col x = i
    · rw [ten.mpr ⟨xs,c⟩,r.ad xs c];rfl
    rw [eleven.mpr ⟨xs,c⟩,r.bd xs c];rfl
  have := smallNbr r.reg A x
  unfold tag
  rw [if_neg xs]
  interval_cases h : (nbr G A x).card <;> split <;> rfl
set_option maxHeartbeats 1500000 in
lemma Local.edge (a : x ∈ A) (b : y ∈ A) (h : G.Adj x y) :
    Edge (tag col i A S x) (tag col i A S y) := by
  have c := col.valid h
  unfold Edge
  rw [color,color,r.val,r.val,ten,eleven,ten,eleven]
  refine ⟨by omega,?_,?_,fun ⟨m,e⟩ => ⟨r.onlyS m e b h,by omega⟩,
    fun ⟨m,e⟩ => ⟨r.onlyS m e a h.symm,by omega⟩⟩
  · exact_mod_cast (card_pos.mpr (show (nbr G A x).Nonempty from ⟨y,mem_filter.mpr ⟨b,h⟩⟩) :
      1 ≤ (nbr G A x).card)
  · exact_mod_cast (card_pos.mpr (show (nbr G A y).Nonempty from ⟨x,mem_filter.mpr ⟨a,h.symm⟩⟩) :
      1 ≤ (nbr G A y).card)
set_option maxHeartbeats 1500000 in
lemma Local.triple (a : x ∈ A) (b : z ∈ A) (h : G.Adj x y) (l : G.Adj y z) (ne : x ≠ z) :
    Triple (tag col i A S x) (tag col i A S y) (tag col i A S z) := by
  have c := col.valid h
  have d := col.valid l
  unfold Triple
  simp only [r.val,ne_eq,ten,eleven]
  refine ⟨?_,?_,?_⟩
  · have e := one_lt_card.mpr (show ∃ r ∈ nbr G A y, ∃ t ∈ nbr G A y, r ≠ t from
      ⟨x,mem_filter.mpr ⟨a,h.symm⟩,z,mem_filter.mpr ⟨b,l⟩,ne⟩)
    omega
  · rintro ⟨m,n⟩
    by_cases q : x ∈ S
    · exact .inl ⟨q,by omega⟩
    by_cases p : z ∈ S
    · exact .inr ⟨p,by omega⟩
    exact (ne (r.anc.indep h.symm l (fun e => q (e.mp m)) (fun e => p (e.mp m)))).elim
  · rintro ⟨m,n⟩ t ⟨p,_⟩
    have q : y ∉ S := fun e => t ⟨e,by omega⟩
    exact ne (r.anc.indep h.symm l (fun e => q (e.mpr m)) (fun e => q (e.mpr p)))
set_option maxHeartbeats 1500000 in
lemma Local.good {p : Route n k} (h : Walks G A p) : Good (tag col i A S ∘ p) := by
  refine ⟨fun _ => validTag,fun a b e => r.edge (h.mem _) (h.mem _) (h.edge a b e),
    fun a b c e f => r.triple (h.mem _) (h.mem _) (h.edge a b e) (h.edge b c f)
      (h.step a c (by omega)),?_⟩
  intro a b c d t e f g j q l m
  obtain ⟨ma,na⟩ := eleven.mp q
  exact r.noreturn ma (h.edge a b e) (h.edge b c f) (h.edge c d g) (h.edge d t j) (eleven.mp m).1
    (h.mem _) (h.mem _) (h.mem _) (fun u => l (ten.mpr ⟨u,by have := col.valid (h.edge a b e);omega⟩))
    (h.step a c (by omega)) (h.step b d (by omega))
end Interior19
end

-- InnerHeavy
noncomputable section
namespace Interior19
open Finset SimpleGraph Classical Grove Alpine Canopy Ten Direct20 Path15
variable {n k : ℕ} {G : SimpleGraph (Fin n)} {D B Y S T U X A V Z W : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i j : Fin 2} {x y z u v : Fin n}
variable {w : Wheel (Fin n)} (r : Local G col i A S W)
include r
set_option maxHeartbeats 1500000 in
lemma Local.scar (a : Around G A w) (h : A ⊆ X) (t : Fin 10)
    (exc : w t ∈ Ten.exits G X) :
    (tag col i A S (w t) = 1 ∨ tag col i A S (w t) = 10) ∧ col (w t) = i ∨
    tag col i A S (w t) = 7 ∧ col (w t) ≠ i := by
  have eq : t-1+1=t := sub_add_cancel _ _
  have low := (r.triple (a.mem (t-1)) (a.mem (t+1))
    (show G.Adj (w (t-1)) (w t) by simpa [eq] using a.edge (t-1)) (a.edge t)
    (fun h => (show ∀ x : Fin 10,x-1 ≠ x+1 by decide) t (a.inj h))).1
  rw [r.val] at low
  have := degreeOut r.reg exc
  have high : (nbr G A (w t)).card ≤ (nbr G X (w t)).card :=
    card_le_card (filter_subset_filter _ h)
  have size : (nbr G A (w t)).card = 2 := by omega
  by_cases m : w t ∈ S
  · have c : col (w t) = i := by by_contra q;have := r.bd m q;omega
    exact .inl ⟨.inr (ten.mpr ⟨m,c⟩),c⟩
  by_cases c : col (w t) = i
  · exact .inl ⟨.inl (by simp [tag,m,c,size]),c⟩
  exact .inr ⟨by simp [tag,m,c,size],c⟩
set_option maxHeartbeats 1500000 in
lemma Local.heavy (a : Around G A w) : Heavy (tag col i A S ∘ w) := by
  let L (c : Letter) := univ.filter fun t => tag col i A S (w t) = c
  have ax := r.sub
  have dark := r.dark
  let C := univ.image w
  let f : Fin 10 ↪ Fin n := ⟨w,a.inj⟩
  have anchor : Anchored G C 5 := by
    obtain ⟨l,s⟩ := clean (f:=f) (S:=C) (by decide) r.reg a.edge
      (fun j h => by by_contra! p;exact r.no _ _ (by omega) h) rfl
    exact ⟨by simp [C,card_image_of_injective _ a.inj],⟨inferInstance,f,rfl,a.edge⟩,l,s⟩
  have cx : C ⊆ W := image_subset_iff.mpr (fun _ _ => ax (a.mem _))
  by_contra h
  change ¬ (3 ≤ (L 1).card ∨ 3 ≤ (L 7).card) at h
  refine dark ⟨C,anchor,cx,Mixed.fewmissing r.reg col anchor cx ?_⟩
  intro j
  let J := C.filter fun x => x ∈ Ten.exits G W ∧ col x ≠ j
  have cover : J ⊆ (if j=i then L 7 else L 1).image w := by
    intro x m
    obtain ⟨c,e,p⟩ := mem_filter.mp m
    obtain ⟨u,_,rfl⟩ := mem_image.mp c
    refine mem_image.mpr ⟨u,?_,rfl⟩
    rcases r.scar a ax u e with ⟨q,d⟩|⟨q,d⟩
    · rw [if_neg (by omega)]
      rcases q with q|q
      · exact mem_filter.mpr ⟨mem_univ _,q⟩
      have := (mem_filter.mp (r.sx (ten.mp q).1)).2
      have := degreeOut r.reg e
      omega
    rw [if_pos (by omega)]
    exact mem_filter.mpr ⟨mem_univ _,q⟩
  refine (card_le_card cover).trans (card_image_le.trans ?_)
  split <;> omega
end Interior19
end

-- InnerBin
noncomputable section
namespace Interior19
open Finset SimpleGraph Classical Grove Alpine Canopy Ten Direct20 Path15
variable {n k : ℕ} {G : SimpleGraph (Fin n)} {D B Y S T U X A V Z W : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i j : Fin 2} {x y z u v : Fin n}
variable (r : Local G col i A S W)
include r
def pairedCost (col : G.Coloring (Fin 2)) (i : Fin 2) (A S : Finset (Fin n)) (P : Rate) (p q : Route n 5) :=
    P.extra (tag col i A S ∘ p) (tag col i A S ∘ q)
set_option maxHeartbeats 1500000 in
lemma Local.rotates (P : Rate) :
    0 ≤ ∑ z ∈ circles G A, pairedCost col i A S P (forth z) (back z) := by
  let F (z : Wheel (Fin n)) := pairedCost col i A S P (forth z) (back z)
  have h : 0 ≤ ∑ z ∈ circles G A, ∑ i : Fin 10, F (rot z i) :=
    sum_nonneg fun z m => P.rotation (tag col i A S ∘ z)
      (fun t => r.good ((mem_circles.mp m).spin t).first) (r.heavy (mem_circles.mp m))
  rw [sum_comm] at h
  simp_rw [rotate_sum] at h
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  change 0 ≤ ∑ z ∈ circles G A, F z
  omega
set_option maxHeartbeats 1500000 in
lemma Local.correction (P : Rate) :
    0 ≤ ∑ p ∈ paths G A 5, ∑ q ∈ others G A p, pairedCost col i A S P p q := by
  refine (r.rotates P).trans (le_of_eq ?_)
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
  refine ⟨arc p q,mem_circles.mpr (paired col r.no (mem_paths.mp a) (mem_paths.mp d) e f),?_⟩
  simp only [forth_arc,back_arc (p:=p) (q:=q) e]
def bundlePrice (col : G.Coloring (Fin 2)) (i : Fin 2) (A S : Finset (Fin n)) (P : Rate) (p : Route n 5) :=
    input 4 (P.cost 4) (P.bonus 4) (tag col i A S ∘ p) + ∑ q ∈ others G A p, pairedCost col i A S P p q
set_option maxHeartbeats 1500000 in
lemma Local.chargeBound (P : Rate) {u : Fin n × Fin n} :
    ∑ p ∈ bin G A 5 u, bundlePrice col i A S P p ≤ 1536 := by
  let B := bin G A 5 u
  let w (p : Route n 5) := tag col i A S ∘ p
  let E (p q : Route n 5) := P.extra (w p) (w q)
  let W (p : Route n 5) := input 4 (P.cost 4) (P.bonus 4) (w p)
  have ex (p) (m : p ∈ B) : ends p = u := (mem_filter.mp m).2
  have co (p q) (mp : p ∈ B) (mq : q ∈ B) : same (w p) (w q) := by
    obtain ⟨a,c⟩ := Prod.mk.inj ((ex p mp).trans (ex q mq).symm)
    exact ⟨congrArg (tag col i A S) a,congrArg (tag col i A S) c⟩
  have eq (p) (m : p ∈ B) : others G A p = B.erase p := by
    ext q
    simp [others,B,bin,ex p m,eq_comm,and_comm,and_assoc]
  have rewrite : (∑ p ∈ B, bundlePrice col i A S P p) = ∑ p ∈ B, (W p + ∑ q ∈ B.erase p, E p q) :=
    by

    apply sum_congr rfl;intro p m
    unfold bundlePrice;rw [eq p m];rfl
  have good (p) (m : p ∈ B) : Good (w p) := r.good (mem_paths.mp (mem_filter.mp m).1)
  change (∑ p ∈ B, bundlePrice col i A S P p) ≤ _
  rw [rewrite]
  have r' (v) : (nbr G A v).card ≤ 3 := by have := degreeSplit r.reg A v;omega
  have c := capEnds (A:=A) (u:=u) col r.no
  change B.card ≤ _ ∧ B.card ≤ _ at c
  have cases : B.card=0 ∨ B.card=1 ∨ B.card=2 ∨ B.card=3 := by have := r' u.1;omega
  rcases cases with h|h|h|h
  · rw [card_eq_zero.mp h,sum_empty];omega
  · obtain ⟨p,hp⟩ := card_eq_one.mp h
    simpa [hp,W] using P.one (w p) (good p (by simp [hp]))
  · obtain ⟨p,q,d,e⟩ := card_eq_two.mp h
    have z := P.two (w p) (w q) (good _ (by simp [e])) (good _ (by simp [e])) (co p q (by simp [e]) (by simp [e]))
    rw [e]
    simp [d,d.symm]
    change W p+W q+E p q+E q p≤_ at z
    omega
  · obtain ⟨p,q,t,d,f,g,e⟩ := card_eq_three.mp h
    have mp : p ∈ B := by simp [e]

    have a : valence (w p 0) = 3 ∧ valence (tip (w p)) = 3 := by
      have l := congrArg Prod.fst (ex p mp)
      have v := congrArg Prod.snd (ex p mp)
      change p 0 = _ at l
      change tip p = _ at v
      change valence (tag col i A S (p 0)) = _ ∧ valence (tag col i A S (tip p)) = _
      rw [l,v,r.val,r.val]
      have := r' u.1
      have := r' u.2
      omega
    have z := P.three (w p) (w q) (w t) (good _ mp) (good _ (by simp [e])) (good _ (by simp [e]))
      (co p q mp (by simp [e])) (co p t mp (by simp [e])) a.1 a.2
    rw [e]
    simp [d,d.symm,f,f.symm,g,g.symm]
    change W p+W q+W t+E p q+E q p+E p t+E t p+E q t+E t q ≤ _ at z
    omega
end Interior19
end

-- InnerPack
noncomputable section
namespace Interior19
open Finset SimpleGraph Classical Grove Alpine Canopy Ten Direct20 Path15
variable {n k : ℕ} {G : SimpleGraph (Fin n)} {D B Y S T U X A V Z W : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i j : Fin 2} {x y z u v : Fin n}
variable (r : Local G col i A S W)
include r
set_option maxHeartbeats 1500000 in
lemma Local.target_bound (P : Rate) (u : Fin n × Fin n) :
    (∑ _p ∈ bin G A 1 u, (1536:ℤ)) + (∑ _p ∈ bin G A 3 u, (1536:ℤ)) +
    (∑ p ∈ bin G A 5 u, bundlePrice col i A S P p) ≤ (1536:ℤ) := by
  have no := r.no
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
      exact r.chargeBound P
    rw [vanish (j:=5) p h (by decide) (by decide) (by decide),sum_empty,add_zero]
    have m : (bin G A 3 u).card=1 := le_antisymm (low (by decide) (by decide)) (card_pos.mpr ⟨p,h⟩)
    simp [m]
  rw [vanish (j:=5) p h (by decide) (by decide) (by decide),
    vanish (j:=3) p h (by decide) (by decide) (by decide)]
  have m : (bin G A 1 u).card=1 := le_antisymm (low (by decide) (by decide)) (card_pos.mpr ⟨p,h⟩)
  simp [m]
def countA (col : G.Coloring (Fin 2)) (i : Fin 2) (A : Finset (Fin n)) :=
  (A.filter fun t => col t = i).card
set_option maxHeartbeats 1500000 in
omit r in
lemma cap (col : G.Coloring (Fin 2)) (i : Fin 2) :
    ((targets G col A).card : ℤ) ≤ 2*countA col i A*((A.card:ℤ)-countA col i A) := by
  let L := A.filter (fun v => col v = i)
  let R := A.filter (fun v => ¬ col v = i)
  have size : L.card+R.card=A.card := card_filter_add_card_filter_not _
  have split : targets G col A ⊆ (L ×ˢ R) ∪ (R ×ˢ L) := by
    rintro ⟨x,y⟩ h
    obtain ⟨m,e⟩ := mem_filter.mp h
    obtain ⟨l,r⟩ := mem_product.mp m
    change col x ≠ col y at e
    simp [L,R,l,r]
    omega
  have cmp := (card_le_card split).trans (card_union_le _ _)
  rw [card_product,card_product,mul_comm R.card,←two_mul,←mul_assoc] at cmp
  change _ ≤ 2*L.card*((A.card:ℤ)-L.card)
  rw [show (A.card:ℤ)-L.card = R.card by omega]
  exact_mod_cast cmp
set_option maxHeartbeats 1500000 in
lemma Local.upper (P : Rate) :
    (∑ _p ∈ paths G A 1, (1536:ℤ)) + (∑ _p ∈ paths G A 3, (1536:ℤ)) +
    (∑ p ∈ paths G A 5, input 4 (P.cost 4) (P.bonus 4) (tag col i A S ∘ p)) ≤
      3072*countA col i A*((A.card:ℤ)-countA col i A) := by
  have q := sum_le_sum (s:=targets G col A) (fun u _ => r.target_bound P u)
  rw [sum_add_distrib,sum_add_distrib,mass col (by decide),mass col (by decide),mass col (by decide)] at q
  simp only [bundlePrice,sum_add_distrib] at q
  have z := r.correction P
  have cmp := cap (A:=A) col i
  simp only [sum_const,nsmul_eq_mul] at q ⊢
  linarith only [q,cmp,z]
end Interior19
end

-- InnerGain
noncomputable section
namespace Interior19
open Finset SimpleGraph Classical Grove Alpine Canopy Ten Direct20 Path15
variable {n k : ℕ} {G : SimpleGraph (Fin n)} {D B Y S T U X A V Z W : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i j : Fin 2} {x y z u v : Fin n}
variable {p : Route n k} (r : Local G col i A S W)
include r
set_option maxHeartbeats 1500000 in
lemma Local.bonus (a : Walks G A p) (isB : tag col i A S (tip p) = 11) :
    (((nexts G A p).filter (fun v => tag col i A S v = 10)).card : ℤ)
      = 2-prevA (tag col i A S ∘ p) := by
  let R := (nbr G A (tip p)).filter fun v => tag col i A S v = 10
  have two : R.card = 2 := by
    obtain ⟨m,c⟩ := eleven.mp isB
    rw [show R = nbr G S (tip p) by
      ext t
      simp only [R,nbr,mem_filter,ten]
      constructor
      · exact fun ⟨⟨_,e⟩,s,_⟩ => ⟨s,e⟩
      rintro ⟨s,e⟩
      exact ⟨⟨r.sa s,e⟩,s,by have := col.valid e;omega⟩]
    exact r.sdegree m
  unfold nexts prevA
  split
  next h =>
    rw [if_neg (by omega)]
    change (R.card:ℤ) = _
    omega
  next h =>
    let v := p ⟨k-1,by omega⟩
    have vm : v ∈ nbr G A (tip p) :=
      mem_filter.mpr ⟨a.mem _,(a.edge _ _ (by simp;omega)).symm⟩
    rw [show ((nbr G A (tip p)).erase v).filter (fun v => tag col i A S v = 10) =
        R.erase v by ext; simp [R,and_assoc]]
    by_cases q : tag col i A S v = 10
    · rw [card_erase_of_mem (mem_filter.mpr ⟨vm,q⟩ : v ∈ R),if_pos ⟨by omega,q⟩]
      rw [two];norm_num
    rw [erase_eq_of_notMem (show v ∉ R from fun m => q (mem_filter.mp m).2),
      if_neg (fun m => q m.2)]
    rw [two];norm_num
set_option maxHeartbeats 1500000 in
lemma Local.cost (a : Walks G A p) :
    ((nexts G A p).card:ℤ) =
      valence (tip (tag col i A S ∘ p)) - (if k=0 then 0 else 1) := by
  change _ = valence (tag col i A S (tip p)) - _
  rw [r.val]
  unfold nexts
  split
  · simp
  next h =>
    have y : p ⟨k-1,by omega⟩ ∈ nbr G A (tip p) :=
      mem_filter.mpr ⟨a.mem _,(a.edge _ _ (by simp;omega)).symm⟩
    rw [card_erase_of_mem y]
    have := card_pos.mpr (show (nbr G A (tip p)).Nonempty from ⟨_,y⟩)
    omega
set_option maxHeartbeats 1500000 in
lemma Local.stepCredit (a : Walks G A p) (f g : Word k → ℤ) :
    (∑ v ∈ nexts G A p, arrive k f g (tag col i A S ∘ append p v)) =
      credit k f g (tag col i A S ∘ p) := by
  let w := tag col i A S ∘ p
  have m (v) : trim (tag col i A S ∘ append p v) = w := by
    change tag col i A S ∘ trim (append p v) = _
    rw [trim_append]
  have t (v) : tip (tag col i A S ∘ append p v) = tag col i A S v := by
    change tag col i A S (tip (append p v)) = _
    rw [tip_append]
  simp only [arrive,m,t,sum_add_distrib,sum_const,nsmul_eq_mul,r.cost a,credit]
  by_cases h : tip w = 11
  · simp only [h,true_and,if_true,←sum_filter,sum_const,nsmul_eq_mul,r.bonus a h,w]
  simp only [h,false_and,if_false,sum_const_zero,zero_mul,w]
set_option maxHeartbeats 1500000 in
lemma Local.growCost (f g : Word k → ℤ) :
    (∑ u ∈ paths G A (k+1), input k f g (tag col i A S ∘ u)) =
      4 * ∑ u ∈ paths G A k, credit k f g (tag col i A S ∘ u) := by
  let F (u : Route n (k+1)) := arrive k f g (tag col i A S ∘ u)
  change (∑ u ∈ paths G A (k+1), 2*(F u + F (rev u))) = _
  rw [←mul_sum,sum_add_distrib,sum_rev,←two_mul,←mul_assoc]
  have h : (∑ u ∈ paths G A (k+1), F u) = ∑ u ∈ paths G A k, ∑ v ∈ nexts G A u, F (append u v) := by
    rw [sum_sigma']
    refine sum_bij' (fun u _ => ⟨trim u,tip u⟩) (fun u _ => append u.1 u.2) ?_ ?_ ?_ ?_ ?_
    · intro u m
      exact mem_sigma.mpr ⟨mem_paths.mpr (cutWalk (mem_paths.mp m)),closeWalk (mem_paths.mp m)⟩
    · intro u m
      exact mem_paths.mpr (Path15.extend (mem_paths.mp (mem_sigma.mp m).1) (mem_sigma.mp m).2)
    · intro u _
      exact Fin.snoc_init_self u
    · rintro ⟨u,v⟩ _
      simp
    intro u _
    exact congrArg F (Fin.snoc_init_self u).symm
  rw [h]
  exact congrArg (fun t : ℤ => 4*t) (sum_congr rfl fun _ m => r.stepCredit (mem_paths.mp m) f g)
end Interior19
end

-- InnerTotal
noncomputable section
namespace Interior19
open Finset SimpleGraph Classical Grove Alpine Canopy Ten Direct20 Path15
variable {n k : ℕ} {G : SimpleGraph (Fin n)} {D B Y S T U X A V Z W : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i j : Fin 2} {x y z u v : Fin n}
def creditSum (col : G.Coloring (Fin 2)) (i : Fin 2) (A S : Finset (Fin n)) (P : Rate) (k : ℕ) :=
  ∑ p ∈ paths G A k, credit k (P.cost k) (P.bonus k) (tag col i A S ∘ p)
variable (r : Local G col i A S W)
include r
set_option maxHeartbeats 1500000 in
lemma Local.step_bound (P : Rate) (h : k≤3) :
    4*creditSum col i A S P k ≤ 4*creditSum col i A S P (k+1) +
    ∑ _p ∈ paths G A (k+1), (if k%2=0 then (1536:ℤ) else 0) := by
  let F (u : Route n (k+1)) := credit (k+1) (P.cost (k+1)) (P.bonus (k+1)) (tag col i A S ∘ u)
  have a : (∑ u ∈ paths G A (k+1), input k (P.cost k) (P.bonus k) (tag col i A S ∘ u)) ≤
      ∑ u ∈ paths G A (k+1), (2*(F u + F (rev u)) + (if k%2=0 then 1536 else 0)) :=
    sum_le_sum fun u m => P.step _ h (tag col i A S ∘ u) (r.good (mem_paths.mp m))
  rw [r.growCost, sum_add_distrib,←mul_sum,sum_add_distrib,sum_rev,←two_mul,←mul_assoc] at a
  exact a
set_option maxHeartbeats 1500000 in
lemma Local.total :
    (∑ x ∈ A, value (tag col i A S x)) =
      20928*(A.card:ℤ)-30656*boundary G A+11328*7-1536*countA col i A := by
  let I := S.filter fun x => col x = i
  have small : I.card = 7 := by
    have a := (Direct20.Force.exterior_count col i r.reg r.anc.out r.anc.indep).1
    have b := (Direct20.Force.exterior_count (S:=∅) col i r.reg (by simp) (by simp)).1
    simp only [compl_empty,card_empty,add_zero] at b
    have eq : I.card + (Sᶜ.filter fun z => col z = i).card =
        (univ.filter fun z => col z = i).card := by
      have := card_filter_add_card_filter_not (s:=univ.filter fun z => col z = i) (fun z => z ∈ S)
      have j (A : Finset (Fin n)) : ((univ.filter fun z => col z = i).filter (fun z => z ∈ A)) = A.filter (fun z => col z = i) := by ext;simp [and_comm]
      rw [j,show ((univ.filter fun z => col z = i).filter (fun z => z ∉ S)) = Sᶜ.filter (fun z => col z = i) by ext; simp [and_comm]] at this
      exact this
    have := r.anc.size
    omega
  have cost (x) : 3-valence (tag col i A S x) = (((nbr G univ x) \ A).card:ℤ) := by
    rw [r.val,show (nbr G univ x) \ A = nbr G Aᶜ x by ext; simp [nbr,and_comm]]
    have := degreeSplit r.reg A x
    omega
  have inside : (A.filter fun x => x ∈ S ∧ col x = i) = I := by
    ext x; simp only [mem_filter,I]; exact ⟨fun h => h.2,fun h => ⟨r.sa h.1,h⟩⟩
  simp only [value,cost,color,ten,sum_sub_distrib,sum_add_distrib,←mul_sum,←sum_filter,inside,
    sum_const,nsmul_eq_mul,small]
  simp [countA,boundary,mul_comm]
  apply sum_congr rfl;intro x _;congr 2;ext;simp [nbr]
set_option maxHeartbeats 1500000 in
lemma Local.start_bound (P : Rate) :
    20928*(A.card:ℤ)-30656*boundary G A+11328*7-1536*countA col i A
      ≤ creditSum col i A S P 0 := by
  rw [←r.total]
  let val x := value (tag col i A S x)
  have z : (∑ a ∈ A, val a) = ∑ p ∈ paths G A 0, val (p 0) := by
    refine sum_bij' (fun a _ => fun _ : Fin 1 => a) (fun p _ => p 0) ?_ ?_ (fun _ _ => rfl) ?_ (fun _ _ => rfl)
    · intro a m
      exact mem_paths.mpr ⟨fun _ => m,fun i j e => by omega,fun i j e => by omega⟩
    · exact fun _ m => (mem_paths.mp m).mem _
    intro p _;funext i; exact congrArg p (Fin.ext (by omega))
  change (∑ a ∈ A, val a) ≤ _
  rw [z]
  exact sum_le_sum fun p m => P.base (tag col i A S ∘ p) (r.good (mem_paths.mp m))
set_option maxHeartbeats 1500000 in
lemma Local.impossible (P : Rate) (lo : 41 ≤ A.card) (hi : A.card ≤ 58) (cut : boundary G A ≤ 19) : False := by
  have a := r.start_bound P
  have c := r.step_bound P (k:=0) (by decide)
  have d := r.step_bound P (k:=1) (by decide)
  have e := r.step_bound P (k:=2) (by decide)
  have f := r.step_bound P (k:=3) (by decide)
  have g := r.upper P
  rw [r.growCost] at g
  change _ + 4*creditSum col i A S P 4 ≤ _ at g
  simp only [show 0%2=0 by decide,show 1%2≠0 by decide,
    if_true,if_false,sum_const_zero,add_zero] at c d e f
  apply finish (a:=countA col i A) lo hi cut (card_le_card (filter_subset _ _))
  linarith only [a,c,d,e,f,g]
end Interior19
end

-- ThickAway
noncomputable section
namespace Descent
open Finset SimpleGraph Classical Grove Alpine Canopy Ten Direct20
variable {n : ℕ} {G : SimpleGraph (Fin n)} {D B Y S T U X A V Z : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i j : Fin 2}
set_option maxHeartbeats 1500000 in
lemma nineteen (reg : ∀ x, (G.neighborSet x).ncard = 3) (no : long G 4)
    (dark : ¬ Mixed.Light G col X)
    (anc : Anchored G S 7) (sx : S ⊆ Grove.inner G X)
    (ne : i ≠ j) (sb : S ⊆ B) (rb : roots G col i S ⊆ B)
    (off : Disjoint B (roots G col j S)) (bx : B ⊆ X) (p : boundary G B = 19) :
    59 ≤ B.card := by
  have sz := Mixed.deepSeven reg no dark anc sx ne sb rb off bx (by omega)
  have := Fourteen.parity reg B
  have h37 : B.card ≠ 37 := Mixed.no37 reg no dark anc sx ne sb rb off bx p
  have h39 : B.card ≠ 39 := Mixed.no39 reg no dark anc sx ne sb rb off bx p
  have spread (x) (h : x ∈ B) (out : x ∉ S) : (nbr G (roots G col i S) x).card ≤ 1 :=
    Mixed.separate reg no (Subset.refl X) (fun W xw wx _ _ => (Subset.antisymm xw wx) ▸ dark)
      (by decide) anc sx (bx h) out
  have loc : Interior19.Local G col i B S X := ⟨reg,no,anc,sx,sb,rb,
    fun j' q => by rw [show j'=j by omega];exact off,spread,dark,bx⟩
  by_contra! less
  exact loc.impossible Interior19.valid (by omega) (by omega) (by omega)
end Descent
end

noncomputable section
open Finset SimpleGraph Classical Grove Alpine
theorem OMA.solution : OMA.R_arxiv_2504_12095_R1_H2_R2_H2_R1_H3_R1_H3_R1.H2 := by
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
  intro R ring dark A S W i j anc sx ne sa ra off
  have anchor : Anchored G S 7 := ⟨anc.1,anc.2.1,anc.2.2.1,anc.2.2.2⟩
  have unlit {B} (h : dark B) : ¬ Mixed.Light G col B := by
    rintro ⟨T,t,sub,many⟩
    exact h ⟨T,⟨t.size,t.ring,t.out,t.indep⟩,sub,many⟩
  constructor
  · intro dr sub eq
    exact Descent.nineteen reg no (unlit dr) anchor sx ne sa ra off sub eq
  · intro spread dr sw cut
    have one : ExteriorFinal.SwellOne G col A W := fun x w z => unlit (sw x w z)
    have low := Mixed.wideThirtyEight reg no one anchor sx ne sa ra off spread cut
    have loc : Shore18.Local G col i A S W := ⟨reg,no,anchor,sx,sa,ra,
      fun j' q => by rw [show j'=j by omega];exact off,spread,unlit dr,one⟩
    by_contra! h
    exact loc.impossible Shore18.valid low (by omega) cut
end
