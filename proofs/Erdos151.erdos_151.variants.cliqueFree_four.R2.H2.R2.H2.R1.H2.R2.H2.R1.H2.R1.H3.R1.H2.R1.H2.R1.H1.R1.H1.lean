import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1

/-!
# An order bound for triangle-free graphs with small independence number

We prove the bound needed here directly by counting edges in the graph left
by deleting each closed neighborhood, using a table of degree-sum inequalities.
These are the usual Ramsey deficiency inequalities. All numbers below are
checked in the kernel. No Ramsey bound from outside Lean is assumed.
-/
namespace RamseyWeight151
open Finset SimpleGraph

/- Each 32-bit slot stores the degree-sum lower bound L in its high half,
and two 8-bit multipliers a,b in its low half. A zero a rules out the order. -/
def slot (t n : ℕ) := t >>> (32 * n)
def lb (t n : ℕ) := (slot t n / 65536) % 65536
def mulA (t n : ℕ) := (slot t n / 256) % 256
def mulB (t n : ℕ) := slot t n % 256

def verify (k r t s u : ℕ) : Bool :=
  decide (0 < s) && decide (lb u 0 = 0) &&
  (List.range (r + k + 1)).all fun n =>
    (decide (n < s) || decide (mulA u n = 0)) &&
    (List.range (k + 1)).all fun d =>
      decide (n ≤ d) || decide (r + d < n) ||
        decide (mulA u n * lb u n + mulB u n * (n*d) <
          mulA u n * (n*d+1) + mulB u n * (2*d*d + lb t (n-d-1)))

private lemma verify_spec {k r t s u n : ℕ} (h : verify k r t s u = true)
    (hn : n < r + k + 1) :
    (n < s ∨ mulA u n = 0) ∧
    ∀ d, d < k+1 → d < n → n ≤ r+d →
      mulA u n * lb u n + mulB u n * (n*d) <
        mulA u n * (n*d+1) + mulB u n * (2*d*d + lb t (n-d-1)) := by
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    List.all_eq_true, List.mem_range] at h
  obtain ⟨left, right⟩ := h.2 n hn
  refine ⟨left, fun d hd hd' hr => ?_⟩
  exact (right d hd).resolve_left (not_or.mpr ⟨not_le.mpr hd', not_lt.mpr hr⟩)

private lemma verified_bound {V : Type} (A : Finset V) (d : V → ℕ)
    (k r t s u n W : ℕ) (check : verify k r t s u = true)
    (hn : A.card = n) (hw : (∑ x ∈ A, d x) = W)
    (hd : ∀ x ∈ A, d x < k+1 ∧ d x < n ∧ n ≤ r + d x)
    (havg : (∑ x ∈ A, (2*d x*d x + lb t (n-d x-1))) ≤ n * W) :
    n < s ∧ lb u n ≤ W := by
  by_cases hp : n = 0
  · rw [hp]
    simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at check
    exact ⟨check.1.1, by rw [check.1.2]; exact Nat.zero_le _⟩
  have he : A.Nonempty := card_pos.mp (by omega)
  obtain ⟨x,hx⟩ := he
  have hi := hd x hx
  obtain ⟨left,right⟩ := verify_spec check (show n < r+k+1 by omega)
  have each (v : V) (hv : v ∈ A) :=
    right (d v) (hd v hv).1 (hd v hv).2.1 (hd v hv).2.2
  have hsum := Finset.sum_lt_sum_of_nonempty (show A.Nonempty from ⟨x,hx⟩) each
  rw [sum_add_distrib] at havg
  simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hw, hn, mul_one] at hsum
  have hstrict : mulA u n * lb u n < mulA u n * (W+1) := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le n)
    linarith only [hsum, Nat.mul_le_mul_left (mulB u n) havg]
  refine ⟨left.resolve_right ?_, Nat.lt_succ_iff.mp (lt_of_mul_lt_mul_left hstrict (Nat.zero_le _))⟩
  intro ha
  simp [ha] at hstrict


variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)

def Avoid (k : ℕ) : Prop :=
  ∀ I ⊆ S, G.IsIndepSet (I : Set V) → I.card < k

def deg (x : V) := (S.filter (G.Adj x)).card

def total := ∑ x ∈ S, deg G S x

def rest (x : V) := S.filter (fun y => y ≠ x ∧ ¬G.Adj x y)

omit [DecidableEq V] in
lemma deg_sum (x : V) :
    deg G S x = ∑ y ∈ S, if G.Adj x y then 1 else 0 := by
  simp only [deg, ← sum_filter, sum_const, smul_eq_mul, mul_one]

omit [DecidableEq V] in
private lemma degree_lt {k : ℕ} (tri : G.CliqueFree 3) (avo : Avoid G S k) (x : V) :
    deg G S x < k := by
  apply avo _ (filter_subset _ _)
  exact (G.isIndepSet_neighborSet_of_triangleFree tri x).mono
    (fun _ h => (mem_filter.mp h).2)

private lemma rest_size (x : V) (hx : x ∈ S) :
    (rest G S x).card + deg G S x + 1 = S.card := by
  have h : rest G S x = (S.filter (fun y => ¬G.Adj x y)).erase x := by
    ext y
    simp [rest, and_left_comm]
  have hmem : x ∈ S.filter (fun y => ¬G.Adj x y) := by simp [hx]
  have he := card_erase_add_one hmem
  have ht := card_filter_add_card_filter_not (s := S) (G.Adj x)
  rw [h, deg]
  omega

private lemma rest_avoid {k : ℕ} (avo : Avoid G S (k+1)) (x : V) (hx : x ∈ S) :
    Avoid G (rest G S x) k := by
  intro I hI hi
  have hmem (y : V) (hy : y ∈ I) : y ∈ S ∧ y ≠ x ∧ ¬ G.Adj x y :=
    mem_filter.mp (hI hy)
  have hxI : x ∉ I := fun h => (hmem x h).2.1 rfl
  have hind : G.IsIndepSet ((insert x I : Finset V) : Set V) := by
    intro y hy z hz hne
    rcases mem_insert.mp hy with hyx|hyi <;> rcases mem_insert.mp hz with hzx|hzi
    · exact (hne (hyx.trans hzx.symm)).elim
    · rw [hyx]
      exact (hmem _ hzi).2.2
    · rw [hzx]
      exact fun h => (hmem _ hyi).2.2 h.symm
    · exact hi hyi hzi hne
  have h := avo (insert x I) (insert_subset hx (fun _ hy => (hmem _ hy).1)) hind
  rw [card_insert_of_notMem hxI] at h
  omega

/-- In a triangle-free graph the edges removed with the closed neighborhood
of x are counted exactly once by summing degrees over its neighbors. -/
private lemma rest_total (tri : G.CliqueFree 3) (x : V) :
    total G (rest G S x) +
      2 * (∑ y ∈ S, if G.Adj x y then deg G S y else 0) = total G S := by
  let b := fun y z => if G.Adj y z then (1:ℕ) else 0
  let p := fun y => y ≠ x ∧ ¬G.Adj x y
  have bsym (z y : V) : b z y = b y z := by simp only [b, G.adj_comm z y]
  have point (y z : V) :
      (if p y then (if p z then b y z else 0) else 0) +
      (if G.Adj x y then b y z else 0) + (if G.Adj x z then b z y else 0) = b y z := by
    rw [bsym z y]
    by_cases h : G.Adj y z
    · have hind : ¬(G.Adj x y ∧ G.Adj x z) := fun h' =>
        (G.isIndepSet_neighborSet_of_triangleFree tri x) h'.1 h'.2 h.ne h
      by_cases hxy : G.Adj x y
      · have hxz : ¬G.Adj x z := fun hz => hind ⟨hxy,hz⟩
        simp [p, hxy, hxz]
      by_cases hxz : G.Adj x z
      · simp [p, hxy, hxz]
      have hx : y ≠ x := fun hy => hxz (hy ▸ h)
      have hx' : z ≠ x := fun hz => hxy (hz ▸ h.symm)
      simp [p, hx, hx', hxy, hxz]
    simp [b, h]
  have summed := sum_congr (s₁ := S) rfl (fun y _ =>
    sum_congr (s₁ := S) rfl (fun z _ => point y z))
  have swap : (∑ y ∈ S, ∑ z ∈ S, if G.Adj x z then b z y else 0) =
      (∑ y ∈ S, ∑ z ∈ S, if G.Adj x y then b y z else 0) := sum_comm
  simp only [sum_add_distrib, swap, sum_ite_irrel, sum_const_zero, add_assoc, ← two_mul] at summed
  simp only [total, rest, deg_sum, sum_filter]
  exact summed

private lemma sum_rest_total (tri : G.CliqueFree 3) :
    (∑ x ∈ S, (2*deg G S x*deg G S x + total G (rest G S x))) = S.card * total G S := by
  have hs := sum_congr (s₁ := S) rfl (fun x _ => rest_total G S tri x)
  have hz : (∑ x ∈ S, ∑ y ∈ S, if G.Adj x y then deg G S y else 0) =
      ∑ y ∈ S, deg G S y * deg G S y := by
    have hcond (x y : V) : (if G.Adj x y then deg G S y else 0) =
        (if G.Adj y x then 1 else 0) * deg G S y := by
      by_cases h : G.Adj x y <;> simp [G.adj_comm y x, h]
    rw [sum_comm]
    simp only [hcond, ← sum_mul, ← deg_sum]
  simp only [sum_add_distrib, ← mul_sum, hz, sum_const, smul_eq_mul] at hs
  rw [sum_add_distrib, add_comm]
  simp only [mul_assoc, ← mul_sum]
  exact hs


def Valid (k r t : ℕ) : Prop :=
  ∀ S : Finset V, Avoid G S k → S.card < r ∧ lb t S.card ≤ total G S

private lemma base_case : Valid G 1 1 256 := by
  intro S h
  have he : S = ∅ := by
    by_contra hc
    obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr hc
    have h0 := h {x} (singleton_subset_iff.mpr hx) (by
      intro y hy z hz ne
      simp only [SetLike.mem_coe, mem_singleton] at hy hz
      exact (ne (hy.trans hz.symm)).elim)
    simp at h0
  subst S
  exact ⟨by simp, by rw [card_empty]; exact Nat.zero_le _⟩

private lemma cert_next {k r t s u : ℕ} (tri : G.CliqueFree 3)
    (prev : Valid G k r t) (check : verify k r t s u = true) : Valid G (k+1) s u := by
  intro S avo
  have ih (x : V) (hx : x ∈ S) := prev _ (rest_avoid G S avo x hx)
  refine verified_bound S (deg G S) k r t s u S.card (total G S) check rfl rfl ?_ ?_
  · intro x hx
    have hs := rest_size G S x hx
    have hr := (ih x hx).1
    exact ⟨degree_lt G S tri avo x, by omega, by omega⟩
  · rw [← sum_rest_total G S tri]
    apply sum_le_sum
    intro x hx
    apply Nat.add_le_add_left
    rw [show S.card - deg G S x - 1 = (rest G S x).card by
      have hs := rest_size G S x hx
      omega]
    exact (ih x hx).2

private def tab1 : ℕ := 256
private def tab2 : ℕ := 0x201000000010000000100
private def tab3 : ℕ := 0xa01000004010000020101000001000000010000000100
private def tab4 : ℕ := 0x100140102000c010100060101000401010002010100000100000001000000010000000100
private def tab5 : ℕ := 0x34010000280102001e040500140101000e0101000801010006010100040101000201010000010000000100000001000000010000000100
private def tab6 : ℕ := 0x1005a0102004c0509003e030400320b0f00260101001d02030016010100100101000a010100080101000601010004010100020101000001000000010000000100000001000000010000000100
private def tab7 : ℕ := 0x100000001008402030072030500620203005303040046070800390304002f05060027090b001e01010018010100120101000c0101000a01010008010100060101000401010002010100000100000001000000010000000100000001000000010000000100
private def tab8 : ℕ := 0x10000000100c1090e00ac05080099030400870203007703040068040500590405004d0405004203040039040500300a0b0027040500200101001a010100140101000e0101000c0101000a0101000801010006010100040101000201010000010000000100000001000000010000000100000001000000010000000100
private def tab9 : ℕ := 0x1000000010116020300ff131d00e8030400d3050700bf020300ae1116009c0709008b0708007c0405006e03040062070800570405004c04050042040500390a0b003005060028010100220101001c01010016010100100101000e0101000c0101000a010100080101000601010004010100020101000001000000010000000100000001000000010000000100000001000000010000000100
private def tab10 : ℕ := 0x100000001018a0304016f050701550203013d192101260b100110030400fb040500e6030400d3060700c1040500b0070900a006070092090b0084040500770405006c11130060050600550405004b050600420a0b0039080900310506002a010100240101001e0101001801010012010100100101000e0101000c0101000a01010008010100060101000401010002010100000100000001000000010000000100000001000000010000000100000001000000010000000100
private def tab11 : ℕ := 0x100000001000000010204020301e8070a01cb050701b0030401960304017d080b01640405014d10150136030401210405010d040500f9030400e7050600d6040500c6040500b6040500a80607009a0405008d0506008005060074060700690607005e050600540506004b0a0b00420809003a070800320101002c01010026010100200101001a0101001401010012010100100101000e0101000c0101000a0101000801010006010100040101000201010000010000000100000001000000010000000100000001000000010000000100000001000000010000000100
private def tab12 : ℕ := 0x100000001000000010000000102840507026505070246030402280304020c0b0f01ef030401d5040501bb030401a20304018b040501740405015d0709014804050134040501210405010e040500fd060700ec040500dc040500cc040500be050600b0060700a205060094040500890809007d08090072070800670607005d060700540a0b004b080900430a0b003b060700340101002e01010028010100220101001c010100160101001401010012010100100101000e0101000c0101000a010100080101000601010004010100020101000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100
private def tab13 : ℕ := 0x100000001000000010348010203270b0f0304030402e1030402c3131902a4161d02850e1302670405024c2f3e023003040215040501fb090b01e1040501c8030401b2090b019c04050186040501700405015d090b014a0e110136040501240405011307080102050600f3131700e3050600d4090a00c5090a00b7050600aa0607009d050600920b0c0086090a007b08090070060700660607005d0a0b00550f10004c0a0b00440809003c01010036010100300101002a010100240101001e01010018010100160101001401010012010100100101000e0101000c0101000a01010008010100060101000401010002010100000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100
private def tab14 : ℕ := 0x10000000100000001000000010000000103f2030403ce3b4e03a91117038507090364030403441319032203040303070902e4070902c6111602a80e11028b0d10026f070902550405023c04050223090b020a090b01f0030401db040501c61f2601b0272f019904050185050601720506015f0506014c0405013b0506012a0708011906070108060700f8050600e9080900db080900cd080900bf050600b3070800a60708009a0708008f0b0c0084090a00790708006f06070067090a005e0f1000550a0b004d0d0e00450708003e01010038010100320101002c01010026010100200101001a01010018010100160101001401010012010100100101000e0101000c0101000a0101000801010006010100040101000201010000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100
private def tab15 : ℕ := 0x100000001000000010000000104ec010204c73445049f070904780e1304530709042f0709040b0d1103e7040503c51d2403a30f13038104050361090b0343171d032507090308070902eb040502cf0e1102b2050602960d11027d040502650405024d0e1102341519021a040502041c2101ee050601d9131701c3050601ae0506019b050601880506017505060162050601500708013f191c012e0708011e0607010e060700ff060700f0080900e30f1100d5080900c7070800ba060700af0a0b00a3090a00980c0d008d272b00820607007907080070090a00670f10005e0a0b00560d0e004e0a0b0046010100400101003a010100340101002e01010028010100220101001c0101001a01010018010100160101001401010012010100100101000e0101000c0101000a010100080101000601010004010100020101000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100
private def tab16 : ℕ := 0x1000000010000000100000001000000010000000105c90709059f07090576161d054d030405260b0e04ff0f1304d7040504b20405048f0709046c0709044904050428151a0406040503e60f1303c5040503a404050384050603671318034a0405032e04050313040502f7050602db0b0d02be040502a50405028d05060275090b025d050602440506022d0607021810130202050601ed050601d8050601c3060701b02b31019c0607018a0607017706070166090a01540708014407080134161901230506011506070107191b00f80b0c00e9080900dc060700d0080900c3070800b80d0e00ac0a0b00a10e0f00960809008c0809008207080079090a00700f1000682729005f0d0e00570f10004f090a0048010100420101003c01010036010100300101002a010100240101001e0101001c0101001a01010018010100160101001401010012010100100101000e0101000c0101000a01010008010100060101000401010002010100000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100
private def tab17 : ℕ := 0x10000000100000001000000010000000106ff020306d1040506a50709067a030406510709062807090600121705d7070905b00405058a191f05640709053f2a350518040504f3090b04ce090b04ab070904890405046804050448040504290405040a151a03e9040503ca050603ab4c59038c0d10036f04050354040503390506031e05060303060702e7050602ce060702b60506029e060702860506026f404d0257050602411619022b060702163f490200050601ec060701d8090a01c4060701b10708019e0607018c0607017b0708016a0b0c01590607014a0708013b1f23012a0708011b0d0e010d151700ff070800f2090a00e5303700d8070800cc090a00c1101100b50c0d00aa0a0b009f090a00950809008b08090082090a007a0e0f0071141500680d0e00600f1000580c0d00500101004a010100440101003e01010038010100320101002c01010026010100200101001e0101001c0101001a01010018010100160101001401010012010100100101000e0101000c0101000a0101000801010006010100040101000201010000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100
private def tab18 : ℕ := 0x100000001000000010000000100000001000000010000000108150b0e07e7070907ba0709078e171e0761040507371a21070b151a06de040506b4090b068a0d1006611b2206390b0e0611040505ec111505c7040505a31a21057f0b0e055b0405053605060513090b04ef050604cc050604aa0b0d048913170469090b044a0405042b0405040e1b2003ef050603d1060703b2050603960506037c0b0d03610b0d03460506032c05060312060702f8070802df060702c7060702af0607029823290280090a026a070802540708023e0708022806070213060701ff070801ec191c01d9070801c6070801b4070801a10607019107080181080901700b0c015f1113014f0f11013f070801310b0c01230a0b0115090a0107090a00fa090a00ed070800e1080900d50c0d00c90a0b00be0d0e00b30b0c00a80a0b009e090a00940708008c090a00830e0f007a141500710d0e00690f100061121300590a0b00520101004c01010046010100400101003a010100340101002e0101002801010022010100200101001e0101001c0101001a01010018010100160101001401010012010100100101000e0101000c0101000a010100080101000601010004010100020101000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100
private def tab19 : ℕ := 0x10000000100000001000000010000000100000001000000010961090b09300f1308ff040508cf0b0e08a0111508720405084404050816040507ec354207c1040507981318076e040507450f13071c323d06f2090b06c9040506a1090b0678050606510506062b181d0605090b05e0151a05bb0405059805060576181d05540d1005320506050f050604ee050604cc060704ab0506048c0506046f050604510b0d043306070416101303f9101303dc0b0d03bf060703a4131603891114036e060703540b0d033a06070320060703080d0f02f00d0f02d80d0f02bf060702a8090a02910809027b070802660d0f02510708023c07080228090a021407080200080901ee2f3601dc070801ca070801b8070801a608090195090a0184090a0174080901650809015608090147090a0138090a012a090a011d0c0d010f090a0102080900f60a0b00e9080900de0f1000d20b0c00c70f1000bc0c0d00b10b0c00a70809009e090a00950a0b008c0e0f00831415007a0d0e00720f10006a121300620d0e005a010100540101004e01010048010100420101003c01010036010100300101002a0101002401010022010100200101001e0101001c0101001a01010018010100160101001401010012010100100101000e0101000c0101000a01010008010100060101000401010002010100000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100
private theorem row2 : verify 1 1 tab1 3 tab2 = true := by decide +kernel
private theorem row3 : verify 2 3 tab2 6 tab3 = true := by decide +kernel
private theorem row4 : verify 3 6 tab3 9 tab4 = true := by decide +kernel
private theorem row5 : verify 4 9 tab4 14 tab5 = true := by decide +kernel
private theorem row6 : verify 5 14 tab5 19 tab6 = true := by decide +kernel
private theorem row7 : verify 6 19 tab6 24 tab7 = true := by decide +kernel
private theorem row8 : verify 7 24 tab7 30 tab8 = true := by decide +kernel
private theorem row9 : verify 8 30 tab8 37 tab9 = true := by decide +kernel
private theorem row10 : verify 9 37 tab9 45 tab10 = true := by decide +kernel
private theorem row11 : verify 10 45 tab10 53 tab11 = true := by decide +kernel
private theorem row12 : verify 11 53 tab11 61 tab12 = true := by decide +kernel
private theorem row13 : verify 12 61 tab12 71 tab13 = true := by decide +kernel
private theorem row14 : verify 13 71 tab13 80 tab14 = true := by decide +kernel
private theorem row15 : verify 14 80 tab14 91 tab15 = true := by decide +kernel
private theorem row16 : verify 15 91 tab15 101 tab16 = true := by decide +kernel
private theorem row17 : verify 16 101 tab16 113 tab17 = true := by decide +kernel
private theorem row18 : verify 17 113 tab17 124 tab18 = true := by decide +kernel
private theorem row19 : verify 18 124 tab18 136 tab19 = true := by decide +kernel

private theorem terminal (tri : G.CliqueFree 3) : Valid G 19 136 tab19 := by
  have h1 := base_case G
  have h2 := cert_next G tri h1 row2
  have h3 := cert_next G tri h2 row3
  have h4 := cert_next G tri h3 row4
  have h5 := cert_next G tri h4 row5
  have h6 := cert_next G tri h5 row6
  have h7 := cert_next G tri h6 row7
  have h8 := cert_next G tri h7 row8
  have h9 := cert_next G tri h8 row9
  have h10 := cert_next G tri h9 row10
  have h11 := cert_next G tri h10 row11
  have h12 := cert_next G tri h11 row12
  have h13 := cert_next G tri h12 row13
  have h14 := cert_next G tri h13 row14
  have h15 := cert_next G tri h14 row15
  have h16 := cert_next G tri h15 row16
  have h17 := cert_next G tri h16 row17
  have h18 := cert_next G tri h17 row18
  have h19 := cert_next G tri h18 row19
  exact h19

private theorem independent19 (G : SimpleGraph (Fin 137)) (tri : G.CliqueFree 3) :
    ∃ I, G.IsNIndepSet 19 I := by
  classical
  by_contra h
  have havo : Avoid G univ 19 := by
    intro I _ hi
    by_contra! hc
    obtain ⟨J,hj,hcard⟩ := exists_subset_card_eq hc
    exact h ⟨J, hi.mono (by simpa using hj), hcard⟩
  have hn := (terminal G tri univ havo).1
  simp at hn

theorem threshold : 19 ≤ Erdos151.H 137 := by
  apply le_csSup
  · refine ⟨137, ?_⟩
    intro k hk
    obtain ⟨I,hI⟩ := hk ⊥ (by simp)
    rw [← hI.card_eq]
    exact le_trans (card_le_univ I) (by simp)
  · exact independent19

end RamseyWeight151

theorem OMA.solution : OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro n h bn
  subst n
  have h19 := RamseyWeight151.threshold
  rw [h] at h19
  exact (Nat.not_succ_le_self 18 h19).elim
