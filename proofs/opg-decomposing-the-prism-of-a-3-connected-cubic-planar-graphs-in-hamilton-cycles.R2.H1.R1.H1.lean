-- Credit: @longvvy
import OMAReductions.R_opg_decomposing_the_prism_of_a_3_connected_cubic_planar_graphs_in_hamilton_cycles_R2_H1_R1

/-!
# Hamiltonicity of cubic polyhedral graphs with a quadrangle, orders 10 to 36

The proof works directly with the four edges leaving the given square.
It applies even when triangles occur elsewhere.

* `Plane.init` gives the cut in cyclic order, using a finite dual of the
  supplied plane drawing.  `Disk.either` splits the exterior along a
  diagonal if necessary.  The disk Euler count leaves at most fifteen
  interior dual vertices outside the square.
* `Disk.assemble` reduces a region by cutting chords and removing boundary
  triangles in the dual.  `Trace` records the selected ports and an upper
  bound on boundary patterns of unions of components.  `Has.fit` uses
  this second condition to prove that the resulting spanning 2-factor is connected.
* `Prism.Book` states the two finite gluing problems.  `Plane.win` deduces
  the graph theorem from them.  To discharge the two finite conditions,
  `scheme_ok` verifies an invariant of the reductions and `finish` uses
  the invariant to prove both gluing statements.

The executable definitions come first so that the finite checks and their
correctness proofs can be elaborated separately.  `eval%` supplies candidate
tables of natural numbers.  All use of these numbers in the proof goes
through proved implications from tests evaluated by the Lean kernel.
In particular, the soundness argument in `full_evidence` is uniform in
the choice of `Tables`.
-/

namespace Prism
def reflect (n : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun j f x => Nat.add (f (Nat.shiftRight x 1)) (Nat.shiftLeft (Nat.land x 1) j)) n

end Prism

namespace Prism.Bits
noncomputable section

def pow (n : ℕ) := Nat.shiftLeft 1 n
def mask (n : ℕ) := Nat.sub (pow n) 1
def low (n x : ℕ) := Nat.land x (mask n)
def many (d n x : ℕ) := Nat.mul (low d x)
  (Nat.div (mask (Nat.mul d n)) (mask d))
def spread (h : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ) (fun a _ x => low a x)
    (fun i f a b x =>
      let d := Nat.mul 2 b
      let y := f (Nat.mul 2 a) d x
      let m := many d (pow i) (mask a)
      Nat.lor (Nat.land y m)
        (Nat.land (Nat.shiftLeft y (Nat.sub b a)) (Nat.shiftLeft m b))) h
def blow (h b x : ℕ) := Nat.mul (spread h 1 b x) (mask b)
def grid (h n m x y : ℕ) :=
  Nat.land (blow h m x) (many m n y)
def entails (x y : ℕ) := Nat.beq (Nat.land x y) x
def singleton (j : ℕ) := Nat.lor 1 (pow j)
def use (p : ℕ) := low 11 p
def marks (p : ℕ) := Nat.shiftRight p 11
def tag (a b : ℕ) := Nat.lor a (Nat.shiftLeft b 11)
def atomic (p : ℕ) : Bool :=
  let u := use p
  ((Nat.beq u 3 || Nat.beq u 5 || Nat.beq u 6) && Nat.beq (marks p) (singleton u))
def finalOK (p q : ℕ) : Bool :=
  (Nat.beq (use p) (use q) &&
   entails (Nat.land (marks p) (marks q)) (singleton (use p)))
def duplex (m r s x : ℕ) : ℕ :=
  let z := spread m r (Nat.add r r) x
  Nat.lor z (Nat.shiftLeft z s)
def insertFlag (m r x : ℕ) := duplex m r r x
def both (m p q r : ℕ) : Bool :=
  let x := use p
  let y := use q
  let z := Nat.land (many 8 (pow m) (marks p))
    (blow (Nat.add m 2) 2 (marks q))
  (Nat.beq (Nat.shiftRight x 1) (low 2 y) &&
    Nat.beq (use r) (Nat.add (low 1 x) (Nat.shiftLeft (Nat.shiftRight y 2) 1)) &&
    entails z (insertFlag (Nat.succ m) 2 (insertFlag m 2 (marks r))) &&
    Nat.beq (Nat.land z 84) 0)
def stagger (m x y : ℕ) :=
  Nat.lor (spread m 1 2 x) (Nat.shiftLeft (spread m 1 2 y) 1)
def front (m p : ℕ) :=
  Nat.add (Nat.shiftRight p m) (Nat.shiftLeft (low m p) 1)
def turning (m p q : ℕ) :=
  Nat.ble (Nat.succ (use p)) (pow (Nat.succ m)) &&
    Nat.beq (use q) (front m (use p)) &&
    Nat.beq (marks q) (stagger m (marks p) (Nat.shiftRight (marks p) (pow m)))
def rot (n s y : ℕ) := y / 2^s + 2^(n-s) * (y % 2^s)
def get (b t i : ℕ) := low b (Nat.shiftRight t (Nat.mul b i))

/-! The catalogue uses ternary words for noncrossing partial matchings
of the ports.  A digit denotes an unused port or one end of a matched pair.
At width b the first cnt b entries are available.  The proof needs only
the checked transitions between entries.  In particular, it does not
require a classification of all possible matchings. -/
def cnt (b : ℕ) := get 13 0xb53223068614303f80cc02a0090020008002001 b
def tri (j : ℕ) := get 18 0xacfece6a91338c19a10222c02d9003cc00510006c00090000c0001 j
def weight (v : ℕ) := get 17 0x2d90445b9aa43342001b0000003cc99c6000900288000c00020000 (Nat.mod v 13)
def lhs (j : ℕ) := get 11 (Nat.add (Nat.add
    0x4bc25300a010028074cc0100300500a01d2b0070125a12300846e9100300500c02113a3500e8980280700c01c0495842c021038070125200480b0342200507926c020fb8080141a4938092307900300500c020eba1500e8180300838e0200505920e0247c1b500e7d8038091d0698041973c200c0100300a0100100400600c0280400a01ceb14400c4d401004006010031250060140200300a0100280738c4500310500a01cdb007012360c30082ee690030f500c020b399500e61871004006010030d50060140200400c314030082ae5d4039661660140200500e5585200612a00c0280400a01ca300400c0140280726c01c048c828c0209b92400c0140300824e4540390600a01c030070122e08b00820e01c048a801202c050480140e44b0081ee0200502910e0243c0e400c014030081ae3d4038e600c02063808014064338090b02d4038d600e024240a601025c61004006010030850060140200400c1d40300810e2d4038a60c60140200500e2582a00608a0100300500c0203b88500e1d8030080ce0200500906e0241405500e19803809030118040370a60140200500e1181a00604a0140383600e0240402601005c1200602a0180400702a01c0300 (Nat.shiftLeft
    0x0060140200200800c0200652a00c02804008019428060110de3a8078cc9cc0280400a01e2b26400c9540200600a0180442788a01e1b00601105c0400a272adc04aa880a01e13007012a61fb0087cf04c0280400a01e0324400c8d4028077ec01c04a887ac021e3be400c8940300876ef5403bc642200c0100300a0100100400600c0280400a01ddb20400c7d401004006010031e50060140200300a0100280774c750031c500a01dcb0070129e1d300872ee10031b500c021c3b7500ed98d1004006010031950060140200400c614030086eed5403b462e60140200500ecd8b20062aa008020030080180280300a0100200600a0180436764a01d8b00300a0100280760c0100300500801802806010d5d7a8075cc0180434701002894a670129619a8075ac01c04a4864c0218bac300a0100280756c0100300500a01d530070128e1830085eea500300500c02173a8500e9d80200600a018042d700a01c03006010b1c0400a23289c04a1856a01c030070128215300852e01804007010028849f70127a00400a1f20280600b0b202c250e70127600480b074360050c938a01c030070126e1430084ee01c049a801202c150b80142a4cb0084ce0200509930e02 3584)) (Nat.shiftLeft
    0x20020080200300200c0100200800c0200664a00c0280400200c0100300a01001004006008020030080198a80300a0100200660a0180444796a01e532f300a0100280792cb90032d500200c0100300a0100100400600c0280400a01e432c400cad401004006010032a5 7168)) j
def idx (z : ℕ) := Nat.add (low 7 (lhs (Nat.mod z 729))) (get 13 0x5a82ce9660b1a57a2b4758faa5547a9e54a6a30d0540013e29cecdaa63d30a962ca664a92218eac6a62bb11887642820b700f0003f71f2ef6478c000000000000000000000000000001da6ea072a00000000007040001baadc16be3541a16cd86463181828bcf5c52d5d616000000000157e00054629814289cf4c180012a090b46c223000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000878419a01cf8478f3a19c5cd966863209838b840000000000aec0002a1945c99648621d000080e3c21c78d0c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c5c59628611d000040e1c20c7850c000000000000000000000000000000fe06581fc00000000000cc000000 (Nat.div z 729))
def loKey (z : ℕ) := get 65 (Nat.add (Nat.add (Nat.add
    0x0b0030000000000404000000000000020120000000000000803000000000000020082102403000000b2c1081800c000005720900c003000002b3048060000000015602203000000000a9810818000000005480880a00000000294042050000000014902102400000000a301800900c000005060c0060030000027d060030000000013b030014000000009c018009000000004dc0c0030000000024c0600140000000125030006000000008f8180000000000046e0880600000000228042030000000011302101400000000880140060000000042c0a0028000000021405000c00000001040280000000000080410806000000003f809001800000001f604800000000000f7822000000000007a410800000000003ce04806000000000e40220300000000071011014000000003700c006000000001a406002800000000d003000c0000000062018000000000002f4088060000000017005001800000000b20280000000000055812000000000002940880000000000146024030000000004c01800c000000002300c000000000000fc0500000000000072024000000000003700c000000000000a8050000000000004c018000000000000e0000000000000000 (Nat.shiftLeft
    0x018a41400600000000c2e0a001800000012110500000000000905028000000000028101400000000000c0409000000000009f204800000000002f8022000000000017a80900c000000103ae04406000000081d502202800000040e781800c000000207140c0050000001038606001800000081b703000000000040d801100c000000206ac0a0030000001034a050000000000819e02400000000040cc01100000000020658048060000001027e0300180000008139018000000000409900a000000000204b00480000000010254018000000000810800a0000000004083003000000000203e800000000000101e604806000000004e50300180000000269818006000000043340c0000000000218c06000000000008c0030000000000025f014000000000022b80a0000000000095804800000000004a6012018000000204e80c0060000001025c0600000000008120028000000000408a01200000000020440060000000001019802800000000080c800c0000000004058000000000000202880c000000000021080600000000000880028000000000043a00c0000000001018005000000000080b80180000000004044000000000000201b00c00000000002 3584)) (Nat.shiftLeft
    0x80082960000000004004144018000000200049a80c000000100014cc0500000008000a5a018000000400212300a000000200109080300000010008454000000000800421c01800000040005090060000002000881800000000100043f000000000080011ec00000000040004f403000000004004648180000000200131c0c0000000080098205000000004004af018000000100044980c000000080012440500000004000916018000000200208100a000000100103f803000000080081cc00000000040040d8018000000200046700600000010008308000000000800416800000000040010a800000000020004520180000000200221806000000040010c401800000020020560000000001001024000000000080040f000000000040010700000000001001018000000000080040a000000000020020202403000000002abc1201800000000d5a0880c000000006a7044050000000034a830018000000029e41800c00000000cee0c00500000000671060018000000113383000a0000000899418003000000044b20c0000000000225206001800000003268300060000000491c18000000000024800c00000000000a3a060000000000031c022018000000 7168)) (Nat.shiftLeft (Nat.add
    0x00200094700000010010002a280c000080010014d80300004002000a4800c000200100111e000000100080088b800000080040024440000004002000a1e00000020008008ff000000100040027e800000080010013dc0c00000800800994030000100040049400c0000800800241003000040040041f000000020020020ea000000100100086f00000008008002368000000400200217400000020010008b60000001000400455000000040040041380000002002001094000000100080083e000000040040040d0480600000200358030018000010019e81800600002000cd00c00180001001262060000000080092d830000000040029541800000002000ca60c00000000800a430600000000400320830000000010018ec140000000100141a0a0000000080060b0500000000200302824000000010017cc0900c00008000bb006003000040005c603000c00020008e0018000000100046e40c0000000800136606000000040005b102800000020004d08140000001000167c0900000008000b32024030000400419001800c00020020c500c0000001001060c05000000080082fa024000000400417b00c00000020020ac8050000001001055c018000000 (Nat.shiftLeft
    0x10010010010012d6080080080080056904004004002002b1820020010010015441000800800800a360400400400400479060020020020032f818040010010016f40602002000800b0e018100100100057500608008008008b7800040040040045a000020020020012c4000100100100056000008008004004a8000040040020015380002002000800a90000100080080091a000080040040028c000040020010014480002000800800a000000800800800878000040040040023b000020020010011c000010008008008bc0000400400400428060000040040052f030000020020019701800001000800cac0c000004004006440500000200200307018000080020026f00c00004001000b7406000020004005b402800010002002d100c000080080026180600004004000b08028000200200057e00c00010010010ba005000080080085c801800040040042cc000000200200215f00c00010010002ad00300008008004550000000400400229a0000002 3584)) 10752)) z
def hiKey (z : ℕ) := get 92 (Nat.add (Nat.add
    0x0000000000900b066950a500000000040801748a90ba40000000000088128668d8a300000000000801a79888ca200010040100400782887850000000601004004c8a8334f00000040100400bd588074e000000c0040400bd8a7c24d00000000240300716678f4c00000000180400f0987434b00000020100401ad587174a0000000014040168986cb4900000000100401f98a68648000001800401003e8a64147000000000c0601f26660e460000000030010071985c24500000000300080bd985764100000000000600bd665433f00000020080401ad585173e000000000c040168984cb3d00000000080401f98a4863c00000000280081f99843a3b00000000000501f9664073900000000040400bd8a3c23800000000000480716638f3700000000000400f0983433600000020080201ad583171a000000000c020168982cb1900000000080201f98a2861800000000180081f99823a1700000000000301f9662071500000000040200bd8a1c21400000000000280716618f1300000000000200f0981431200000000040101818a0fe080000000000018135660cb0700000000000101b49807f060000000000008000980330200000000000000006600000 (Nat.shiftLeft
    0x000060200801ba8b2c5df000000402008002b59299de000001400408002b8b254dd00000000440501df67221dc000000002808005e991d5db000000202008011b591a9da00000000240800d69915dd900000000200801678b118d800180020080201d8590ecd70000006060020193990a0d600000300080200248b05bd5000000c0600080249900fd400000000180c002466fdcd200000300040200e88af97d100000000140c009c66f64d0000000006002011b98f18cf00000300040101ac8aed3c5000000000c0c016066ea0c400000000600101df98e54c3000000006000802b98e08bf00000000000c002b66dd5bd000100401008012f28dc1bc00000060100801038ad7cbb000000401008017458d50ba000000c0040801748ad0bb9000000004403012866cd8b800000000180801a798c8cb7000000201008006458c60b6000000001408001f98c14b500000000100800b08abcfb400000280040100f58ab8ab3000000000c0a00a966b57b2000000005001012898b0bb1000000005000817498abfad00000000000a017466a8cab000000200808006458a60aa000000000c08001f98a14a900000000080800b08a9cfa800000000480080b098983a70 3584)) (Nat.shiftLeft
    0x8020080200800640d6a0f2000300802008005059674f1000200802008009029660f0000600202008009059634ef000001201808004b995e8ee000000c0200800dc8b5a3ed00010080200801612958fec000000a0200801358b54aeb00000080200801a65951eea000c0020080801d2594f2e9000000603008018d994a6e8000001800808001e8b461e7000002403000801e99415e6000000004806001e673e2e400000180040800e28b39de300000000440600966736ae200000000300801159931ee100010040200801e62930ae000 7168)) z
def letters : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i x =>
    let y := hiKey i
    Nat.lor x (Nat.shiftLeft (many 7 (low 7 (Nat.shiftRight y 21)) i)
      (Nat.mul 7 (low 13 (Nat.shiftRight y 8))))) 96
def hi (w : ℕ) := hiKey (get 7 letters w)
def lo (w : ℕ) := loKey (low 9 (Nat.add w (Nat.shiftRight (hi w) 28)))
def code (w : ℕ) := Nat.add (low 10 (lo w)) (Nat.mul 729 (low 8 (hi w)))
def arcs (w : ℕ) := Nat.lor (Nat.shiftRight (lo w) 10) (Nat.shiftRight (hi w) 37)
def factor (x : ℕ) := Nat.lor 1 (pow x)
def poly (a b c d e : ℕ) :=
  tag (Nat.add a (Nat.add b (Nat.add c (Nat.add d e))))
    (Nat.mul (factor a) (Nat.mul (factor b) (Nat.mul (factor c) (Nat.mul (factor d) (factor e)))))
def wordSeed (w : ℕ) :=
  let v := arcs w
  poly (low 11 v) (low 11 (Nat.shiftRight v 11)) (low 11 (Nat.shiftRight v 22))
    (low 11 (Nat.shiftRight v 33)) (Nat.shiftRight v 44)
def choosePair (i p v : ℕ) := cond (Nat.beq (Nat.land i p) 0) v (Nat.sub p i)
def mate (i w : ℕ) :=
  let v := arcs w
  choosePair i (low 11 v)
    (choosePair i (get 11 v 1) (choosePair i (get 11 v 2)
    (choosePair i (get 11 v 3) (choosePair i (get 11 v 4) 0))))
def rightSeed (m w : ℕ) :=
  let d := tri m
  let u := code w
  let x := Nat.mul (Nat.mod u d) 3
  idx (cond (Nat.ble d u) (Nat.add (Nat.add x 1) (Nat.mul 3 (weight (mate (pow m) w)))) x)
def leftSeed (m w : ℕ) :=
  let u := code w
  let x := Nat.div u 3
  idx (cond (Nat.beq (Nat.mod u 3) 0) x
    (Nat.add (Nat.mul 2 (tri m)) (Nat.sub x (Nat.div (weight (mate 1 w)) 3))))
def lowerSeed (n w : ℕ) :=
  let d := tri n
  let z := code w
  let a := Nat.mod z d
  let b := Nat.div z d
  let t := Nat.add (Nat.shiftRight (lhs (Nat.mod a 729)) 7)
    (Nat.shiftRight (lhs (Nat.div a 729)) 7)
  cond (Nat.ble t 13)
    (let c := Nat.sub t 12
     let l := idx (Nat.add a (Nat.mul d (Nat.mul 2 c)))
     let r := idx (Nat.add c (Nat.mul 3 b))
     Nat.add l (Nat.shiftLeft r 13)) 0
def closeIdSeed (b w : ℕ) :=
  let d := tri b
  let z := code w
  let x := mate 1 w
  let y := mate (pow b) w
  cond (Nat.beq x 0)
    (cond (Nat.beq y 0) 0 (idx (Nat.add (Nat.add (Nat.mod z d) (weight y)) 1)))
    (cond (Nat.beq y 0) w
      (cond (Nat.beq y 1) 0
        (idx (Nat.sub (Nat.add (Nat.mod z d) (weight y)) (Nat.add 1 (weight x))))))

/-! Forcing the index before applying a function lets kernel reduction
share a table entry between calls with different expressions for its index.
The equation `ap` removes this implementation detail in proofs. -/
def app {α : Type} (f : ℕ → α) (x : ℕ) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun i _ => f i.succ) x
def every (n : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun i ih => cond (f i) ih false) n
def red (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i z => Nat.lor z (f i)) n
def logb (n : ℕ) := Nat.rec (motive := fun _ => ℕ) 0
  (fun i t => cond (Nat.ble n (pow i)) t i.succ) 24
def tile (d x : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ) (low d x)
    fun i y => Nat.lor y (Nat.shiftLeft y (Nat.shiftLeft d i))
def rail (n h : ℕ) :=
  tile (pow (Nat.succ h)) (mask (pow h)) (Nat.sub n (Nat.succ h))
def stripeAt (n h : ℕ) := app (fun k => app (rail k) h) n
def crossMask (n a b : ℕ) := Nat.land (stripeAt n b) (Nat.xor (stripeAt n a) (mask (pow n)))
def swapper (n a b x : ℕ) :=
  let gap := Nat.sub (pow b) (pow a)
  let d := Nat.land (crossMask n a b) (Nat.xor x (Nat.shiftRight x gap))
  Nat.xor x (Nat.lor d (Nat.shiftLeft d gap))
def reverser (n k h x : ℕ) := Nat.rec (motive := fun _ => ℕ) x
  (fun i y => swapper n (Nat.add k i) (Nat.add k (Nat.sub h (Nat.succ i))) y) (Nat.shiftRight h 1)
def trans (a b x : ℕ) :=
  let n := Nat.add a b
  reverser n 0 n (reverser n a b (reverser n 0 a x))
def mirrors (n p q : ℕ) :=
  Nat.beq (reflect n (use p)) (use q) &&
    Nat.beq (reverser n 0 n (marks p)) (marks q)

/-! A matrix has n rows of sets of states.  Column w is stored as one
natural number whose bit i is the membership of w in row i.
`rows` uses a bit matrix transpose and `val` takes a union of columns. -/
structure Vec where
  n : ℕ
  f : ℕ → ℕ
def box (f : ℕ → ℕ) (n m : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ)
    (fun j => cond (Nat.ble n j) 0 (low m (app f j)))
    (fun h g j => Nat.add (g j) (Nat.shiftLeft (g (Nat.add j (pow h))) (Nat.shiftLeft m h)))
def halve (h w x : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ)
    (fun _ => x)
    (fun j f i =>
      let k := Nat.shiftLeft w (Nat.sub h (Nat.succ j))
      let y := app f (Nat.shiftRight i 1)
      cond (Nat.beq (Nat.mod i 2) 0) (low k y) (Nat.shiftRight y k))
def rows (n : ℕ) (v : Vec) : ℕ → ℕ :=
  let a := logb v.n
  let b := logb n
  halve a (pow b) (trans a b (box v.f n (pow a) b 0)) a
def enough (n : ℕ) := Nat.ble n (pow (logb n))
def height (n : ℕ) := cond (enough n) (logb n) n
def empty : Vec := ⟨0,fun _ => 0⟩
def addVec (a b : Vec) : Vec :=
  cond (Nat.beq a.n 0) b (cond (Nat.beq b.n 0) a
    ⟨Nat.add a.n b.n,fun w =>
      Nat.lor (low a.n (a.f w)) (Nat.shiftLeft (b.f w) a.n)⟩)
def vsum (n : ℕ) (g : ℕ → Vec) := Nat.rec (motive := fun _ => Vec)
  empty (fun i z => addVec z (g i)) n
def dom (n : ℕ) (y x : Vec) (c : ℕ) :=
  let f := rows n x
  let g := rows n y
  let h := logb y.n
  enough n && enough x.n && enough y.n && every x.n fun j =>
    let v := get h c j
    Nat.ble (Nat.succ v) y.n && entails (app g v) (app f j)
def val (f : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ)
    (fun j p => cond (Nat.beq p 0) 0 (app f j))
    (fun h g j p =>
      let d := pow h
      cond (Nat.beq p 0) 0 (Nat.lor (app (g j) (low d p))
        (app (g (Nat.add j d)) (Nat.shiftRight p d))))
def compareCols (n : ℕ) (y x : Vec) :=
  let h := logb n
  let g := val y.f h 0
  let f := rows n x
  enough n && enough x.n &&
    every x.n (fun j => entails (mask y.n) (app g (low n (f j))))

def packNat (d n : Nat) (f : Nat → Nat) :=
  let h := logb n
  let g := Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun j _ => if j < n then f j else 0)
    (fun _ v j u =>
      let a := u/2
      Nat.lor (v j a) (Nat.shiftLeft (v (j+a) a) (d*a))) h
  g 0 (pow h)

def leftBits := eval% ((List.range 11).map fun j =>
  if j < 2 then 0 else packNat 13 (cnt (Nat.succ j)) (leftSeed j))
def left (j i : Nat) := get 13 (leftBits[j]?.getD 0) i

def rightBits := eval% ((List.range 11).map fun j =>
  if j < 2 then 0 else packNat 13 (cnt (Nat.succ j)) (rightSeed j))
def right (j i : Nat) := get 13 (rightBits[j]?.getD 0) i

def lowerBits := eval% ((List.range 10).map fun j =>
  if j < 2 then 0 else packNat 26 (cnt 11) (lowerSeed j))
def lower (j i : Nat) := get 26 (lowerBits[j]?.getD 0) i

def closeIdBits := eval% ((List.range 11).map fun j =>
  if j < 3 then 0 else packNat 13 (cnt (Nat.succ j)) (closeIdSeed j))
def closeId (j i : Nat) := get 13 (closeIdBits[j]?.getD 0) i

def sigSeed (w : ℕ) := Nat.mod (code w) 3

def sigBits := eval% packNat 2 (cnt 10) sigSeed

def wordsH := eval% packNat 2059 (cnt 11) wordSeed
def word (i : Nat) := halve 13 2059 wordsH 13 i
def sig (w : Nat) := get 2 sigBits w
def skip (n j : ℕ) := cond (Nat.beq (sig j) 0) 0 (cnt n)
def span (n j : ℕ) := cond (Nat.beq (sig j) 0) (cnt n) (Nat.sub (cnt (Nat.succ n)) (cnt n))
def placeSeed (n j : ℕ) := idx (Nat.add (sig j) (Nat.mul (tri n) (Nat.div (code j) 3)))
def placeBits := eval% ((List.range 10).map fun j =>
  if j < 2 then 0 else packNat 13 (cnt (Nat.sub 12 j)) (placeSeed j))
def place (j i : Nat) := get 13 (placeBits[j]?.getD 0) i
def ca (n m u p : ℕ) := many (pow n) (pow m)
  (Nat.shiftRight (marks (app word p)) (Nat.shiftLeft u n))
def cb (n m u q : ℕ) := blow m (pow n)
  (Nat.shiftRight (marks (app word (app (left m) q))) (Nat.shiftLeft u m))
def quick (n m p q r : ℕ) : Bool :=
  let x := use (app word p)
  let y := use (app word q)
  let z := Nat.land (app (cb n m 0) q) (app (ca n m 0) p)
  let w := Nat.land (app (cb n m 1) q) (app (ca n m 1) p)
  Nat.beq (Nat.shiftRight x n) (low 1 y) &&
    Nat.beq (use (app word r)) (Nat.add (low n x) (Nat.shiftLeft (Nat.shiftRight y 1) n)) &&
    entails (Nat.lor z w) (marks (app word r)) && Nat.beq (Nat.land w 1) 0

/-! When combining pieces the two free lengths sum to at most 10.
An inserted vertex can raise this to 11, in which case the shorter
piece is on the left.  See `Bounds.limit` and `via_pair`. -/
def extent (n : Nat) := cond (Nat.ble n 5) 11 10
def scan (n : ℕ) := every (cnt (Nat.sub (Nat.succ (extent n)) n)) fun j =>
  let m := Nat.sub (extent n) n
  turning m (app word (app (left m) j)) (app word j) &&
    every (span n j) fun i => quick n m (Nat.add (skip n j) i) j (Nat.add (place n j) i)
def testCuts (n m : ℕ) :=
  Nat.ble (cnt n) (cnt (Nat.succ n)) &&
  Nat.ble (cnt (Nat.succ m)) (cnt (Nat.sub (Nat.succ (extent n)) n)) &&
  (every (cnt (Nat.succ m)) fun j =>
    Nat.ble (Nat.add (place n j) (span n j)) (cnt (Nat.add n m))) &&
  (every (cnt (Nat.add n m)) fun w =>
    let p := lower n w
    let a := low 13 p
    let b := Nat.shiftRight p 13
    let t := skip n b
    Nat.beq a 0 || Nat.beq b 0 ||
      (Nat.ble (Nat.succ b) (cnt (Nat.succ m)) && Nat.ble t a &&
      Nat.ble (Nat.succ (Nat.sub a t)) (span n b) &&
      Nat.beq (Nat.add (place n b) (Nat.sub a t)) w))
def cuts (n : ℕ) := scan n && every (Nat.sub (Nat.sub (extent n) 1) n) (fun a => testCuts n (Nat.add a 2))
def allCuts := every 7 (fun a => cuts (Nat.add a 2))
def prodCol (a b : Vec) (p : Nat) :=
  let l := low 13 p
  let r := Nat.shiftRight p 13
  cond (Nat.beq l 0 || Nat.beq r 0) 0 (Nat.land (app (fun i => blow (height a.n) b.n (a.f i)) l) (app (fun i => many b.n a.n (b.f i)) r))
def crossVec (n : ℕ) (a b : Vec) : Vec :=
  cond (Nat.beq a.n 0 || Nat.beq b.n 0) empty
    ⟨Nat.mul a.n b.n,fun w => prodCol a b (lower n w)⟩
def shift (m : ℕ) : ℕ → ℕ → ℕ := Nat.rec (motive := fun _ => ℕ → ℕ)
  (fun w => w) (fun _ f w => app (left m) (f w))
def revCode (b : ℕ) : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ → ℕ)
  (fun _ => 0) (fun i f p =>
    Nat.add (Nat.mul (tri i) (Nat.mod (Nat.mul 2 p) 3)) (f (Nat.div p 3))) b
def oppositeSeed (b w : ℕ) := idx (revCode b (code w))
def oppositeBits := eval% ((List.range 11).map fun j =>
  if j < 3 then 0 else packNat 13 (cnt j) (oppositeSeed j))
def opposite (j i : Nat) := get 13 (oppositeBits[j]?.getD 0) i
def aimed (b j : ℕ) (o : Bool) (w : ℕ) :=
  let v := shift (Nat.sub b 1) j w
  cond o (app (opposite b) v) v
def tryTurn (m w : ℕ) :=
  let v := app (right m) w
  Nat.ble (Nat.succ v) (cnt (Nat.succ m)) && Nat.beq (left m v) w &&
    turning m (app word w) (app word v)
def tryLeft (m w : ℕ) :=
  let v := app (left m) w
  Nat.ble (Nat.succ v) (cnt (Nat.succ m)) && Nat.beq (right m v) w
def tryFlip (b w : ℕ) :=
  let v := app (opposite b) w
  Nat.ble (Nat.succ v) (cnt b) && mirrors b (app word w) (app word v)
def testTurns := every 9 (fun a =>
  let m := Nat.add a 2
  every (cnt (Nat.succ m)) fun w => tryTurn m w && tryLeft m w)
def testFlips := every 8 (fun a =>
  let b := Nat.add a 3
  every (cnt b) fun w => tryFlip b w)
def point (a : ℕ) := tag a (singleton a)
def pin (m w : ℕ) :=
  let e := low 2 (use (word (right (Nat.succ m) w)))
  point (Nat.add (cond (Nat.beq e 3) 0 1) (Nat.mul 2 e))
def testCap (m w : ℕ) :=
  let j := closeId (Nat.succ m) w
  let y := app word (right (Nat.succ m) w)
  let p := app (pin m) w
  Nat.beq j 0 || (Nat.ble (Nat.succ j) (cnt (Nat.succ m)) &&
    atomic p && both m p y (app word j))
def caps := every 8 (fun i =>
  let m := Nat.add i 2
  every (cnt (Nat.add m 2)) (testCap m))
def unpackPair (b w p : ℕ) :=
  cond (Nat.beq p 0) 0 (
    let y := Nat.land p (Nat.sub p 1)
    let z := Nat.add (code w) (Nat.add 1 (Nat.mul 2 (tri b)))
    let a := idx (Nat.sub (Nat.add z (weight (Nat.sub p y))) (weight y))
    cond (Nat.beq (closeId b a) w) a 0)
def choicesSeed (b w : ℕ) :=
  cond (Nat.beq (Nat.mod (code w) 3) 0)
   (let p := arcs w
    let f := unpackPair b w
    Nat.lor (f (low 11 p)) (Nat.shiftLeft (Nat.lor (f (get 11 p 1))
      (Nat.shiftLeft (Nat.lor (f (get 11 p 2)) (Nat.shiftLeft
       (Nat.lor (f (get 11 p 3)) (Nat.shiftLeft (f (get 11 p 4)) 13)) 13)) 13)) 13))
   (Nat.lor w (Nat.shiftLeft (idx (Nat.sub (Nat.add (code w) (Nat.mul 2 (tri b)))
      (Nat.add 1 (weight (mate 1 w))))) 13))
def choicesBits := eval% ((List.range 11).map fun j =>
  if j < 3 then 0 else packNat 65 (cnt j) (choicesSeed j))
def choices (j i : Nat) := get 65 (choicesBits[j]?.getD 0) i
def pick (f : ℕ → ℕ) (i : ℕ) := cond (Nat.beq i 0) 0 (app f i)
def capCols (g : ℕ → ℕ) (x : ℕ) :=
  let f := pick g
  Nat.lor (f (low 13 x)) (Nat.lor (f (get 13 x 1)) (Nat.lor (f (get 13 x 2))
    (Nat.lor (f (get 13 x 3)) (f (get 13 x 4)))))
def top (b : ℕ) (v : Vec) : Vec := ⟨v.n,fun w => capCols v.f (choices b w)⟩
def inverseCheck (b : ℕ) := every (cnt b) fun w => every 5 fun i =>
  let j := get 13 (choices b w) i
  (Nat.beq j 0 || (Nat.ble (Nat.succ j) (cnt (Nat.succ b)) && Nat.beq (closeId b j) w &&
    Nat.ble 1 w))
def inverses := every 8 (fun i => inverseCheck (Nat.add i 3))
def cyc (m : ℕ) (g : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ)
    (fun _ _ => 0)
    (fun _ f b w => Nat.lor (app g w) (Nat.shiftLeft (app (f b) (left m w)) b))
def offset (m : ℕ) (x : Vec) := Nat.div x.n (Nat.succ m)
def wrap (n d x : ℕ) := Nat.lor (Nat.shiftLeft x d) (Nat.shiftRight (low n x) (Nat.sub n d))
def cycleTest (m : ℕ) (x : Vec) :=
  let d := offset m x
  Nat.beq x.n 0 || every (cnt (Nat.succ m)) fun w =>
    entails (low x.n (wrap x.n d (app x.f w))) (app x.f (right m w))
def wheels (m l : ℕ) (y : Vec) : Vec :=
  ⟨Nat.mul l y.n,cyc m (fun w => low y.n (y.f w)) l y.n⟩
abbrev Library := ℕ → ℕ → Vec
def cum (s : Library) (k i : ℕ) := vsum (Nat.succ i) (s k)
def growY (m s : ℕ) (y : Vec) : Vec :=
  ⟨y.n,fun w =>
    let j := app (closeId (Nat.succ m)) w
    cond (Nat.beq j 0) 0 (app y.f (shift m s j))⟩
def retreat (m : ℕ) : ℕ → ℕ → ℕ := Nat.rec (motive := fun _ => ℕ → ℕ)
  (fun w => w) (fun _ f w => f (app (right m) w))
def undo (m j : ℕ) (o : Bool) (w : ℕ) :=
  retreat m j (cond o (app (opposite (Nat.succ m)) w) w)
def flipsTwice := every 8 (fun a =>
  let b := Nat.add a 3
  every (cnt b) fun w => Nat.beq (opposite b (opposite b w)) w)
def withDir (m j : ℕ) (o : Bool) (y : Vec) : Vec :=
  ⟨y.n,fun w => app y.f (undo m j o w)⟩
def dihedral (m : ℕ) (y : Vec) := vsum (Nat.succ m)
  (fun j => addVec (withDir m j false y) (withDir m j true y))
def tipRow (x : Vec) := Nat.ble 1 x.n && every (cnt 3) fun w =>
  Nat.beq (Nat.land (x.f w) 1) 0 || atomic (word w)
def lined (n : ℕ) (u v : Vec) :=
  Nat.ble v.n u.n && every n fun w => entails (low v.n (app u.f w)) (app v.f w)
def fieldVec (n b z : ℕ) : Vec :=
  let h := height n
  ⟨b,cond (Nat.ble (Nat.mul (pow h) b) 600000) (get b z) (halve h b z h)⟩

/-! Write b = k + 2 for the boundary length and i for the number of
interior dual vertices.  The region has k + 2*i primal vertices.
The small tables sx and fx describe available choices on solids and
strips.  The large tables sy, fq (decoded from qdata), and nd impose
sets of choices that must be met.  trk stores rotated queries after
removing a boundary triangle.  The remaining fields specify positions
for the pigeonhole argument in `Disk.chooseTwo`. -/
class Tables where
  sx : Library
  fx : Library
  sy : Library
  qdata : ℕ → ℕ → ℕ × ℕ
  nd : Library
  trk : Library
  xmask : ℕ → ℕ → ℕ
  ypack : ℕ → ℕ → ℕ
export Tables (sx fx sy qdata nd trk xmask ypack)

section
variable [Tables]

def prepQ (k i : ℕ) := app (fun a => app (qdata a) i) k
def payload (k i : ℕ) := (prepQ k i).2
def fq (k i : ℕ) := app (fun a => app (fun b =>
   let p := prepQ a b
   fieldVec (cnt (Nat.add a 2)) p.1 p.2) i) k
def reps (m : ℕ) (v : Vec) : Vec :=
  ⟨cond (Nat.ble v.n 1) v.n (Nat.div v.n (Nat.succ m)),v.f⟩
def roots (s : Library) (k i : ℕ) :=
  vsum (Nat.succ i) fun j => reps (Nat.succ k) (s k j)
def wheelCover (m : ℕ) (x y : Vec) :=
  let n := cnt (Nat.succ m)
  let v := wheels m (Nat.succ m) y
  let u := mask v.n
  let bad := fun i => Nat.xor u (v.f i)
  let r := rows n x
  let z := red x.n fun j => Nat.xor u (app (val bad (height n) 0) (low n (r j)))
  enough n && enough x.n && entails (mask y.n) (red (Nat.succ m) (get y.n z))
def Small (k i : ℕ) := k+i ≤ 10 ∨ k+i ≤ 11 ∧ 6 ≤ k ∧ k ≤ 7
def half (k : Nat) := Nat.div k 2
def sec (k i p : Nat) := get 10 (Nat.shiftRight (ypack k i) 6) p
def links (k i : Nat) := low 6 (ypack k i)
def selected (k i j : Nat) := get 4 (Nat.shiftRight (ypack k i) 56) j
def steps (k i p : Nat) := low 4 (sec k i p)
def beginAt (k i p : Nat) := Nat.shiftRight (sec k i p) 4

/-! A strip is a chain of solids.  `catCore` constructs the rows for
one solid followed by a possibly empty chain.  `twig` inserts one vertex
between the two strips in a fork.  `raw` puts the removed vertex back. -/
def plusTip (_s : Library) (v : Vec) : Vec :=
  ⟨v.n,fun w =>
    let u := app (lower 2) w
    cond (Nat.beq (low 13 u) 0) 0 (pick v.f (Nat.shiftRight u 13))⟩
def catCore (s : Library) (k i : Nat) :=
  addVec (s k i) (vsum (Nat.sub k 1) (fun j =>
    let l := Nat.succ j
    vsum (Nat.succ i) fun c =>
      crossVec (Nat.succ l) (s l c) (fx (Nat.sub k l) (Nat.sub i c))))
def fullF (k i : Nat) :=
  cond (Nat.ble (Nat.add k i) 10) (fx k i) (catCore sx k i)
def okF (k i : Nat) := lined (cnt (Nat.add k 2)) (fx k i) (catCore sx k i)
def tailZ (_s : Library) (k i : Nat) := vsum (Nat.succ i) (fullF k)
def tailVec (_s : Library) (k i : Nat) := vsum (Nat.succ i) (fx k)
def twig (s : Library) (k i p : Nat) :=
  cond (Nat.beq p 0) (plusTip s (tailZ s k (Nat.sub i 1)))
    (vsum i fun j => crossVec (Nat.succ p) (fullF p j)
      (plusTip s (tailZ s (Nat.sub k p) (Nat.sub i (Nat.succ j)))))
def family (s : Library) (k i : Nat) :=
  let b := Nat.add k 2
  cond (Nat.ble b i)
    (cond (Nat.beq b i) (tailZ s (Nat.succ k) (Nat.sub i 1))
      (fullF (Nat.succ k) (Nat.sub i 1)))
    (vsum (Nat.succ (half k)) fun p =>
      cond (Nat.beq (get 1 (xmask k i) p) 0) empty (twig s k i p))
def raw (s : Library) (k i : Nat) := top (Nat.add k 2) (family s k i)
def ChooseY (k I t p : ℕ) :=
  p ≤ half k ∧ sec k I p ≠ 0 ∧ (k+I ≤ 12 → p=0 → Small k (I-1)) ∧
    ∃ j < steps k I p, beginAt k I p + j < links k I ∧ selected k I (beginAt k I p + j) = t
structure Sparse where
  n : ℕ
  start : ℕ
  bits : ℕ
def off (c : Sparse) := get 14 c.start
def len (c : Sparse) (i : ℕ) := Nat.sub (off c (Nat.succ i)) (off c i)
def elt (n : ℕ) (c : Sparse) (i j : ℕ) := get (logb n) c.bits (Nat.add (off c i) j)
def listing (n : ℕ) (c : Sparse) (i : ℕ) := red (len c i) fun j => pow (elt n c i j)
def sparse (n : ℕ) (c : Sparse) : Vec := ⟨c.n,rows c.n ⟨n,listing n c⟩⟩
def revCyc (m : ℕ) (g : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ)
    (fun _ _ => 0)
    (fun _ f b w => Nat.lor (app g w) (Nat.shiftLeft (app (f b) (right m w)) b))
def rollBack (m l : ℕ) (v : Vec) :=
  revCyc m (fun w => low v.n (v.f w)) l v.n
def guarded (n : ℕ) (c : Sparse) :=
  enough c.n && enough n &&
  every c.n fun i => every (len c i) fun j => Nat.ble (Nat.succ (elt n c i j)) n
def look (m : ℕ) (c : Sparse) (v : Vec) :=
  let b := Nat.succ m
  let u := mask (Nat.mul b v.n)
  let f := rollBack m b v
  Nat.beq v.n 0 || every c.n fun i =>
    entails u (red (len c i) (fun j => app f (elt (cnt b) c i j)))
def sparseLib (f : ℕ → ℕ → Sparse) : Library :=
  fun k I => sparse (cnt (Nat.add k 2)) (f k I)
def gateAt (s : Library) (k i : Nat) (c : Sparse) (p : Nat) :=
  let m := Nat.succ k
  let b := Nat.succ m
  Nat.beq (sec k i p) 0 || look m c (top b (twig s k i p))
def gateCheck (s : Library) (k i : Nat) (c : Sparse) :=
  guarded (cnt (Nat.add k 2)) c && every (Nat.succ (half k)) (gateAt s k i c)
def infs (m n : ℕ) (f : ℕ → ℕ) :=
  Nat.rec (motive := fun _ => ℕ) m (fun i t => Nat.land (f i) t) n
def flipV (m : ℕ) (o : Bool) (v : Vec) : Vec :=
  ⟨v.n,fun w => app v.f (cond o (app (opposite (Nat.succ m)) w) w)⟩
def faces (m : ℕ) (c : Sparse) (v : Vec) (o : Bool) :=
  let b := Nat.succ m
  let d := wheels m b (flipV m o v)
  red c.n fun i => infs (mask d.n) (len c i) (fun j => app d.f (elt (cnt b) c i j))
def showAll (m : ℕ) (c : Sparse) (v : Vec) :=
  let y := Nat.lor (faces m c v true) (faces m c v false)
  enough (cnt (Nat.succ m)) && enough c.n &&
    entails (mask v.n) (red (Nat.succ m) (get v.n y))
def matchesOf (n : ℕ) (x v : Vec) :=
  let u := mask v.n
  let bad := fun i => Nat.xor u (v.f i)
  let r := rows n x
  red x.n fun j => Nat.xor u (app (val bad (height n) 0) (low n (r j)))
def larger (y : Library) (k i : ℕ) :=
  vsum (Nat.sub 18 (Nat.add k i)) fun j => y k (Nat.add i j)
def dirTest (m : ℕ) (x v : Vec) :=
  let r := fun o => matchesOf (cnt (Nat.succ m)) x
    (wheels m (Nat.succ m) (flipV m o v))
  let z := Nat.lor (r true) (r false)
  enough (cnt (Nat.succ m)) && enough x.n &&
    entails (mask v.n) (red (Nat.succ m) (get v.n z))
def rear (m : ℕ) (x : Vec) : Vec :=
  ⟨Nat.mul (Nat.succ m) x.n, rollBack m (Nat.succ m) x⟩
def directions (m : ℕ) (x : Vec) : Vec :=
  let z := rear m x
  addVec z (flipV m true z)
def pinTest := every (cnt 9) fun j =>
  let e := Nat.beq (sig j) 0
  !(Nat.beq (sig (place 2 j + cond e 1 0)) 0) &&
    (e || Nat.beq (sig (place 2 j + 1)) 0)
def anchor (n j : Nat) := place n (Nat.add (place 2 j) (cond (Nat.beq (sig j) 0) 1 0))
def anchorB (n j : Nat) := place n (Nat.succ (place 2 j))
def four (y : Vec) : Vec :=
  ⟨y.n,fun w =>
    let p := app (place 2) w
    Nat.lor (app y.f (Nat.succ p)) (cond (Nat.beq (sig w) 0) 0 (app y.f p))⟩
def scaleA (d n : Nat) := Nat.div (mask (Nat.mul d n)) (mask d)
def scatter (n m x : Nat) :=
  Nat.land (scaleA m n) (Nat.mul (low n x) (scaleA (Nat.sub m 1) n))
def disperse (n m x : Nat) :=
  cond (Nat.ble (Nat.succ n) m) (scatter n m x) (spread (height n) 1 m x)
def merge (n m x y : Nat) := Nat.mul (disperse n m x) (low m y)
def pmLeft (n : ℕ) (x y : ℕ → ℕ) (j : ℕ) :=
  let a := skip n j
  let b := place n j
  red (span n j) fun i => Nat.mul (app x (Nat.add a i)) (app y (Nat.add b i))

/-! Project a requirement on a union to one of its pieces, once a
row of feasible traces on the other piece is known.  `poolT` includes the
intervening trivalent vertex.  `terminal` handles two small pieces by
checking that every projected requirement meets every feasible row. -/
def pool (n : ℕ) (y x : Vec) : Vec :=
  cond (Nat.beq x.n 0 || Nat.beq y.n 0) empty
  (let a := fun i => disperse x.n y.n (x.f i)
   let b := fun i => low y.n (y.f i)
   let f := pmLeft n a b
   ⟨Nat.mul x.n y.n,f⟩)
def pmT (n : Nat) (x y : Nat → Nat) (j : Nat) :=
  let u := cnt n
  let v := Nat.sub (cnt (Nat.succ n)) u
  let a := app (anchor n) j
  let b := app (anchorB n) j
  Nat.lor (red v (fun i => Nat.mul (app x (Nat.add u i)) (app y (Nat.add a i))))
    (cond (Nat.beq (sig j) 0) 0 (red u fun i => Nat.mul (app x i) (app y (Nat.add b i))))
def pmU (n m : Nat) (x y : Nat → Nat) (i : Nat) :=
  let u := cnt n
  let h := Nat.ble u i
  let r := cond h (Nat.sub i u) i
  let g := cond h (anchor n) (anchorB n)
  red (cnt (Nat.succ m)) fun j =>
    cond (h || !(Nat.beq (sig j) 0))
      (Nat.mul (app x j) (app y (Nat.add (app g j) r))) 0
def poolT (n m : ℕ) (L : Bool) (y x : Vec) : Vec :=
  cond (Nat.beq x.n 0 || Nat.beq y.n 0) empty
  (let a := fun i => disperse x.n y.n (x.f i)
   let b := fun i => low y.n (y.f i)
   let f := cond L (pmT n a b) (pmU n m a b)
   ⟨Nat.mul x.n y.n,f⟩)
def quickC (n : Nat) (x y : Vec) :=
  let u := mask (Nat.mul x.n y.n)
  entails u (red n fun j => merge x.n y.n (x.f j) (y.f j))
def cmp (n : Nat) (y x : Vec) :=
  let u := Nat.mul n (Nat.mul x.n y.n)
  cond (Nat.ble y.n 4400 && Nat.ble 12 x.n && Nat.ble u 160000000)
    (cond (Nat.ble x.n y.n) (quickC n x y) (quickC n y x))
    (compareCols n y x)
abbrev Project := ℕ → ℕ → Bool → Vec → Vec → Vec
def terminal (f : Project) (n m : Nat) (y x z : Vec) :=
  Nat.beq y.n 0 || Nat.beq x.n 0 || Nat.beq z.n 0 ||
    cond (Nat.ble (Nat.mul x.n (cnt (Nat.succ m))) (Nat.mul 2 (Nat.mul z.n (cnt (Nat.succ n)))))
      (cmp (cnt (Nat.succ m)) (f n m true y x) z)
      (cmp (cnt (Nat.succ n)) (f n m false y z) x)
def band (n m x : ℕ) := Nat.land (disperse n m x) (scaleA m n)
def joinBlock (n m h x y : ℕ) :=
  Nat.mul (band n m x) (spread h m (Nat.mul n m) y)
def chunksY (n m : Nat) (x y : Vec) (w : Nat) (t : Bool) :=
  let a := cnt n
  let d := cond t (Nat.sub (cnt (Nat.succ n)) a) a
  let h := height d
  red (cnt (Nat.succ m)) fun i =>
    cond (t == Nat.beq (sig i) 0) 0 (
      let c := app (fun v => place v i) n
      let u := Nat.shiftRight w (Nat.mul y.n c)
      joinBlock x.n y.n h (x.f i) u)
def preR (n m : Nat) (x y : Vec) (w j : Nat) :=
  let a := cnt n
  let t := Nat.ble a j
  let d := cond t (Nat.sub j a) j
  let u := chunksY n m x y w
  let v := cond t (u true) (u false)
  get (Nat.mul x.n y.n) v d
def qpool (w n m : ℕ) (L : Bool) (y x : Vec) : Vec :=
  cond L (pool n y x)
    (cond (Nat.beq x.n 0 || Nat.beq y.n 0) empty ⟨Nat.mul x.n y.n,preR n m x y w⟩)
def unSpokes (_s : Library) (k i p : Nat) :=
  let v := trk k i
  let n := (sy k i).n
  let f := fun w => Nat.shiftRight (app v.f w) (Nat.mul n (beginAt k i p))
  (⟨Nat.mul n (steps k i p), f⟩ : Vec)
def spokes (s : Library) (k i p : Nat) := app (fun a => app (fun b => app (unSpokes s a b) p) i) k
def arm (_s y : Library) (k i a j : Nat) :=
  let b := Nat.add a k
  let d := Nat.succ (Nat.add i j)
  cond (Nat.ble (Nat.add b 2) d) empty (
    let x := fx a j
    let l := cond (Nat.ble a k) (
      let v := spokes y b d a
      cond (Nat.beq a 0) (cond (Nat.beq j 0) (four v) empty)
       (poolT (Nat.succ a) (Nat.succ k) true v x)) empty
    let r := cond (Nat.ble k a)
      (poolT (Nat.succ k) (Nat.succ a) false (spokes y b d k) x) empty
    addVec l r)
def seedF (s y : Library) (k i : Nat) :=
  addVec (cond (Nat.ble k i && Nat.ble 2 k)
    (growY k 0 (y (Nat.sub k 1) (Nat.succ i))) empty)
    (vsum (Nat.sub 9 k) fun a =>
      vsum (Nat.sub 17 (Nat.add (Nat.add k i) a)) (arm s y k i a))
def forwardLeft (s : Library) (f : Library) (k i : Nat) :=
  vsum (Nat.sub 8 k) fun l =>
    let a := Nat.succ l
    vsum (Nat.sub 18 (Nat.add (Nat.add k i) a)) fun j =>
      let x := s a j
      cond (Nat.beq x.n 0) empty (
        pool (Nat.succ a)
          (app (fun p => app (f p) (Nat.add i j)) (Nat.add k a)) x)
def forwardRight (_s : Library) (f : Library) (k i : Nat) :=
  vsum (Nat.sub 8 k) fun l =>
    let a := Nat.succ l
    vsum (Nat.sub 18 (Nat.add (Nat.add k i) a)) fun j =>
      qpool (payload (Nat.add k a) (Nat.add i j)) (Nat.succ k) (Nat.succ a) false
        (f (Nat.add k a) (Nat.add i j)) (fx a j)
def need (s _y : Library) (k i : Nat) :=
  addVec (fq k i) (forwardRight s (fq) k i)
def pairAt (s _y : Library) (k i l h : Nat) :=
  let a := Nat.sub k l
  let b := Nat.sub i h
  terminal (qpool (payload k i)) (Nat.succ l) (Nat.succ a) (fq k i) (s l h)
    (tailVec s a b)
def endings (s y : Library) (k i : Nat) :=
  Nat.beq (fq k i).n 0 ||
    every (Nat.sub k 1) (fun j =>
      let l := Nat.succ j
      every (Nat.succ i) fun h =>
        cond (Nat.ble (Nat.add (Nat.sub k l) (Nat.sub i h)) 9 && Nat.ble (Nat.add l h) 9)
          (pairAt s y k i l h) true)
def closeArm (s y : Library) (k i p : Nat) :=
  let v := spokes y k i p
  let q := Nat.sub k p
  Nat.beq v.n 0 || every i fun h =>
    let j := Nat.sub i (Nat.succ h)
    cond (Nat.ble (Nat.add q j) 9 && Nat.ble (Nat.add p h) 9)
      (terminal poolT (Nat.succ p) (Nat.succ q) v (fx p h) (tailVec s q j)) true
def allArms (s y : Library) (k i : Nat) :=
  Nat.ble (Nat.add k 2) i || every (half k) fun j => closeArm s y k i (Nat.succ j)
def checkQ (k i : Nat) :=
  let v := addVec (seedF sx sy k i) (forwardLeft sx fq k i)
  lined (cnt (Nat.add k 2)) (fq k i) v
def checkN (k i : Nat) :=
  lined (cnt (Nat.add k 2)) (nd k i) (need sx sy k i)
def role (k i s : Nat) :=
  let b := Nat.add k 2
  let n := (sy k i).n
  red (links k i) fun j =>
    cond (Nat.beq (Nat.mod (Nat.sub b (selected k i j)) b) s)
      (Nat.shiftLeft (mask n) (Nat.mul n j)) 0
def liveKey (k i : Nat) :=
  let b := Nat.add k 2
  let v := sy k i
  let n := v.n
  let d := links k i
  let u := wheels (Nat.succ k) b v
  let g := fun c => red b fun s =>
    Nat.land (role k i s) (many n d (get n (app u.f c) s))
  (⟨Nat.mul n d, fun w => pick g (closeId b w)⟩ : Vec)
def backSeed (k i : Nat) := lined (cnt (Nat.add k 3)) (trk k i) (liveKey k i)
def apt (k i d : ℕ) (R : ℕ → ℕ → Prop) [DecidableRel R] :=
  let D := (Finset.range (i+1)).image (get 4 d)
  decide (i < D.card ∧ (∀ a ∈ D, a < k+2) ∧
    ∀ a ∈ D, ∀ c ∈ D, a < c →
      (c-a-1 < k ∧ R a (c-a-1)) ∨ (k+2+a-c-1 < k ∧ R c (k+2+a-c-1)))
def heightX (k : ℕ) := cond (Nat.beq k 6 || Nat.beq k 7) 11 10
def zone (b : ℕ) (f : ℕ → ℕ → Bool) := every 8 fun j =>
  let k := j.succ
  every (Nat.sub 18 b) fun l => f k (Nat.sub (Nat.add b l) k)
def stockTest (s : Library) (k i : ℕ) :=
  let v := raw s k i
  let n := cnt (Nat.add k 2)
  let g := cond (Nat.ble 11 (Nat.add k i)) (lined n (s k i) v)
     (wheelCover (Nat.succ k) (roots s k i) v)
  cycleTest (Nat.succ k) (s k i) && (Nat.beq i 0 || g)
def xCheck (k i : ℕ) :=
  let a := Nat.ble 11 (Nat.add k i) || okF k i
  let g := Nat.ble (Nat.add k 2) i || Nat.beq i 0 ||
    apt k i (Nat.shiftRight (xmask k i) 8) (fun _ p => p ≤ half k ∧ get 1 (xmask k i) p ≠ 0)
  stockTest sx k i && a && g
def allStock := every 8 fun u =>
  let k := Nat.succ u
  every (Nat.succ (Nat.sub (heightX k) k)) (xCheck k)
instance canY (k i : ℕ) : DecidableRel (ChooseY k i) := by
  intro t p; unfold ChooseY Small; infer_instance
def chosenY (k i : ℕ) := Nat.ble (Nat.add k 2) i ||
  apt k i (Nat.shiftRight (ypack k i) 256) (ChooseY k i)
def checkBack (k i : ℕ) := Nat.ble (Nat.add k 2) i || backSeed k i
def dataOK := pinTest && zone 13 checkBack && zone 13 (allArms sx sy) &&
  zone 10 (endings sx sy) && zone 10 (fun k i => checkQ k i && checkN k i)
abbrev Cards := ℕ → ℕ → Sparse
def major (k i : ℕ) := Nat.ble 13 (Nat.add k i) || Nat.ble (Nat.add k 2) i
def markers (k i : Nat) : Nat :=
  cond (Nat.beq k 6) (
    cond (Nat.beq i 8) (0x1f93b67d49053ad0ed9f524ad0530bc2e3041ead0ed9f52414eb43b67d14d2421a493cdae3b67d49053ad0ed14e7dad1240b02b8d4020a02709ac53842329dfa0820a3485314eb43b67d49053ad0ed4927db3e172eee7ad0ed9f52414eb4490ed14e7d1de721705b7d4367dc57158038dc531c451988ed9f52414d24ad0533b6b49f40e12c1c69e24134420e5a8739df118120f5a5144328850208ea0) (
    cond (Nat.beq i 7) ((Nat.add (Nat.add
        0xb90b70a51b61b54a85e209d09b8670a71ae0307b05981cf598d181cf030d187b003a0000ed85cb3914a07691708d0dcc292a4a27a41065689b331cf07bb312e907a038a2403000891701f01c03f0ec0ec00703e0348ca2a34acdf10232ac66d06603c00300d0f904b9579530ea0e495808a4b10e97809520de0e11cd82f39f5780a77f24880a405209208e06809808f0907810710b108707082182ccf88280a683907703705f042b1e06c03b081c2c0515fd9be0508098008327ab0727d501a02000e00a00d060022016018a794bb4bb01b0897f98197f97c84f5010014004006009a4e0050124ac57a0240244960a11cde9e1cd7da0630910b50bd91848d08c91709e92f0590a209f0583920ac0990a805a0b90273a500100102504600201100139c4854850150af07903f0797b9c758406672b1a2139dedd1b2c18a1fc172ab0c12b4690b1f0b20a7048c081f702600000001e04a00039500002801301301969008071e02b039055049e0302a01d06a06b01704707c06204505400c04405c08306f07f05704e03602e000b4904c06903105b02d02905d02f00f02186978004304d08408606e04007506106705e00b03207d06403d02c07408505608204f06d (Nat.shiftLeft
        0xfa244a32a30331cfa244a30332a30bca410350732a34acdf10232ac66d1380012c0094b277cb03a0000ed85cb3914a07691708d0dcc292a4a27a41065689b331cf07bb312e907a038a240ec0ec00703e0348ca06603c00300d0f904b1380012c0094b277cb03a0000ed85cb3914a07691708d0dcc292a4a27a41065689b331cf07bb312e907a038a240ec0ec00703e0348ca03000891701f01c03f06603c00300d0f904b8406672b1a2139dedd1b2c18a1fc172ab0c12b4690b1f0b20a7048c089579530ea0e495808a4b10e97809520de0e11cd82f39f5780a77f24880a405209208e06809808f0907810710b108707082182ccf88280a683907703705f042b1e06c03b081c2c0515fd9be0508098008327ab0727d501a02000e00a00d060022016018a794bb4bb01b0897f98197f97c84f5010014004006009a4e0050124ac57a0240244960a11cde9e1cd7da0630273a500100102504600201100139c4854850150af07903f0797b9c750910b50bd91848d08c91709e92f0590a209f0583920ac0990a805a0b91f702600000001e04a00039500002801301301969008071e02b0390551cb0b01c90b81c70a30ad8e00a01c20a90880ae1be0930bb9211ba1 3584)) (Nat.shiftLeft (Nat.add
        0x094b277cb03a0000ed85cb3914a07691708d0dcc292a4a27a41065689b331cf07bb312e907a038a240ec0ec00703e0348ca06603c00300d0f904b7b39af000009009ded03a0000ed85cb3914a07691708d0dcc292a4a27a41065689b331cf07bb312e907a038a240ec0ec00703e0348ca06603c00300d0f904b2a34acdf10232ac66d7b39af000009009ded9579530ea0e495808a4b10e97809520de0e11cd82f39f5780a77f24880a405209208e06809808f0907810710b108707082182ccf88280a683907703705f042b1e06c03b081c2c0515fd9be0508098008327ab0727d501a02000e00a00d060022016018a794bb4bb01b0897f98197f97c84f5010014004006009a4e0050124ac57a0240244960a11cde9e1cd7da0630273a500100102504600201100139c4854850150af07903f0797b9c751f702600000001e04a00039500002801301301969008071e02b0390558406672b1a2139dedd1b2c18a1fc172ab0c12b4690b1f0b20a7048c080910b50bd91848d08c91709e92f0590a209f0583920ac0990a805a0b90ab0da09c0ba0970d60d50530d30b30b60d00aaa7b17e0cc09a0b40961df0c72df09507e0c308b1770e70a70411cf1cf1cf1cf1c (Nat.shiftLeft
        0xb334a3b334a3a23c232a41cf7b3a23c232a47b31cf0ed0ec3b90dc03a0000ed85cb3914a07691708d0dcc292a4a27a41065689b331cf07bb312e907a038a240ec0ec00703e0348ca06603c00300d0f904b7b39af000009009ded03000891701f01c03f1380012c0 3584)) 7168))) (
    0))) (
  cond (Nat.beq k 7) (
    cond (Nat.beq i 7) ((Nat.add
        0x8391b1710209e107a17986111d0f40c2c2b48d1d805903001060b3c9d9b04c8560548678686fdaf991a0490320740190870c108102507b6b703102f3d10730a48bc09708c24007708a17d11d0f40c2c2b48d1d805903001060b3c9d9b04c8560548678686fdaf991a0490320740190870c108102507b6b703102f3d10730a48bc05609ca4502c04d23709708c24007708a17d6de6dd6dc6db6da6d96d86d76d66d56d46d36d273c6d07076ceb656cc02d01809b01a09f04f02b05305504000a00900872c75a00b6e672576f06408607809309006a07e01201604a8cd59f8fb75070502371c04174209404e0a100e06603303b03703901d05c02401c00477e7846f94817230880840850aa0960360a301f01ea6903507f04b06c6f574b73e734a6502806905f0a802204430703a0203010a908d2fe04801177905a71838109224502609d09106d24005d0f408009e0720a205809a09501500603f00005205186e08e09800c0790050700a600100f72a0760a000205008b06001b03d0a517e02903004217a06b0170a706804602106703803405e09900d04503e07501308908f03c06506f07d06306201404706105b02707106e00702eb780820ab0430036ce07c (Nat.shiftLeft
        0x11d0f40c2c2b48d1d805903001060b3c9d9b04c8560548678686fdaf991a0490320740190870c108102507b6b703102f3d10730a48bc09708c24007708a17d02a9920300570 3584))) (
    cond (Nat.beq i 6) ((Nat.add (Nat.add (Nat.add
        0x09d8a260a9b9ab085819a02f4a20051ca1e095bb41007c2b8054016a034807328541b9064c1f0000c07708a40b3e26c1de0a6414f0560107081028d077ca7904c5c0b08d8055ee789fe05a40b4076801827e4269093409a0760097059c1b607841d00334223b7901ec010c9ea06b410100709e6076c6fc08e81fd00009e009dc2b909f01b801c812b0a902c106ac1f60a1423507dc03101a0019012027e2a400d800c00b103e0242048809d001c08c08041cd0a682170518a571b8418408800710298121053426301981140a6c0930adc070071c17400b0053024419001240b902081fa07d018503cc08009c421c0240260090010d03a009c0924172089828705742ae031423e030004108600e4097024609e414208c8036005419b1aa417e09501c306502ba1a8c11d7f20222e0d829f0ac4155084c103031c18800e414e03582c30ad82b50a3016dddd406c0a881d2066025a387426f036404cfda01bb068015e020c0ed072d13d19eca8a03982060988060082c14304bc09b084400903b813d08b009906e800e010002b058416002bc200c5ac1a601281f806d020a0a0824c07641f905c410c0ace28e08b7bf8efdfbf601940f50a902bd096425f09f423d (Nat.shiftLeft
        0x0170289003ce0009a005037f773137ec0c202a80db08081ed0188214059411608e4df03284086547c28103bc25d03c589f33840fc2abc252610c1ac081c19c034002d09440c609e8db6002c046055c09209e02ad036822802ecdd0373c0ab0688dcc070004e04d378f02f821903ac0380800dc202a77350714dbe057003d03dc19501fcdb802eb6c6067f7b30388db236c41f50a442830a8f62807fcdaa0324173089415a3694297008429601e8182038406708fc1d1068c1bc004004b365c10636541ce364c25b0a80130363cd8e363401b362c0a709ed51e0837d4a05ac179022804d0a2cd8008e00e9db7811a0a5025535e4d78020420322902930174d3c06cc124009427307981fb35acd6a00442c60943aebeba7a5080e8d620a902bb063c20909fc234059815402e009f01082880018129078803f07f823709900ae00501180abfa5b073c21a05ec0e3ea78265299c06a01d8a6405102860280a60093c0e5625c1bf296ca5a061c0f0023803306f40c3054ca520028140293c09609b4a4c035c23b05fc18e03f80ad697426e075807e05242bc28fca3e0310a3c08781270730a3807180d3052c095011c1a500dc26b052ba2d06642c2025013726d0a28 3584)) (Nat.shiftLeft (Nat.add
        0x4f152300a4013bb295371022c2c0009c2b202894b0682d29c4cb94ac09381dc4af406147694a652941d549253e450a130b4b881ee5277257526c0a84fec29252194964c7549402253ba06452004f4948e07c948c515308c49c12244a113b7d32541406060af4ec415600912b351f41fc4d151ff004c2d9884944650dd4748a4e14e0a9227885c21d189361fd063118e0a7820f0160280015c258461c0ec0aa739409a8148048d180084b355015823c45ed17a08ab3a504001ea0505174e71c25e0a3d170092116e007916c45ac0dc45a5168043c03545941c9458e4370010045457c0a40ab0115456f397032c19708c0f013820247070805b05bf42e032017509b007c089023101ac18006d408de7600a50843317042fb0702c893319f82be0498133165410e0a541ca0a9c24308201c4075c12d44bc14509c02bf0083420021421d58840a1058c272069c1e901e404443e428e431332109d111a446511808542a1616c032326111209981f1443c15204e825301e00fd44273f508bc12007940e7440d102067819d022020e43f50fc03390fa06c411f00680f4089c20c091501600482fc092b798ddcb71d80b41860a902b006a1adb891e1fc381c20505c011e (Nat.shiftLeft
        0x552d89655f5768591989262458905cdd88e0149749622d88ab2395b659398866215619c9717b15ebd880b35587e00b956d060d61b55015b1095c0b60099874563188702f0034037e6675e8d62761aeca1e50d8680211866e84d68a06c00ca61857c65c056b25ece5205e00a8701bd6a906bc074cae17ab5f4c27561455f203057396134298f8e184a7fe81255f116dc5f7576f5e2d8426107bae55a183e0152d0a01ec2aa02b1744044d7c1af0aca060cc1e75cc805a60bd7a8558972656bd69b563416259901a9059255d038006e5e098205e601365cbd76402c181a03c95db08b978d0906d04565d81257d95805f0d73560356cc96ee0e2602411200ed6365d6023305655da01b431e88617d05ea975501a6d2a0a92283855e1be89162050626937545551449ea95f4aa15105292575488429d4b225f04ed82a54ee302c018d3bd08854064fc924d4b2d40e50492e953ed3d953e4110c0dbf5a008f01c07ad4f2513d37253bd4ee0ad141ac19d4ea00354e804c81e050712a50634244028c1c8537e5ca5375346074c0514ec309a4bb531753541044f5d4d2027939206b94ced9a1328532c1ef50f527602fd4c6ef930a8530c1be4a3c0fb50d936c51454bc 3584)) 7168)) (Nat.shiftLeft (Nat.add (Nat.add
        0x67400b51c700ff04b990d55899b60417f8e22d12dbde0f9b160d4192443413919602ab67bd17c60e94c44dfd24c62240ddc25d82690dc2a81c09661df7f4c935c50b24e650cdae589ac7ec00cfd9750ef57e7d762a29c1f04e3bb90000369667594c017816e53aa9d0838982f0017f8d527d5c2476960a663e34e057d125ec359e9be9982a06298cc63ed8be708db71708408f707daf263fdb2f677db40cd8c00c6ad9af3021dace056d92e6bbd96c6831aed6cf999bbbb1b1c63e80d4092c075078d92205f59a86341c006ffc13e0075b266595a9a04a80646fddbf66cb9a3f00bc261d6d812c0261b3dda35a7107501c16b49b7a6f9da076615be4a3dd95200f9a7706c9bdebda5bdc62edbda6c959700331a960a709c76f4c13c7f8c1b76d45aa46d9e84f6af197c0a29bc863de85702ddb7007a309f0165a210531bbe05dda996c1c1e46ee40d16e2992b653dbb465ada016599bb0688819605f1bac054403c6c77e936b85ba66e9594d017db5e0421958087db9e6e75b9c63bd8d36e65b986e5dab50691a526e4e05f6ab81110775a1f6a4026769c195706aa2e688fdb236c85a8800ea0f30a9228985ce2276cd1aee062d53f5ee41f396e42845ccc07d (Nat.shiftLeft
        0xe97f7f2046e962000404fa8f083c4070ccb372782354bd9e1197017628b80faa67a1d5f59c8a6f41c9f7e1730d7a80f2a36d142a460d615a040acb74ed0977b7104722ef48c72907465310562c7f1888d19ec21b7efe55d67b448d70f422bef92eceb5cc8525eec2a4be9bd407ea364f1cb51a0d9cdbe23860e1203546c30cecd9c69d4e1c045c02ad5b085267f9f9a653c17805a3e23f67281ace82dcfe97dd78651ba0e0e2801654b19750e2000203a9cd03858a1804a00f667400b51c700ff04b990d55899b60417f8e22d12dbde0f9b160d419257e7d762a29c1f04e3bb90000369667594c017816e53aa9d0838982f0017f8d527d5c2476960a663e34e057d125ec359e9be9982a046e962000404fa8f083c4070ccb372782354bd9e1197017628b80faa67a1d5f59c8a6f41c9f7e1730d7a80f2a36d142a460d615a040acb74ed0977b7104722ef48c72907465310562c7f1888d19ec21b7efe55d67b448d70f422bef92eceb5cc8525eec2a4be9bd401b5b3c82bb18b6e7ddf770e78022047010a02410b003e5f3570f58b63cc35d30b7433b00a01090687ad6cb55a333eb6097d9751a3651ba0e0e2801654b19750e2000203a9cd03858a1804a00f6 3584)) (Nat.shiftLeft
        0x46e962000404fa8f083c4070ccb372782354bd9e1197017628b80faa67a1d5f59c8a6f41c9f7e1730d7a80f2a36d142a460d615a040acb74ed0977b7104722ef48c72907465310562c7f1888d19ec21b7efe55d67b448d70f422bef92eceb5cc8525eec2a4be9bd4003791723c6c481c4580291f1c3b21b0050020612b770f86e37f15c3e7903257c5ac6d662d66d319fb749253f9fb4f6308dcb0b16b651ba0e0e2801654b19750e2000203a9cd03858a1804a00f667400b51c700ff04b990d55899b60417f8e22d12dbde0f9b160d419257e7d762a29c1f04e3bb90000369667594c017816e53aa9d0838982f0017f8d527d5c2476960a663e34e057d125ec359e9be9982a522413f000154b05e9504a5fad115800a86653a6d490ddbae82bd1da0e2234dd15f14143e52ce584939da052974f8cce07cb0b0b7361416ca78912cb5d0135002001744bb49b5405d422760f5b36d8dc8d055bd6ee23c070467b9740021d5c0270ed79ad0c5 7168)) 14336))) (
    0))) (
  cond (Nat.beq k 8) (
    cond (Nat.beq i 6) (0x48a0214884874861ca7a385c48287b48043547e0121a247b69b47994619995a47547473f7c854251f5151e456902503a02301f02a1562591c48aa3ff2570440038ba3fa05a3f873301615800c92f8c90053f051e53b3ed0079660373852a701038204a1b511d37e13519b37b38a37903203501737579720210100437003c00001856f00104c04320000812d02d1b603918205700f0590ff1f503e05800e0190500360300141ec0310240481db00a05b5301e445200692d04701e04200d03302905204e02600905103f04002f05c02c03d01a03801305404102202e0270020070550530341000200460f70280490f404d02b01b01d0ef0ee05604b0110ea0e90e804f01504503b0e300b01c04c0df) (
    cond (Nat.beq i 5) ((Nat.add
        0x741f32dae78f0535bdcf8b6e040a82b0f5689c02e820501489801982e101689441220a112281aa41223ad0088c3fe03310380e902d9e500da88401ba20808688043f82181956a643d82e411c0c226080641e805c3d921c81668703e89fb505a0d551f4f510d208f433a1981640a443181601d007442f82550ba09403780f01d409e06801e41cc05aded014c17a850d96031061e0df071810413a00e017eb5c140439030824c0d005201180788640121a2002816c3011b282dc0c8067054dda407a04901c31081a4382075809803e41d01a106c0d80071c9a8dc0be015d7400a413802d063802c0020ef20602a80a20d9041028401e0dd461016414440120028e40f00bc1fe013c03a097038e3707ec04703500b87e40e704f82941b008c01282b87d40de054035c18000d070032c044046003005812405001901380aa01715e809c03809800400d40180ba00281d856605402f02671c804002281f40ca0cf04283b0042018025821017607f00100e80f4075014023402004d01602fc012003079806c09807e05a020c0f8011062804c0760a303000ac05407b058022c50601a69281c2ed40d6022018c062048077026c11206e039009015e0be05a829c1560ce (Nat.shiftLeft
        0x2329ebd2bde6872f281b40c801c824006c0425e90394060d030440000040cff63bba600e60ad3d9818812c0f502553d98320c607681981c4cef05880fb79809a035836c0aec126731dc64c8bcf01fa6fc1860e166f03c99b8d256078344100cd706e03500280e43f601581e0bef03b83341147e66651ec19901553a233159880d303483c598130f616021d9799cd0488325eb16b4060a2aade4822b 3584))) (
    0))) (
  0)))
def hybrid (k i : Nat) (x v : Vec) :=
  cond (Nat.ble 6 k && Nat.ble (Nat.add k i) 14)
      (dom (cnt (Nat.add k 2)) (directions (Nat.succ k) x) v (markers k i))
      (dirTest (Nat.succ k) x v)
def rounds (m : ℕ) (v : Vec) :=
  Nat.ble v.n 1 || Nat.beq v.n (Nat.mul (offset m v) (Nat.succ m))

def checkRoot (s : Library) (k i : ℕ) (v : Vec) :=
  let m := Nat.succ k
  let b := Nat.succ m
  Nat.beq v.n 0 || (every (Nat.succ i) (fun j => rounds m (s k j)) &&
    compareCols (cnt b) ⟨Nat.mul v.n b,rollBack m b v⟩ (roots s k i))

def atQuery (f : Cards) (k i : ℕ) :=
  let v := nd k i
  cond (Nat.beq (Nat.add k i) 10) (checkRoot sx k i v) (
    Nat.beq v.n 0 || cond (major k i) (hybrid k i (larger sy k i) v)
      (showAll (Nat.succ k) (f k i) v))
def allGates (f : Cards) := every 8 fun u =>
  let k := Nat.succ u
  every 2 fun j =>
    let i := Nat.sub (Nat.add 11 j) k
    major k i || gateCheck sx k i (f k i)
def tipTest := tipRow (sx 1 0) &&
   every 7 fun j =>
     let i := Nat.add 10 j
     compareCols (cnt 3) (dihedral 2 (sy 1 i)) (sx 1 0)
end

theorem more {n : ℕ} {f : ℕ → Bool} (h : f n) (g : every n f) : every (n+1) f := by
  change (bif f n then every n f else false) = true
  rw [h]; exact g

theorem splitB {x y : Bool} (a : x) (b : y) : (x && y) = true := by simp [a,b]

/-! Position data.  The high bits give the set D in `Picks`.  The low
bits of xcode select gap sizes.  The low bits of ycode also specify the
starting positions for the chosen gaps, grouped by gap size. -/
def ycode (k i : Nat) : Nat :=
  cond (Nat.beq k 5) (
    cond (Nat.beq i 6) (0x6543210000000000000000000000000000003625140432615054321600000039c7701d5) (
    0)) (
  cond (Nat.beq k 6) (
    cond (Nat.beq i 5) (0x65421000000000000000000000000000000000000210261542605410000c321044010f) (
    cond (Nat.beq i 6) (0x65432100000000000000000000000000000021032615043216054321000123318660195) (
    cond (Nat.beq i 7) (0x76543210000000000000000000000032104372615054327160654321700018442088021c) (
    0)))) (
  cond (Nat.beq k 7) (
    cond (Nat.beq i 4) (0x75310000000000000000000000000000000000000000031570531700007314814004a) (
    cond (Nat.beq i 5) (0x76431000000000000000000000000000000000000360437160417630000c31983300cf) (
    cond (Nat.beq i 6) (0x765321000000000000000000000000000000372615327605317065210000f6294550155) (
    cond (Nat.beq i 7) (0x76543210000000000000000000000037261504327160543217065432100015739c7701dc) (
    cond (Nat.beq i 8) (0x87654321000000000000000483726150543827160654328170765432180001b94a4990264) (
    0)))))) (
  cond (Nat.beq k 8) (
    cond (Nat.beq i 3) (0x75200000000000000000000000000000000000000000000020275010800088020006) (
    cond (Nat.beq i 4) (0x86420000000000000000000000000000000000000000048260642800005500005000a) (
    cond (Nat.beq i 5) (0x8653100000000000000000000000000000000000031016538063185030ca219024008f) (
    cond (Nat.beq i 6) (0x8754210000000000000000000000000000002048710542817528074104c8e5218440115) (
    cond (Nat.beq i 7) (0x87653210000000000000000000000032103827165328706531807652106112631866019c) (
    cond (Nat.beq i 8) (0x8765432100000000000000032104382716054328170654321807654321081188420880224) (
    cond (Nat.beq i 9) (0x987654321000000432105493827160654392817076543291808765432190a15ea528aa02ad) (
    0)))))))) (
  0))))
def xcode (k i : Nat) : Nat :=
  cond (Nat.beq k 1) (
    cond (Nat.beq i 1) (4097) (
    cond (Nat.beq i 2) (0x21001) (
    0))) (
  cond (Nat.beq k 2) (
    cond (Nat.beq i 1) (4097) (
    cond (Nat.beq i 2) (0x21003) (
    cond (Nat.beq i 3) (0x321003) (
    0)))) (
  cond (Nat.beq k 3) (
    cond (Nat.beq i 1) (4097) (
    cond (Nat.beq i 2) (0x21003) (
    cond (Nat.beq i 3) (0x321003) (
    cond (Nat.beq i 4) (0x4321003) (
    0))))) (
  cond (Nat.beq k 4) (
    cond (Nat.beq i 1) (4097) (
    cond (Nat.beq i 2) (0x42002) (
    cond (Nat.beq i 3) (0x321007) (
    cond (Nat.beq i 4) (0x4321007) (
    cond (Nat.beq i 5) (0x54321007) (
    0)))))) (
  cond (Nat.beq k 5) (
    cond (Nat.beq i 1) (4097) (
    cond (Nat.beq i 2) (0x42006) (
    cond (Nat.beq i 3) (0x321007) (
    cond (Nat.beq i 4) (0x4321007) (
    cond (Nat.beq i 5) (0x54321007) (
    0)))))) (
  cond (Nat.beq k 6) (
    cond (Nat.beq i 1) (4097) (
    cond (Nat.beq i 2) (0x4200a) (
    cond (Nat.beq i 3) (0x64200a) (
    cond (Nat.beq i 4) (0x432100f) (
    cond (Nat.beq i 5) (0x5432100f) (
    0)))))) (
  cond (Nat.beq k 7) (
    cond (Nat.beq i 1) (4097) (
    cond (Nat.beq i 2) (0x63004) (
    cond (Nat.beq i 3) (0x64200e) (
    cond (Nat.beq i 4) (0x432100f) (
    0))))) (
  cond (Nat.beq k 8) (
    cond (Nat.beq i 1) (4097) (
    cond (Nat.beq i 2) (0x6300c) (
    0))) (
  0))))))))
def unitV (m l n x : Nat) : Vec :=
  let f := get n x
  let g := Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun _ h w => Nat.lor (f w) (Nat.shiftLeft (h (left m w)) n)) l
  ⟨l*n,g⟩
def z1_0 : Nat := 14
def z1_7 : Nat := 6
def z2_1 : Nat := 474
def z2_2 : Nat := 444
def z2_5 : Nat := 422
def z2_6 : Nat := 0x387dc
def z2_7 : Nat := 0x1fe0e58fb4e0
def z3_1 : Nat := 0x15534a
def z3_2 : Nat := 0x19abe2
def z3_3 : Nat := 0x1fa3ebfe67cf5e40
def z3_4 : Nat := 0x29f9fe07f84ff79dee77fffb91af9640
def z3_5 : Nat := 0xffffffff1f8087cfff672ffffce76d4ab17ffd7fff094b5beb6b66fb64ff000
def z3_6 : Nat := 0x7edfffffbfedfc0001fe0fe0f46fc7feb687ff0d8e3f06bacf089fffbfecf6e9fc1c9a5ed6d7bd83ba8fe0000
def z4_1 : Nat := 0x295221134414a
def z4_2 : Nat := 0x1acd06189631230e6cac9051c8
def z4_3 : Nat := 0x5bf7cf724835c0b3d9de19f00003fc6986a72cd1f4b9243363b6a6139d206007e67f98fb869d101dfaa80e42a50928ad75ac8a88894c3c4200
def z4_4 : Nat := 0x33808e7bfffffff3ff73cdfd22dc7cc0682e7cffcfbaf8b1673703af3e9af6ae8f40b1f00647ffffe00c0000780f80001efdefc1bee7b8f8d2d91bdb3ff7dff36648054cb7d8dadef53f9b832dfbdd375e3e09063dfb22c7f46b0979f1c0dfa3086b48b32c1c01300044e40c1ed02cf23b3ffff8613f0387d487f1e6fff4e574b1d839ed2078cbf37bf1e925cf93d006a7d6e0c9daba3bb4da7109b8040bdd854a3ffa9f7c9420dab00d7350a2d6e0f91e22cc91cf88021e520cd01c0000000
def z4_5 : Nat := (Nat.add
    0xfc037ffffffffffffffff00000fc0000000000000010000107fffffe000000001fffe04ff8ff03ffe7ffe0003fcf5f0de1c7fc3ff03c7e7fc1ff9e006ffc7f9ffee3ff9ffffff8fc07fefc0bbff0fe045601a7984374136c01d7fefddd5bcf7fd4d52fd5f7a5f3e7f1ff19f5ef4ffc5d17ec180dcffc7f69be482e564f9ff7ffe81e7db99372f0fe36ceb419be5ef33d001de3effc7fbefcafe715fa93079ef31ec7054a0b3fff3ff5ffff759ddcea6de7b377ff87bef6cfbb64f67ed8d0266400d67060004004aa1fb7213010012240388d303f083dc69663db007fedf7fd97cff9dfbfd15686bffe1fddffe480f8f5ff7e134207ecc0ef7f00155bffffffecbfffadb35ff4eff0d27fffe8dfc704cc3bcf7ed8c05d8387affb6b2ff2633c7e9ff3f2f7f0344a465f5e30fbfee207e9fb4b555228d67bc383beb560bcb1688f00e66c399fdf41529ebdfdf0df27e23c48fbb8ea991e70ce1f1f81e3067982b9ae109f20bf992dbd27fffbf47f786077f6fffef688961e8281a4ce6b83e84f658338d99b0d67b74bf3801f9bb001c303b040ffcfaec12efb00d7ded9764e13d901383b21ed8801e2300b50b8f00640816b661828058000000000000000000000 (Nat.shiftLeft
    0xfdffffe20132300f2baafffffffffffffffffffdf7cfa9c97ffd5b77b67bbb4fdfec3c41e2221fff864f017b7c06b70bed880fffd7cf7ffffffe7aff7dfffdffdf4e0d6d3cef31a63756dbc2ca89be7ffe8359dfbdc7f370ded78ec1f63bab8b6f558fff0003fff800007 3584))
def z5_1 : Nat := 0x510294224020048044a94020014414a
def z5_2 : Nat := 0x2892104c6394426821060c0000e4911109a08c6391060c00000289210718e4
def z5_3 : Nat := 0x84420200c6022a730fe1c8b84c0b4539404934c5091108901a04e46d0857aac042309420359086203219aa943f628009f0000e00278041e05017d18405100b94204f318108e520044000fe930c47c209600e86e808480e290022281f806120f81904e3bd10448322f9100080028585e1811aa2021203038ac9d01010153df2a1104482e6bb001fdf4882b1c63815818f361603a3d84438798a4f30c43e0110140ec90a4ce1c0041004004380b800001408000878820800c03e0e0a58148004b11443311488e410100009012844007f11e11ec9d8c056423c68504e844000
def z5_4 : Nat := (Nat.add (Nat.add
    0xbee83a80060e00090209fefffdf5ffc1c7ff07f800198400ca200e607f7f9550001c6da033f8032cfffe810008c8180e1e7040840ff8101f981ffe10eb7f600001cf58f9e040000139fe58920906ff81eb45a00e352428c0013da8bde0d0bfbbf3ee3e7803cf8782be4cf59b04d8355801895158083d047411c6f818141e121efeae5f8c220000416048180049bad1689f400fef30e045e7fd40b7a81adb1b295f02910500c1c2f219402044100000ce7c02f8020c180454011823336271b479054086434431063907226e193000e2204780403a01f022004c041d260b4c0082330478082078a31da0883c2721802400020704878004458a8cf810540841503988d508620101c883bfc8b28e3b53e54e530981d890ece0304041000404a0013f96880f3b24a3cfcb9027bc4263384906441ae19109b0301226f9c03647000d2423a23e54d402f80098a36097000440a3226088010ae0812f000980030900098a48882812500009290098ca80625042b86410b5705672071cbc8442807991832ac0369149562540107180b575280c139cfa040005c02032784002101c20e1544279cc42a0708406074563378100000425580208240b2e21000000000000000000 (Nat.shiftLeft
    0x50baf8a1080a180010c7fce787980d83e1408c03910040960c040c0fc046000000000000000007fff00000000000003fc03ffffff00000006080fe00003fff80004101256fe041c0c0e40ffc1fff83f807f804000c7c018c001c1f0080096004e04001857bfd006debf600c60890e164770041d803ab7c2fd11d02db827eaf2e374882042d80782400232184018026e80f0880073096e4980023980ebf3e1b6d912d80370764eb800645acbc7e50546977d8f042db40a58142e2062f088480c06880165eff4a76e73bf38f9dbb8ec0fa90731400260ef4a76c002339d4038b404c094e0820026e80b308671a85801d8003e88104880074180020036462500004fcef968fa1014083e30f990ec918ec186b7047fcbf7ae234ef66e5fbdee9137003a6b30386500d8918381421c0c00f681888fbd9b702013a06058410ad2602680084063054009ba6cbafb125010ad2102eda368120021d403860afc610c779c9204524100adb3c2b21d6941ab20a807fa09022008036063000008f014954a0001000163db5200c1f9cfc000006d00ab0000c0fbc8000b94053dbcfb07230d785575fe730fa17c21b98011f602300070100400dd900381023a0d25560194afc85 3584)) (Nat.shiftLeft
    0x4056000135c01180f10302a002c092964fc201888017de013730082388003a0129f852d76a1fbf8ee2481dffe2ce77ff82a24cd84975de340465eede0008048bbfdfc1030c4b75205000f9bdd0246f0104d5321c4036100974f62be06425800dbf249692effe259fd01d20584ab04dc0204b304941023f800030000463823c8a411b03dd78aa12f83b7d7dad888ac0208014936ae4bff71ed9b96ebfa80ac412d06cee01d80643dbd3004396e30649a0304eb1b810001980b2890019fbd23981043482fb74d2b8801f380c73edd80c0440010bfd81204 7168))
def z6_1 : Nat := 0xa500800051029400900890000080000002240000480448510294000020000000294020014414a
def z6_2 : Nat := 0x10010002014c34006060200c00040042200143003820138f011c14402888801111009000840802802010a0010e0001001000000200040c2342001882010c02080411004202201a0000c80541001822128b0114000800a04080002a002000010000080000410130d0018388803001100308d0c00e08079e0238
def z6_3 : Nat := (Nat.add (Nat.add
    0xd602081004c000004a640004208161890487021410a04104528131c0cba14400010204180750575452b800d400089502e985d700506050020000418814220007d881c611020071607d8045400000008800301f16071074c00820c8081c300205c30040100102a00029ecd78482d0067b3594082000114001f400338002801ed18f725002d00040008030864100210102f2101400ca4f4b84802018190f016418040240420205e20400200a220345000a40a08000040079008948010001681643f68c66824004910c200004000443089034100400002440011200000012004000034010130e0058f0480480800009c40200080008000006008900220870609002808201e8040200400205e0002800209e8240204210321e00083008048080040bc0320000da4c08492401369385010000011400261008a000a001a47a106030800972471e0c200030c1000408e0000400010009245100d23f142000400000000900100608308001004180c4009001006830000150051a0c00001041000000bd7209d844800144e246410402800042328800f44e6745d00028c224217000081208010040854f261025d20033c9c7a04000008a000ea804fc005000b63d22000000 (Nat.shiftLeft
    0x80042040c00348440da08006406244682000c00204e9404f8c02204000000350181020000014889490b2044171290002010020b0800b0004170251e010182291087804020404020051210242c089bc35008600026b0520002800104004050025202c8012744a400000880007900a8c000421f40020000408840000be01104010000f1008000ff00000040000000001f1400004180001820000bce000184fc041000808001001400208a40263a161428e000606003002004fa02210048800110805f3424200009c0090401000070001004110402c0d04006a0173000000880002010000000000912000440003c0a7d70c1214f000140210556180005e000c30088587824a812901080183021c00000040650760a26e2028e000005ba8008000c02000008e018084b80100400000000040100404a0060c08700800020412f030518041043c40840006011018009f880a08000807e0104082040000005022a22940cca06740c20010010208008004c22974006a01444a811842ee800000820000001000000000004800010010011a040000104170401f000480848024b88018002109224048003280840020040080c0080041680402077c42b0009080001100e884 3584)) (Nat.shiftLeft
    0x42400020218301442000f400c2510080000040008c0044600001800020b84700200204c070c0400003061c8e0202fff0de0618004fec161060a004c1001c8400c280b200ebd13c80000066a914c1c0400800406c85129c000000244102085800b5a8180c20101040c0034044240000220 7168))
def z7_1 : Nat := 0x5102940000200000000000a5008000510294000000112000024022400000000000080000000000000000000900890000000000002240000480448000a500800051029400000000000080000000000000000000510294000020000000294020014414a
def z7_2 : Nat := 0x105a0806000420506800088008440004030000000040200000040040200000000002a0c561002100a104004020105e1807000428707840008200200001040208080824022000011080000530180000014130180000000201000000200201002000010000100e0000000000000000000000000000000000000000000000000000304021cc06001000504c06208008000208041000041001000008201040404120110000088400002980c000000a0980c00000000002a0c561002100a104004020105e1807000428707840000000201000000200201002000010000100e000000000000000000000000000000000000000000000000000000000105a08060004205068000880084400040300000000402000000400402a83158400840284100100878621c20150e0f08
def z8_1 : Nat := 0xa500800051029400000000000080000000000000000000000000000005102940000200000000000a500800051029400000000000000000004804480000000000011200002402240000000000000000000000000000000800000000000000000000000000000000000000000000000000000112000024022400000000000000000000000000000000900890000000000002240000480448000000000005102940000200000000000a5008000510294000000000000000000000000000000080000000000000000000000000000000000000000000000000000a500800051029400000000000080000000000000000000510294000020000000294020014414a
def stock (k i : Nat) : Vec :=
  cond (Nat.beq k 1) (
    cond (Nat.beq i 0) (unitV 2 1 1 z1_0) (
    cond (Nat.beq i 7) (unitV 2 3 1 z1_7) (
    empty))) (
  cond (Nat.beq k 2) (
    cond (Nat.beq i 1) (unitV 3 1 1 z2_1) (
    cond (Nat.beq i 2) (unitV 3 4 1 z2_2) (
    cond (Nat.beq i 5) (unitV 3 4 1 z2_5) (
    cond (Nat.beq i 6) (unitV 3 4 2 z2_6) (
    cond (Nat.beq i 7) (unitV 3 4 5 z2_7) (
    empty)))))) (
  cond (Nat.beq k 3) (
    cond (Nat.beq i 1) (unitV 4 1 1 z3_1) (
    cond (Nat.beq i 2) (unitV 4 5 1 z3_2) (
    cond (Nat.beq i 3) (unitV 4 5 3 z3_3) (
    cond (Nat.beq i 4) (unitV 4 5 6 z3_4) (
    cond (Nat.beq i 5) (unitV 4 5 12 z3_5) (
    cond (Nat.beq i 6) (unitV 4 5 17 z3_6) (
    empty))))))) (
  cond (Nat.beq k 4) (
    cond (Nat.beq i 1) (unitV 5 1 1 z4_1) (
    cond (Nat.beq i 2) (unitV 5 6 2 z4_2) (
    cond (Nat.beq i 3) (unitV 5 6 9 z4_3) (
    cond (Nat.beq i 4) (unitV 5 6 30 z4_4) (
    cond (Nat.beq i 5) (unitV 5 6 87 z4_5) (
    empty)))))) (
  cond (Nat.beq k 5) (
    cond (Nat.beq i 1) (unitV 6 1 1 z5_1) (
    cond (Nat.beq i 2) (unitV 6 7 2 z5_2) (
    cond (Nat.beq i 3) (unitV 6 7 14 z5_3) (
    cond (Nat.beq i 4) (unitV 6 7 70 z5_4) (
    empty))))) (
  cond (Nat.beq k 6) (
    cond (Nat.beq i 1) (unitV 7 1 1 z6_1) (
    cond (Nat.beq i 2) (unitV 7 8 3 z6_2) (
    cond (Nat.beq i 3) (unitV 7 8 25 z6_3) (
    empty)))) (
  cond (Nat.beq k 7) (
    cond (Nat.beq i 1) (unitV 8 1 1 z7_1) (
    cond (Nat.beq i 2) (unitV 8 9 3 z7_2) (
    empty))) (
  cond (Nat.beq k 8) (
    cond (Nat.beq i 1) (unitV 9 1 1 z8_1) (
    empty)) (
  empty))))))))
def optionD (k i : Nat) : Nat :=
  cond (Nat.beq k 2) (
    cond (Nat.beq i 8) (0x30e798050004) (
    0)) (
  cond (Nat.beq k 3) (
    cond (Nat.beq i 7) (0x633b936e6dc5b5b516929a50a436838e714e290498911091ca3806f0dc1ae3245f0b015c284478740de1602a83a0400640b01402600c027) (
    0)) (
  cond (Nat.beq k 4) (
    cond (Nat.beq i 6) (0x76e3b21d0ae7a73a3955c90e477213831c14dda6ecb721b88dbc6d22cf1674b2a5932c65628b015782b7d5b2ad65642b1d56aaa554c2a5951aa7c53629ad4cea6652f29714a2a3e51ba8b542ca0f50728093f69f24e9270d3629974bb25cd2c8961498249923491346323051808ba45922b514e8a3450227d13a89c44da2690f887a43b21d50a884a423a11908883441720a905282741320710148084001ff0ff67f33f91fb8fda7ec3f51fa4fb47c93e29f04f727b23d69eb0f567a83cd9e60f267923c89e40f0c7803bc1dc4ec47613b01d68ea874739f1ce8e727343999cc4e3c71738b1c48e1c7033809c00dfe6fe37e9bf0dd46e23621b08d806b13581abcd5a6ac3559aa8d4c6a53511a80d3a69934b1a4cd0c68333b19ccce467133819bccda66a330994cc926483239910c8663d31c98d4c666323129888c4061e30e9864c2c612306982cc126083039814c086023009800bfe5fb2fd17e0bec5f52fa17ccbe45ef2f697b0bd05e52f1177cbbc5db2eb1754ba85d22e89738b985cb2e19708b825c02df16e8b725b42d916c4b5e5ae2d696b0b545a92d39698b485a22cf9674102) (
    0)) (
  cond (Nat.beq k 5) (
    cond (Nat.beq i 5) (0x24343b8590a213c2183f07a0ec1b82503e07409811009ffbf07c8f31e5bca790f01dfbae75aea9d43a774ce89d0b8b712e15c23806f6dc9b4b656c4d5daa3526a2d41a634968ed19a133f676ce59c337668ccd9932f65cca594326648c6189b1161ec3986b09610c1979af25e2bb9762eb5d2ba171ade5b8b6d65ac858eb15622c3584b055e2bb574ae15b2b5564aad552a854ca9551aa2532a4145a8850ea1942a845049f93da794f09d93a2724e29c13626b4d49a5342664ca99131a614b896d2d2594ae95529a514a093d2724d49892d2524948e915222434828fd1f23d4728e11a2314608bd1722d4528a113a244448851021f43c86d0d2194308590aa144268450820e41a829039fd3f87e8fc9f83ee7d8fa1f33e47bcf71ed3d87acf51e93d079cf31e43c6788f09df3bc774ee1db3b4764ec1d53a874ce91d039e738e69cc396728e49c838e718e29c4384704e01be3746e4dc1b736a6d0d99b23606bcd71ad3586a0d31a534868cd11a134067ccf19d33866ccd19932a650c9992322640c798e31a630c598a31061cc317e2f85e8124) (
    0)) (
  cond (Nat.beq k 6) (
    cond (Nat.beq i 4) (0x106a0c4007fcfb1e43b6748e31c53806dcdb1b235a6a0d21a133e678cb19531e624c39812f85e8bc9782ee5c8b896e2d45a4b41642b856cab9562aa54ca895029e530a49482845049f93c2744dc9913125c4ac9512624a4909091e23a4708c91822c4548891021e42c8510820a408800ff1fc3f07d8fa1f23e07b8f61ea3d0798f21e23bc770ec1d63a8738e61c6384700df1bc3746e0db1b43646b8d31a4344678ce198328640c718c314620c3184304600bf17c2f05d8ba1702dc5b0b51682cc590b11602bc570ad1582ac550a9150298528a314227c09c) (
    0)) (
  cond (Nat.beq k 7) (
    cond (Nat.beq i 3) (0x1d0b44f241188a43211047e3a1b8cc622f168ac542913890421f0f070361a0c8602e160a850261208840025) (
    0)) (
  cond (Nat.beq k 8) (
    cond (Nat.beq i 2) (0xa4104004) (
    0)) (
  0)))))))

/-! Candidate generation.  The arrays cache columns while assembling
the packed tables.  These computations provide data only. -/
namespace Hints

abbrev Pair := Nat × Nat
abbrev Field := Array (Array Vec)

def fix (b : Nat) (v : Vec) : Vec :=
  if v.n == 0 then empty else
  let a := (Array.range (cnt b)).map v.f
  ⟨v.n,fun w => a[w]?.getD 0⟩

def layered (d : Nat) (f : Nat → Nat) (n : Nat) : Nat → Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun j _ => if j < n then f j else 0)
    (fun _ v j u =>
      let a := u/2
      Nat.lor (v j a) (Nat.shiftLeft (v (j+a) a) (d*a)))
def stack (d n : Nat) (f : Nat → Nat) :=
  let h := logb n
  layered d f n h 0 (pow h)
def packer (k : Nat) (v : Vec) : Pair :=
  if v.n == 0 then (0,0) else (v.n,stack v.n (cnt (k+2)) v.f)

def findV (t : Field) (k i : Nat) : Vec :=
  (t[k]?.getD #[])[i]?.getD empty

def leftA := (Array.range 11).map fun b =>
  (Array.range (cnt b)).map (left (b-1))
def spinX (b : Nat) (v : Vec) : Vec :=
  let tbl := leftA[b]?.getD #[]
  fix b ⟨v.n*b, fun w => Id.run do
    let mut a := 0
    let mut u := w
    for i in [:b] do
      a := Nat.lor a (Nat.shiftLeft (v.f u) (i*v.n))
      u := tbl[u]?.getD 0
    return a⟩

def lowerA := (Array.range 10).map fun n =>
  if n < 2 then #[] else (Array.range (cnt 11)).map (lower n)
def cross (n m : Nat) (x y : Vec) : Vec :=
  if x.n == 0 || y.n == 0 then empty else
  let ht := logb x.n
  let a := fix (n+1) ⟨x.n*y.n,fun j => blow ht y.n (x.f j)⟩
  let b := fix (m+1) ⟨x.n*y.n,fun j => many y.n x.n (y.f j)⟩
  fix (n+m) ⟨x.n*y.n,fun w =>
    let u := (lowerA[n]?.getD #[])[w]?.getD 0
    let l := low 13 u
    let r := u >>> 13
    if l == 0 || r == 0 then 0 else Nat.land (a.f l) (b.f r)⟩

def cap (b : Nat) (v : Vec) : Vec := Id.run do
  if v.n == 0 then return empty
  let mut a := Array.replicate (cnt b) 0
  for j in [:cnt (b+1)] do
    let w := closeId b j
    if w != 0 then a := a.modify w (fun x => Nat.lor x (v.f j))
  return ⟨v.n,fun w => a[w]?.getD 0⟩

def turn (w : Nat) (v : Vec) :=
  let a := logb v.n
  let b := logb w
  let u := trans a b (stack (pow a) w v.f)
  (Array.range v.n).map (fun j => low w (Nat.shiftRight u (j * pow b)))

def selectV (b : Nat) (v : Vec) (m t : Nat) : Vec :=
  let n := cnt b
  let r := turn n v
  let h := logb v.n
  let g := turn m ⟨n,fun j => r[get h t j]?.getD 0⟩
  ⟨m,fun j => g[j]?.getD 0⟩

def initF : Field := Array.replicate 9 (Array.replicate 18 empty)

def putV (t : Field) (k i : Nat) (v : Vec) := t.modify k (fun a => a.setIfInBounds i v)

def cat (x y : Vec) :=
  if x.n == 0 then y else if y.n == 0 then x else
    (⟨x.n+y.n, fun j => Nat.lor (x.f j) (Nat.shiftLeft (y.f j) x.n)⟩ : Vec)
def mix (n : Nat) (f : Nat → Vec) := Nat.rec (motive := fun _ => Vec) empty (fun j x => cat x (f j)) n
def chain (s f : Library) (k i : Nat) : Vec :=
  fix (k+2) (cat (s k i) (mix (k-1) fun j =>
    let a := j+1
    mix (i+1) fun u => cross (a+1) (k-a+1) (s a u) (f (k-a) (i-u))))

def twigX (s f : Library) (k i p : Nat) : Vec :=
  let q := k-p
  let r := fun j => cross 2 (q+1) (s 1 0) (fix (q+2) (mix (i-j) (f q)))
  if p == 0 then r 0 else
    mix i fun j => cross (p+1) (q+2) (f p j) (r j)

def growX (s f : Library) (k i : Nat) : Vec :=
  let b := k+2
  let u := if b ≤ i then
      (if b == i then mix i (f (k+1)) else f (k+1) (i-1))
    else mix (k/2+1) fun p =>
      if get 1 (xcode k i) p == 0 then empty else twigX s f k i p
  let r := cap b (fix (b+1) u)
  let c := optionD k i
  spinX b (if k+i == 10 then selectV b r (low 14 c) (Nat.shiftRight c 14) else r)

def lowF (T : Nat) : Field × Field := Id.run do
  let mut s := initF
  let mut f := initF
  for d in [1:T+1] do
    for a in [:min d 8] do
      let k := min d 8 - a
      let i := d-k
      if d ≤ 10 || k == 6 || k == 7 then
        let z := if d ≤ 9 then fix (k+2) (stock k i)
          else growX (findV s) (findV f) k i
        s := putV s k i z
        if d ≤ 10 then f := putV f k i (chain (findV s) (findV f) k i)
  return (s,f)

def packaged (f : Field) (T : Nat) : List (List Pair) :=
  (List.range 9).map fun k => (List.range (T-k+1)).map fun i => packer k (findV f k i)

end Hints

abbrev Packed := List (List (Nat × Nat))
def getP (p : Packed) (k i : Nat) : Nat × Nat :=
  ((p[k]?.getD [])[i]?.getD (0,0))

def r0 (k i : Nat) : Vec :=
  cond (Nat.beq k 1) (
    cond (Nat.beq i 15) (⟨1,get 1 14⟩) (
    cond (Nat.beq i 10) (⟨1,get 1 6⟩) (
    empty))) (
  cond (Nat.beq k 2) (
    cond (Nat.beq i 15) (⟨1,get 1 474⟩) (
    cond (Nat.beq i 14) (⟨1,get 1 316⟩) (
    cond (Nat.beq i 11) (⟨1,get 1 428⟩) (
    cond (Nat.beq i 10) (⟨2,get 2 0x369ec⟩) (
    cond (Nat.beq i 9) (⟨2,get 2 0x207f0⟩) (
    empty)))))) (
  cond (Nat.beq k 3) (
    cond (Nat.beq i 14) (⟨1,get 1 0x5f928⟩) (
    cond (Nat.beq i 13) (⟨1,get 1 0xc1ce0⟩) (
    cond (Nat.beq i 12) (⟨1,get 1 0x1aff24⟩) (
    cond (Nat.beq i 11) (⟨5,get 5 0x14fe7d77adf9eb3d7fcfa4dd1c0⟩) (
    cond (Nat.beq i 10) (⟨3,get 3 0x5de5a5e8e7f70148⟩) (
    cond (Nat.beq i 9) (⟨4,get 4 0x1db488cf2206bee92c140⟩) (
    cond (Nat.beq i 8) (⟨4,get 4 0x6ad80c0b004068891b940⟩) (
    empty)))))))) (
  cond (Nat.beq k 4) (
    cond (Nat.beq i 13) (⟨1,get 1 0x1c79f0182100⟩) (
    cond (Nat.beq i 12) (⟨2,get 2 0xb5422a221f04a0378c028028⟩) (
    cond (Nat.beq i 8) (⟨8,get 8 0xe241e2701401870100808808008008000808610054108424006a90004002d103309a4404aa6014040022000000010000000000⟩) (
    cond (Nat.beq i 7) (⟨18,get 18 0x33b9412e9f3b9448642c0037b286084a00178200008010400000000000000001000006001408040000d069a4d2d05606000004008038000e030c40140000000c0102040008736140e167082400dc10000802820a8d20040080000021820021000c1a000200000020000a400000000180000000⟩) (
    empty))))) (
  cond (Nat.beq k 5) (
    cond (Nat.beq i 12) (⟨1,get 1 0x4c30c300c6000450a04070c58002100⟩) (
    cond (Nat.beq i 7) (⟨22,get 22 0x240720480c0308005908230cb49c09534128240140ca44030906008cd00009100066208180000088010900053000ae000671008a04020800001500005a8000500000b0000080002000008800000000000000200000000000000004000000000000000100000c8000120000081000000004000000000000000200000000000ab280881f8ea2a8028a20202100aa14088004420001009000a602000000000400200000800000800208000a08000200400000b740095d08280c01000044808122000040008a5502e000008000200110881440afa80840f0cc728020c20006011a2004dc4024200090098a03602400000080000100040800100804000000209000004000010924008190820048000000000812200040000860400c4200100000000208000c00000000000000000801000000000010020040000000500000000000000004000010000040000000000000001000008010000000000100000000⟩) (
    empty))) (
  empty)))))
def popt (k i : Nat) : Nat :=
  cond (Nat.beq k 4) (
    cond (Nat.beq i 11) (0x21b27682a005) (
    cond (Nat.beq i 10) (0x174c6539558a0311086008) (
    cond (Nat.beq i 9) (0x2665087b46b87f5822e0131c3028aed951226d09808b1a22ac12d310272dee48592532d43ba01b) (
    0)))) (
  cond (Nat.beq k 5) (
    cond (Nat.beq i 11) (0x112002) (
    cond (Nat.beq i 10) (0x114da8040c09686046009) (
    cond (Nat.beq i 9) (0x411a445c5f260ef1f02d5dc5d5503200830868bb5806936cbc196015) (
    cond (Nat.beq i 8) (0x342c2fafc4456012fd4062da98f24068c306880e3c889606cb12fc8a163f699dc333f1d9efd0da00b8a0e7e9adf4b0c9dc64be95bc8c202640f4dc4d65cdc79fda3c607d1059e0fd8ccc9e27c7204938b001d86808bd90603a) (
    0))))) (
  cond (Nat.beq k 6) (
    cond (Nat.beq i 7) (0x8392d2d9d0734e5299b48499a6e140c74ec654c1361de779ad321d44f30128345371ec8b4d07a1f9239d52299c7633273996618512e33c85328cb3390c2025e37c9e4c4c60480404c2a008b70f828980090c5023fc6208cbe4380f016482b4c831429044002e4340d4203340d3a906020860c00e298bc0301b0ac1e1d07c1e42700c3a0ba70340b52c80109814084e511c39138321b42f0b0152ee5a040633cc073a4b84503b3f8bd096493ca4d0281f3f01a0901d0183c0dc1c10c7212c6e234ed294182a8f9120363e09f2ac4028c332906625c412446b260192a4e70b40b2a3253ecf425492258e81b0701100be) (
    cond (Nat.beq i 11) (0x12001) (
    cond (Nat.beq i 10) (0x23040aa004) (
    cond (Nat.beq i 9) (0x8421087a04018145e894b16c6a021402600f) (
    cond (Nat.beq i 8) (0x30204884c9121a224472b910640d10808672421df01442a60880c2fd4f39083abb5da488120525343fa01e) (
    0)))))) (
  cond (Nat.beq k 7) (
    cond (Nat.beq i 7) (0x8792f9984a3916b58ec4a468d1624c29b4d66480e8f99c7823a3d3e56292782c3f2f33462ca0b9f1c0a13d1ee54056f134e29c09001b9251e28196350cb89ae4b050e82609289bc4e9d34090428b0a2882210068c0ce1e27a1418597912656d456ba95c42208c9608e683b0e099721701c230d990062948ab0881a1705512624388110773907d14e36d0a9b2075ab455f2e159a416546ea1126651149cea744320c5eb270ad04c9a2303c309b2dbc06e8c0e0f54cab552a410451da0804331c10c0ac) (
    cond (Nat.beq i 6) ((Nat.add (Nat.add
        0xec1506252a4a31c48a0491797e22d9dd33481386c2c7152d32b1b663014cfb4a11f0594852a14048925b7605b15089f1208990c2000ad48eb3978c0e522d99ee4f8231cfb70838cf143a580e803930d22a2d0b4701929eec6027549180a5e7e11f45478982558a3e284dbd0000c8583db813ca4c0f3825068a98e0d052f41cd1202f26c198a11af336e2debe939c8a28fa1cf07629091849b73250870ef88876e6a21b18f18d3cbca34a9bc269d80d6454961f676e1a5859c31f2f64e69b310055628bde9fc3507325f144e0c0d94a23ce84e51f537ab78c30914c89f992af548c4e4aa31513c1c8140ce0451ec6612621840c451d21061de5612f4cc2717c97f5ae87e509ea492f3c1a87f2e61e8da91a8009b1d199d4828ac7413d924ef8770b3124221e0b8a6d21093493e6c62a4cd08d00f211a49f15d80b217cc72de7fd3939889aaad54a9d1b0e94423f563c7eab21c62fc0e8ca01710229c859d4500900619530d007ca746d3710d9b7c0f0967008486050cf609723415428e3fbe53b42140f5b2d1d45d7bbdd2d6b0d9cd2433e92c79a8d9122fcc421715034b0a50a0be5255ea112ca654fe82065b290ea92904d8544e951982a0474d06acb32c2c4 (Nat.shiftLeft
        0x53fc5483713a15b008d50133d0aa8ac8a60022d4c29d70c67445b8ff7748ecb52440f29341e11c24a9b4842a31a07ee0c23128052c4702d8fc1d8012923cc194c703e006aa1ef8f52ec16d161e03b258c9baef19e04a49a0f0e2a3d3a064426c992a0a06fa1d4cc86a000a70910bb3da5eca60d9158561b60614d49dd13b7f01608e9a2991ce7390a86f3469ac6305468e24e159134901e29d14438419c4c0fb46e7c027a9f04e98d5621e306850158142b494cee82e40437cb91f3136068d394d174b00b407e020058558ae3581f6022d14603a9872e23e43119ba9648513dcd16944b11a4894f192ca86e8e4836bb85e8d30223352891b5d11dd8f840330320a299013444419a56508c904390f3769482d2738ec71c9a30625a6581c0211d82d22e0ca4ce054b6c6b432f2ddfb1318277857c1571c81d21818215084cb9c9a2a0dcd8a214407702f0fa20a0fd3c43a36c16475cf05aa208ad92064eabe03cb36b613098a0a0f8251f199c58e9a09085c91f0e4a1e353016b224d5a4dc218d207001e80538cc6089868c08f01ab6ac659573dee3522b9003a0725c8360da6e64f9a26d6384e9ac40a055895a2e86e3c47104a11f12c86907232a887b89749c4 3584)) (Nat.shiftLeft
        0x24104160be12625c008460ae05816c3c84484708ccc406af60a2820a386c3a09f6763a254b3812a8fd6982c4d484146c634292ad6a1184458991c6ed0d019e4ae5dcb82dc356bf548a3e1bc114bec5 7168))) (
    cond (Nat.beq i 10) (0x2a001) (
    cond (Nat.beq i 9) (0x101524a004) (
    cond (Nat.beq i 8) (0xe438cd7b58e4605d675dd6b8bd4b55e198fd530d490e5d42013) (
    0)))))) (
  cond (Nat.beq k 8) (
    cond (Nat.beq i 6) (0xacfe1941314838789474ccbd2420c8500435c85908e4641a2968dc90b4b934a5801651509ddd21a070d5a5111cb08958a84e44d05c84c6550e4c8ec86a48e0440848a129799e0c1d189a9831d1452cda040d00c1607cedf98a2481717c05d) (
    cond (Nat.beq i 5) (0xac3844f3e914c5080ba98e92ec57a334d0c1b34d16f51a016d70603e4de956d40194bc106c4da48999d30c7800973d8b4e98d5b10f540faea82e48b97454045e9d06a487340944a50188dbad1a785c0a62ae42802824f97c050f3334038793f2c4cec45aa24154c21130e159653215c558dda9a8e5171902d2d04d8e3cea1d8d8447f834e468241f0843031611d65e4618332ba07378498e0878a46966b91ab541521ea841d5a5786d1a4383b81e6c03d33a9332289117cac40950e452160946f574e030d8581f83ddb685b102874e4eb183a32b5a6ddf692524e065306d95666a440ac3419450bc9c963181956591cd852aaa389344c14710e0a056464d43ca8100b4fab42e1250ca61492d205723dcc503342d880f6) (
    cond (Nat.beq i 9) (0xe001) (
    cond (Nat.beq i 8) (0x39c9c6b65ba46006) (
    cond (Nat.beq i 7) (0x1ed154636540c79d2963d936392206661615ea7ec282825e7a2447e99445c0659c26130ad7e201e) (
    0)))))) (
  0)))))
namespace Hints

def here : Array (Array (Nat × Nat × Nat)) :=
  (Array.range 10).map fun n =>
    (Array.range (cnt (12-n))).map (fun j => (skip n j, span n j, place n j))
def sideL (n : Nat) (x y : Nat → Nat) (j : Nat) :=
  let (a,b,c) := (here[n]?.getD #[])[j]?.getD (0,0,0)
  red b fun i => Nat.land (x (a+i)) (y (c+i))
def sideR (n m : Nat) (x y : Nat → Nat) (j : Nat) :=
  let t := here[n]?.getD #[]
  let e := cnt n
  let a := if j < e then 0 else e
  red (cnt (m+1)) fun i =>
    let (u,_,p) := t[i]?.getD (0,0,0)
    if u == a then Nat.land (x i) (y (p+(j-a))) else 0
def hpool (n m : Nat) (leftside : Bool) (y x : Vec) : Vec :=
  if x.n == 0 || y.n == 0 then empty else
  let k := n+m
  let r := x.n*y.n
  let mul := Nat.div (mask r) (mask y.n)
  let f := logb x.n
  let h := fix ((if leftside then n else m)+1) ⟨r,fun j =>
    let t := x.f j
    if t == 0 then 0 else if t == 1 then mask y.n else blow f y.n t⟩
  let a := fix k ⟨r,fun j => Nat.mul (y.f j) mul⟩
  if leftside then fix (m+1) ⟨r,fun j => if j == 0 then 0 else sideL n h.f a.f j⟩
  else fix (n+1) ⟨r,fun j => if j == 0 then 0 else sideR n m h.f a.f j⟩

def edgeA := (Array.range 11).map fun b =>
  (Array.range (cnt (b+1))).map (closeId b)
def hstage (y : Library) (k i : Nat) : Vec :=
  let s := y k i
  if s.n == 0 then empty else
  let v := spinX (k+2) s
  let ids := edgeA[k+2]?.getD #[]
  let p := ycode k i
  let n := s.n
  let d := low 6 p
  let a := (Array.range d).map fun j => (k+2 - get 4 (p >>> 56) j)%(k+2)
  let t := fix (k+2) ⟨n*d, fun w =>
    let z := v.f w
    stack n d fun j => get n z (a[j]?.getD 0)⟩
  fix (k+3) ⟨n*d,fun w =>
    let j := ids[w]?.getD 0
    if j == 0 then 0 else t.f j⟩

def hgroup (y : Library) (v : Vec) (k i p : Nat) : Vec :=
  let d := get 10 (ycode k i >>> 6) p
  let n := (y k i).n
  if d == 0 || n == 0 then empty else
  let w := low 4 d * n
  fix (k+3) ⟨w,fun j => low w (v.f j >>> (n*(d >>> 4)))⟩

def hjoin (s f y z : Library) (k i a j : Nat) :=
  let b := a+k
  let d := i+j+1
  if d ≥ b+2 || (a == 0 && j != 0) then empty else
  let x := f a j
  if a > 0 && x.n == 0 then empty else
  let v := hgroup y (z b d) b d (min a k)
  if v.n == 0 then empty else
  let l := if a ≤ k then
      let u := if a == 0 then v else hpool (a+1) (k+2) true v x
      hpool 2 (k+1) true u (s 1 0)
    else empty
  let r := if k ≤ a then hpool (k+1) (a+2) false v (cross 2 (a+1) (s 1 0) x) else empty
  cat l r

def hquery (s f y z q : Library) (k i : Nat) :=
  let u := if k ≤ i && 2 ≤ k then
      let v := y (k-1) (i+1)
      (⟨v.n,fun j =>
         let r := closeId (k+1) j
         if r == 0 then 0 else v.f r⟩ : Vec)
    else empty
  let a := mix (9-k) fun l => mix (17-(k+i+l)) (hjoin s f y z k i l)
  let b := mix (8-k) fun h =>
    let l := h+1
    mix (18-(k+i+l)) fun j => hpool (l+1) (k+1) true (q (k+l) (i+j)) (s l j)
  fix (k+2) (cat (cat u a) b)

def hneed (f q : Library) (k i : Nat) :=
  fix (k+2) (cat (q k i) (mix (8-k) fun h =>
    let l := h+1
    mix (18-(k+i+l)) fun j => hpool (k+1) (l+1) false (q (k+l) (i+j)) (f l j)))

def spinning (b : Nat) (v : Vec) (m t : Nat) : Vec :=
  let w := logb (v.n*2*b)
  let slots := (Array.range m).map fun i => get w t i
  let n := cnt b
  let l := turn n v
  let g := turn m ⟨n, fun j => l[(slots[j]?.getD 0)%v.n]?.getD 0⟩
  let masks := (Array.range (2*b)).map fun u =>
    red m fun i => if (slots[i]?.getD 0)/v.n == u then pow i else 0
  let table := leftA[b]?.getD #[]
  fix b ⟨m, fun i => Id.run do
    let mut r := i
    let mut x := 0
    for j in [:b] do
      let h := opposite b r
      x := x ||| ((g[r]?.getD 0) &&& (masks[2*j]?.getD 0))
      x := x ||| ((g[h]?.getD 0) &&& (masks[2*j+1]?.getD 0))
      r := table[r]?.getD 0
    return x⟩

def roundH (s f : Library) (lo : Nat) := Id.run do
  let mut y := initF
  let mut z := initF
  let mut q := initF
  let mut w := initF
  for d in [:18-lo] do
    for a in [1:9] do
      let i := 17-d-a
      let h := hquery s f (findV y) (findV z) (findV q) a i
      q := putV q a i h
      let t := hneed f (findV q) a i
      w := putV w a i t
      let c := popt a i
      let v := if c == 0 then fix (a+2) (r0 a i)
        else
          (if get 1 c 13 == 0 then selectV else spinning)
            (a+2) t (low 13 c) (Nat.shiftRight c 14)
      y := putV y a i v
      if i < a+2 then z := putV z a i (hstage (findV y) a i)
  return (y,z,q,w)

def grouped (f : Field) : List (List Pair) :=
  (List.range 9).map fun k => (List.range (18-k)).map fun i => packer (k+1) (findV f k i)

def packTables (lo hi opts : Nat) :=
  let (s,f) := lowF hi
  let (y,z,q,w) := roundH (findV s) (findV f) lo
  (packaged s hi,packaged f 10,packaged y 17,
    packaged q 17, packaged (if opts % 2 == 1 then w else initF) 17,
    grouped (if 2 ≤ opts then z else initF))

end Hints

set_option maxHeartbeats 1000000000 in
def hp := eval% Hints.packTables 10 11 3
def smallGet (h n x : Nat) : Nat → Nat :=
  cond (Nat.ble (Nat.mul (pow h) n) 600000) (get n x) (halve h n x h)
def bookV (p : Packed) (k i : Nat) : Vec :=
  let a := getP p k i
  let h := logb (cnt (Nat.add k 2))
  ⟨a.1,smallGet h a.1 a.2⟩
def books (p : Packed) (k i : Nat) : Vec := app (fun a => app (bookV p a) i) k
def stages (k i : Nat) := app (fun a => app (fun b =>
  let v := getP hp.2.2.2.2.2 a b
  let h := logb (cnt (Nat.add a 3))
  (⟨v.1,smallGet h v.1 v.2⟩ : Vec)) i) k

instance atlas : Tables where
  sx := books hp.1
  fx := books hp.2.1
  sy := books hp.2.2.1
  qdata := getP hp.2.2.2.1
  nd := books hp.2.2.2.2.1
  trk := stages
  xmask := xcode
  ypack := ycode

/-! Decode sparse rows.  Each row stores a list of state indices.
`guarded` verifies their bounds and `look` checks intersections with
the rows obtained from every permitted fork. -/
def unpackZ (w n z : Nat) : Nat × Nat := Id.run do
  let mut x := z
  let mut r := 0
  let mut pos := 0
  let mut idx := 0
  for i in [:n] do
    let m := low 6 x
    x := x >>> 6
    let mut p := 0
    for _ in [:m] do
      let (a,b,c) :=
        if x%2 == 0 then (1,1,0)
        else if x%4 == 1 then (2,3,2)
        else if x%8 == 3 then (3,5,10)
        else if x%16 == 7 then (4,7,42)
        else (4,10,170)
      let j := p + c + low b (x >>> a)
      r := r ||| (j <<< (w*pos))
      p := j+1
      pos := pos+1
      x := x >>> (a+b)
    idx := idx ||| (pos <<< (14*(i+1)))
  return (idx,r)
def zt66 := eval% unpackZ 9 155 (Nat.add (Nat.add (Nat.add
    0x981bab1235874d380c05b997279a84753a9a7733c6e80f51b5126dc4a25e8dab88c75802e8846dde4e8846b72744ac6ba705605a9dcadb3685e5a66cda17912eaa432902ee36460d82788c4e48e91603054e912510e192903162ba8358c1cbb0630216176d60c748212b1b085b27081c157803a478da29da15c859191e5a15536b59175018c52f5bb8aeb1a81a398c6ba509da50b66964db18c5ccd2e1944baa1751ad1ced1d4488664a3cb4bba835a671a0db58d692236318d635d34bf70b58268610c4216b04d0c23dd200d2096b124871a11f6a5d8d083aed6960b44d4385a5adb94b0b4b5b725dd406e41c683679806348c43318c26ea8122044915df2b710b4439074c070e2403c6035a6fb00fbaa761091a47695aea77d6b4ad758b12e91f72b622143ab8ad88848ca99d3229227563871b5212b5334c2eea15a0713532b440a589c975c871d20a66102902102b1c9b04e4d9f74c2d25c81a8738d25432271e720625d3eb43b133cf9650d929de594364a65d428df533992aca364664ab28d9374b2908c49f732419a6648ae8a52c52e048e393024107083a60497092607595ec221740a9791a10b3881c6844af56809847ce05cd841308c83091885d2 (Nat.shiftLeft
    0x508074d8d2ca10859273b530a978610382a58d7506ceaa70240dbdc581206dec6316eb0de48d43a48e6323ca64e429ab69674da46514b91420e540281db3b0231d73b02a9c809a67607a10841c1eea001d483e8127aa174a984add234d219841d6c1303503386753ce985e56e391239c2c4ea2637d6c4366d6114ea817504a668edd3a8dbc671d01a45dc2b1917cc281859015eea8dc4ec1a12cf100e7b0b681c40394d27649d8495a5a14ce1698d1c5b58a531a31320ea59ab658fda2d253bcf6b32d7a2dd4823eaa781ce1e91438646451aea009d41b3954dab6c65536ad9d7446c00c115e2739bc658348e9dd004eb6e009c3dc013883a9442e6ce1801b89f43003732e916b26289a5706f9299a42e4e314cba658a01c140a8748110e90355d32c409c52a8e1938e9844da0c7500489a44aedfb2b9a18a4bb4b48c7554db384ad029286bc612c6125081712eb159871b9a182b9ad63710305710f3ac074000f02de24696e7d1226d4e55baf1c806771031ce983100f2c0d306a11c93ac96d83154e29e216742760d3308468a7580c54a91f387580a5a50ced331aea4248c56e5135708624b104e460e7560e394ae0975aa61825d42a71d400ed28195adbbc 3584)) (Nat.shiftLeft
    0x659664dc76980a89ca386738235092069211b1c90a9d703b9d7a807582d68010b5fbd56d6cdcdab6967502b5c1e9982748584252329178d59c74c2cbb852c4e5a169614b1396b62ee9f5ae710ba8e74b136d87561b63331ae99778f688479738962d108f2d2cea3d76adc16503136a42b002365031318ead58f79930cb611ce1ab12f27115a417909468b5c0f6c207dc8593c84d3a9133034eec609ca876212b1ba80974eb58d7a77520e146da501ba52cb9631d429de626dd6e250b583089e6250b569d75b2d8e9b2809c10e40d728328b4c010cb56977af50fa440b4ae31d3230326f05c43d038b4912c43d8a874d0ca568f50a01c3030e6a1436ce3ab12c63a2d72eb88989975c44c83a89481074a5200614997cb543a2d6993530e10b94e938842e53c9d74ebb269abc7ad309e63d69a0318ea85703af0506c8c05e820d83648eb8d6a4a25c3e64d2513572692892eeaa171a4410a2601da5086e8d6a049b0655c2a58870a96e9d183b63dc6911a48d6c3169176b6118eb0d9d659cb25b5aedc4aa6936c6ba426044e39c89944e279ca2714ce35bda64d038a7793c634cdb278c6998c7501b1a16adcae8c6ad95d18d3ae811638be942b753322f17344b8 7168)) (Nat.shiftLeft (Nat.add
    0xfaf28858503a619211738e1dcc927434ecd60c16d974692b433917ecf7deadd6d2ced693b520c16e1b4ce831c9891f5b5ac8b91645d6e209a0d60618848395290a473a5211aedd2aed8d95ad9328195919483870c216b0e9a99486719348f7cb6b4c5829e2ccd08b2603017cbaac39873c9746286246b7878636522e975a967a9729119452b9631595d30b18230a85d5e34b26e1091c01c6236113091a52d60631d500d403ed8dc393cb585a567de2769456c4a52ee046ca133893b770cca551216393284a8c24decc2542dca31d421ad5ba54c4e22061616b1ba6b18ea0074404e54735309db9d5ebf5a201718bc993b0c66fae3d63dd4e4d204d4395a580e19d081b4a55e3a711a14907681912b885a4ea5ec2b3aea847516e51f46bd54e211d748269419b54bd40d8e3b6c4ae58c631d253854e4412cf25ac07147073a85a8072a5b0656153ab289b4cc03a1e9a492a5950dcea5ab5968c28cac8749ae1e0c8201e0813b20dd917458eec6a4dc31d84aac8c305b423675539aec6c229c09d818170946d2d66e945a411cd03232aec6c62676f6369635d3ac18da374f608b782d5825713ae9809491e36840bb87725c0ce94248c6a5c11c86b6d0e188792e9 (Nat.shiftLeft
    0x130205edb50ee13bb332eb5ce2b272a99036388d8644318e241d4532694cda90ee53998870ae745204690ba2ca12b9ae10ae56568694190d6b85c584ec8d318b83b20e8d258106ed30ca763631e66948b887518c2c2c8c249c247d03a2c6863460665d34942d82c1c03940c309fdcd3ce883752a158f92864ea160792864ea1b7542148da6790259c0b5b7308c8bbb20ea0d8d730ba95748dc6b5638e64d213ce9d1d819f6c08984702a6d330ce506e915a7212eed13e95db689c44aa574c8da3464e568180402bb4ad2b9d32c6dda5281b42ecda5286ad0b48e94410e071650a659448272858ee93d881e213b0e585b1223d0e58463a8348899db90136f5898009b4fbab559cd2944e91b08dc54c2c8e0b474c35d58e1008a72320091c5a074c80c69543e76cecb1c8a7873a086508d1210c3a1c42218a7219ba85681c294926b60614a44333969774c8c55a5671ce348986669c90382eeb248c15ba4287749d485e3331ae9240d261c6b0c14a768611e43055eeab5ac7497607693a9c30289d0a89a4099b47b972a605d25b3ec61d2234c18386b4d3d1f46cac8d22070a666569ab18e9db0ac8ef33382 3584)) 10752))
def zt75 := eval% unpackZ 10 359 (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
    0xcf2cc38524dc480788416f7a6db593a709030f0ba8d68ff751a4735b372bd46e377c2b944c928651324f3729420e51324c47083944c921cfbe0dd25bb022696853e044d8ba76c089a56cad745ca76daaee27ce21610bfe216b1d371c42dce21694ee9f3434d9760b982152313006cb92b96104fd6caf8db41c2cacebb980bef063acce82cf2999553863acce0038a9da1072ebb614086625931c332b3899908ed675f2a609e423d4acebe74bbe1448062c4804ac02257805dc2fb81adf6bbd7653a96d96744ef34e108db186741bc4eb9d13cb2fbbc54eb0ae48ae6a1a7a4a368e1c1336d22995833fbe45c0ee02c360770178b997439fb9d3accc3b83df7c4859954c34d218791eb1aee6059c8f58d773000fdc4a5ae62676091881fd00c5ee26562dcc80642c7132b4fb77c07b8087e01030081831c7302bdc08077026726007be01c88059f01750c6e4410c201d4313950ccef000af8025e05b3ae13674012f0337383b8d3bc97259c31886c67595d8b6007fddcd67735fd722e0b7878e88511d5c4153c2ef44b11d5c43387ae060523e3b0f08178da750309a147d42ecbd42c94ea164a9d369d48edbbcd8ab0eda10a7c6b0ae7acc6b3b9ada3d1cd761d9 (Nat.shiftLeft
    0xdd92ddd19e78850caf25caefc35fbe70e1a35957808c690605dc2f3c1a5e0dcf1106123231cf064e262783a6660796660619c0c4eda9e6ee2c8bd577d266c7d499087dadcb6ebe4499685246dcce24c4ee091219ce02890348583d6d2e944e912e51b02e89d03f177a2533293b5bc5c9f72cac4c2b5a3dcb46929571380ef6ca2533946d21013e83495a5cdddeeec0da4351eb61db103c003020265cd5f6c0030085cb016bdd0aea4347343d51ac73f30cc6841cadf6158572308397de2cb4ec2452d0b8cda41ff691ed9078a4ee33696b48db5641cec2e38761e282868c2c24a9123185478d23168b5ea75c0c258017c6774385681c64a07070ad038c8102a2efba6dc0a36d605e2fdeb0db0ae6d8a55c43852a30b16929023f2472d2e58673107c133224c8bdcb38266449917b807efc6ae0b90bac1867f51bbc17217514f5e322f2721601fb8143310c40f84dc38522b33b8c8c6ee148acceeaee85fb13032f12163073cc331cc485a563a74c33c0ed9532358d0efa11ce9261dd67923909d23750ae16237ba664c0b586cc217fc07021530d9856fccbb810a986cef3b90687da3697424f1b69758bf9c6eb9c42ed3b4bb79dc80c06d4380c06df6e51ee58 3584)) (Nat.shiftLeft
    0x1ddb421705b5a872b6f9df77223627108e54630d720670b9be887f529d806a031837fbf352f5e3ba694b497718e2c334606460b729daeabc7de46efcde6ad91bdd641e5b1ef187a4f0157816c1dbd12ce05b05bc84585143df2971b814a9331b0854de7029538ddd13eb803c840a7c8030ba6f00616513018ca6e0c658780a1ab5b9847bb9e4a1aed740e175839b02e81f21ac1cdf176a085837384f58dc260da5d4ee6d4bab60db41cc3861ee25a57e601cf4f01fd91b5d64cac0af01fd91b5d46c8cac1beceee5b975ace61afa9d56cfbd66cd291c5a9d7a167deb59a523daf0090233b84308247134811e070ef5c31be9c70bcb1ad8a74835f009ed4ec0d5a06fe91ad33f60c39cb68599a1706bd948d7322d14c13966778389f5899970b023c260de265c10f70b34ae09c0b8e01d478fd795383b51e3f5d4d2edc4691b7b48508902d603de66103ec8738ccc277a36fba96929271b29b3b5962a59c5cb391952e8dcc06f06b736f2f749285b453f29978962d21402ba410eb9c02ba4b0ef244392cee3bc9986de35a373b03ba267512c6b46e7621d133b0f141690611c9081413861f42e5606146ed36beb5b3b4fcf02d84b98850c6ec943bfa33cf10a18 7168)) (Nat.shiftLeft (Nat.add
    0xde97a1f7cd66679c4d274bdd39ac8e4f389b7a5eec77931641009a5e410095a59b9b72080415f692426f1c63cbf318c86381e9a713898054c3168015f81de04388b8d5386c6b5f4a04fc7a0172f46c678f4a806d650307be153a8196317693b88b18007d1837231e3d1c41c1336ed30bbce1fa10d46e336b391b5cdf5b5ed5b984f37d6d7b56845eed1073c11d41b818faf06318f72ae2584338769c3027f746adc3750944897ee7d1ba8b71ba85290eee7d1b9a65ea1289f6f149036b1d13307fd8dd3d96b1d13368dc6234ce9036b1d133b0f075c986c2513f2a68a906e548189a50dbdb008b584a781960556ccea00d16bc562c2598034abe2f4940b41b63ca27ac7a4609fae21687e71621f8da9dda217b535a593694ae076d576f5e62a4b6976942cf8976db2a59503f72c6fb61da8644b14756d9ca6254c3528adee9451f00d41a009eb2c7a804ec130bcc1eb96f78000e04a0e365770cbd722470b330b32eea169d34e0799dec95bdc6a761ff824a74c8408e6476e0929d32102399038f940a142e1330a3c4e194275ccc896e919850cd99850873f0443575289841b0fbc4eb06681c2c4c20df181f4ed03d4a4657c9dffb92065aada413f85b5a6789 (Nat.shiftLeft
    0x1c2114f21b60dcda37b6108a790db06e652be2efab710fbb80172d81b44e3b80e07696c0da361d87feec1821456f1bab18072c583694a9aa9e74850ced0ee14fc781297ae0179da6aca37065ee96919da40e4328dc162e9b2ee21f4bd1b0d58985d366c40cf04e156c46d83d5a54b50fad9fe3c298b1850c296885e5ae185947430d0df3291ab0859170a186cfb78803958902af00cc4ac750f019a42ad88f1db6c3b900717062e78685bce16b1fa31f2c61c85a07e8c7c8733b8b9ec84256944e869121da4eb095a66e3b4921c227dc030d4a953e61278ad897f651b16bc03c8963325655813fbedc30cc0ef58b438dae3677363651378e5e9da46b1b030641efbbf361ff85084eb45ad1d4b5a39be3aa13ac18ac2f7c30dd66c56db00700650e3dacad93d5cd8d65655cf5791dc0c42ca85c094ac13b1e48942c0cd6504bca69e356142e1c2e123822dac4243773e8571ef09e23710831fa11ea276dc2bd7ada86879c460df1bc0067c460dc07b8982efd3c011df93a86281c8807e6637d93b31b0a1857cc3644cc8384ce216773775df6952ce08ea7d8dc015e5a8c708f1398972d62d9c22f74480f700f017d1f209994ae107210f201b1708397dde2b04e 3584)) 10752)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add
    0xa1967732a509005e2567605fc2275709858445fb6db134e4616102f6d899a7230b0f1760b3c0378ce84950ce4e536f7751a43b95ebd0654f777009543391113fc1b34b1dc8a433910b90f1f8ee2980793b0a5d44c20ef8190352ba0e9a8984a59035130d57a8986c3cc46460f7c30e67ab9cf3662d917ab777759825851af5c775bb716daa561078d966d0c53d196e31bc891ad3518e36a7e9dd34e107107094ccb945386b7076f7dc8b850fdb2148471c2e30a2de481a4e39c213a0e049610dbf09d96c5306d639d027c12c00d4c03aae09615601851ef81669d2906ceeed925730b3c533b4210af646912e875023de09039e246f016407bf1989c3c8de1a1882df862e2a60056b22c8c48c5027f66e65f6cdbec199047de6816b88609dddd429fbb6967ea6232d1a421dda59c0c48bd977caeda4aca2d867f74fb30ee62dbddd3b5661dcc5bd8ee21901b3c810afc0b323b780dde4216d16c4efb9a1de30cac6e3bb58929276b2a66b84755384edbb48ec659adcdb1beba0304e26102dbb8f345384252e58d7bb1b813c484cf7c2c1070738b7150b1e1dedad0e331ddd4c03030f7f2b9caf25f36b4ce047f54ac538d95939c4c7bc4275b012d36153e322fc (Nat.shiftLeft
    0x65835131b64e07405ec3c152eea92d42b442f94eec24e265c95be729b5f424f5ce4adf8f104b14039170b485edb91d2122e90906c5d21fbce52114da50afe01a76b6962186bf749cd6ba588717748530c1710f83ba2428c4805d470e1f7801979c1b806063ec0dd18992dcb69c6c14e9685e6e0b804e452ccc09443f276e2380c20ea15b3b582df2ba81752f0a7032c9807080fed89916312c22f22d2adbce456c8b422dbce0dd2ee81cda4ae5cac4a56dbb4b59a76baae4792865cad6ede6dda50bbc46118d80611b030ebc4bc71b2304fa5989ac56b8d9589e4d0ef806d696ce2265077cb98ad030954b84abc5cc54836552e12af59e298c2d285247e639ed2e31d576b4b26c6ea17470a738bb7518b0812c16162e50f97730d70c2ca59c0bb984a5c3c84a59f63c394b0d50cb1895097c6e9ee8658d6a1705c9a43a19631121c0f131b17bce1712807ca1c9f9c68ee02ea574f215fce25caee15e52c02a952c330d3c7b8c700abf72719c2dafbbb8b5cdb836bdca518e8781c0c63918d94b184f50cbc5039b64438569644cc20f0b2231ccceb910ad0c8e57226765da26a74c81b18bb42ea78ed918794be7db0205cbbf177800211338410f730b1a057095 3584)) (Nat.shiftLeft
    0x5691cad3bac74a3786303099cb7c1c4e2302ed1548d8118d918d7db9b30c16e0615da2771b3ee04712fc02dd02eb661c0ff2b4216865606d2819b7bb021408721db585a5030e3e00ec4c2b676586302bfec171712d9967c3c905c5d95b42e67783ee0c45f02cae9c9ad8075cba8a60599cb935b10f0ca9a1df38ce86432f4a761cfd0681c2a65e94ec30658340e190c6ca776de1ec49c17f232a242e5c5bb81e4ab4a8d28df680f5d0ef04addc5234917832c6e7691f6cdac0d9395a47d1b436b0322fc5df89c705fea980392189ba963bdd200b48402a38d2d8de4e38b0ee41ee3ca60d4d9c0e73b9302f23751bb7039cee4c0bb6f0b40c5858acccc08482af2a597dbc51b08408dbee9585b9c5ac216797204bb60f7930b5a98072053960b1e0f43c0180e5eb4c2d9b72a4205cabe4a3b91952585c2cab96a65dd26cdc5650251b295bf15940946cba5e2b28128d976bbe93b04b837d4e1a9df5cd8cd2c6116e9039ed387365b4ae9b2efa40a595b54c207742ff0b1ad6c9bc18ddd89a50f2264dd2e88de74bc1d03132c0697b1a660f789c26323c4cda17093b2abef77a0abc474038f636b72f0423a58c6e5e203e8ed37ac03a2868da0efc062701c0e8bd 7168)) (Nat.shiftLeft (Nat.add
    0xee3478aae5cc521bce260fcdcdb97ae90987cb72f6da9d5033be898d0bed5a1fb84e379ac694b01fe0da21fb8262968476f0c464eec329c0b4e5c218420b7b31a8c6c6c6c9849e3644ed43858d8d93732319c8db277ddb4306f433653093d4da974e44a8751303530374e0da3d2ef54cc6e2c23a9109fc6c2246a5dcc211d66c582da9702f534bc0d6b013cef05876127212872a5814aeb1eee3ef087b2bc0061500b2f6ab79f8e0b6f6029c8c6376e460b638fbbdf31ba6342399721e6114f8cb8489e61201dc20a5ad96e8c3f74a5a5271c6895e54b2f570ca76ca14817b06c0b520f738cab1e4d4c20f9899f2251ae5a4d4e1ac44f5304ed2d93e82645e21827613e796854d20429f8a0c6c5b8a1e53b032d42d3b030d1db56daed33b23ce4ec6cad761df934b5d582fe260092ae13acb71300495647512bdc530cc2eaa46c9b073e209c92b2388c71b131bbb884692b5b1a3f5787ac9b568dd6eb3c6254b2e19969dc6ca9232b40c438d76bb2ee35304b469238222fc06104e5dd247040bc06102e177491c1003e04b038aeaca96540ee756c46fa7686061faed6960cf917683769b14229e318eea796837ab4d1c1c9a463a50ea6759d8ecbb450ac70b9a (Nat.shiftLeft
    0x81057e8daf0ca3609c4bb66ca938c33ddddac30f44c4333e83de0611c20fd0ac29030adef2ddb5ce07c1dc2ada1b44a189871e0616c676a35da250c4e8ecb5ac654f3a50ffbc31645c2c83819b730f16c5eac0bbe789c6444d8e4c3c766d9922a522763731f253ef56ac7aa3703cb44b85cdf9d46d770b28efd999cd95c1919a0c722f500e65f25725cafd712b9100ed2da9f46ea8d71b9b2de714f5eb44c4b9374b2f9b40da36907bdba9913d3320d796292ad4e18d769472c523613464473b413f852d03c8dd440fa38898f78a19c37516ea7098f77b1baea76f25239282079126f50862b80926e442110fd9bb4f1e53d4b0bbb19da061e793a95329e26771ea7739da5b34ea601610108cac162872b5b1867eee5612bc1a01e02dd8e610a9a5948c245e713ca650c9948b857a36c4a5dc3ef76035635843c610f81941086ec83869ea061526983dc077e0c34b682656247be9eb7087c48f624a636867696ec31e7786897a380c6853465c71b2adfb4c559c9d25581645f03bf94b1ba805846b481678991a661ea057923496769c05f7a2c652386e54c2944ef2b9239595a49b95c89e2b01fdaeb6e42ca021ff44ca8f665d4cb9755b0a887132ee7976dde2 3584)) 10752)) 17920)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add
    0x3c4ce4f24c702c6c66a9fb01dee8dd59723796b2841f5af19b783cb5972dcfdc35f0fd3b3b60524698840b8995d9a5e7225b191eb72a40ca1714e3e5841df0b54e2833b2d5560d4a42132e29d6ca26343b97438042577bb361970e42c0cfb38308d81840fb22f6616b0a6a460370c4bf6f0c9d15238072ed74a62f8ebd839bedda52d6514e5839bee7770ad1850a54eed296d7e1e3ce0167aae0089ec06305212e44385af8b95b5e42fa45ca0d78328178944e4c1cf772b6740c685ccdc25a728d8c639cd854c0b09473771c0bf79a55328d72b374ee175bb8dc0c212bab6b2c986ad4eec95d604e02550dc24875824d871e1284be57b808690f136cc0ab90e7e4ed836b1eca14702ed836b1eca147d4ed937ce46e84ceb403f6b03ec26560c6eab635f2f61619c6eab7c9df4870c0848ddbbd82be54a1b770859521fb0a94334e16cdc3bb8b6769e3a918978fbd1d0756f52b685d60c4bb98570ee3661ced96840ef2b2a54c0e97684cb8194ee2c984ac0805f184b73774c1ed4bf6d3d920e65aedc0c0318e0d9a99f8bb225ea0dc6cdbcce07569433267524eb7d0b1ab4a19933a9275bb6ef9618e16169a0578060ce59ee360903db2c267b401da50eed299 (Nat.shiftLeft
    0x46d5ce0ed95885c6c295439daad88720e0f789d9cf7a89a38ec0453b4266169468e708d94a7f0b4b19d2da86d293728376c8bf412e09c371c6c6cd916adc68dc68c46cd916b1d2edbba6d843bab07d2e05dde1b5907ea9801ddd5aa667120fc9db1b12f3687113e3630b0c46c197a350e2343bfa0ff5d90efe690352e074611d43ce90b3a6efed296102c23b6ef761dc6302e15e8e2dcb95615c6ab811e8f4c8cab13be4a3e62f796db1ab8977a95730e154f153a81b4ef2d48e05d6695d622dfb89a38304cb30bcb2f3702c2e4ea1dcec0d0c22697b823c1dceecf2bbfe617762789cecad6c2caa750ac4b9986e89e98472650d612e6777c13f5eb99840b8993728c72a41afb8f16585b8cc0c9969b5b20c6f6c09f0ee49856869c36b630fce4cc34e1b5b99dcaa52064449774f770ccacedabc7cc332b3b33132efbdda0849bd88ea0302243b8070937b258dd38474b277e83be04216d70e116142d5c087ad63811b0219302e631ccb916e699d4e32fdf40dab87ab8b7e809c3c746262de220270ed9c5d9e3e87709be02e2719c5a553d40c2c8f25438b4f9a7d3b01615fd8afe160c0c0f406e52c11ebb09543ec1e9875094b797902b8061075a30ed9c0c6 3584)) (Nat.shiftLeft
    0x410e53aed658768271c2c88dcf03c05847ee5a57e801e5b5712493695ee3bc91a50473fc8470bf67dc0ac8e7ac0c031f6539a80726e71d4cb5667662621ea365dc6c33f46c6b9c7f35b1b6b1aedf6236696d094cf211c2169146ea642fca72842528f11b937409585f50e0bad86b455fec0e23e60bb52514e50a277ee2652ba56c9c2759a5f3a95722e89eae1e13eb4a75c8c4eb56d2af778ed2f61ca68c3da3a320e13fb4491c176d4b256c6c2c8c6b9d685dd774a503bb0a913fc4dee254b43ba59676c5ee254c500e34ec17f79b4cdc1394bb87722c7d6ad8861573858187068d9439f740842ae508431f02112f2601332c4e394085a50e7dc08cf733ea75bc87344c3ba99f434f174a6d130e635833a15fc4366627096847090ffe275c2e4d6eb932e275c2cad4d2fb6877d4ee8579a1a7d2f05cdb1bcd84ea65fa0b7d43cdb0c4639472dd716cec93eb728073316f13f18b79cac46960de1815c0c2c26dea5fb4b24ceb87bfb7069cafdb449c5fcf32700852c178a31e28d0294a3e7b6413205c46e1078a450eb1fa46d36c26651fd782ed49877d79d31b360dd5780c4d2d6c2d791bd4ed65413021f74a76a766f9d0e8858660423858b1d23f589962f2 7168)) (Nat.shiftLeft (Nat.add
    0xddf43e7039e0828f97252d5a4c977043dbb38f422c06c4e132322d73c4bbfaced644eb622c0d4cbbde78dea0c78b5b560da5e1b44c18e25f296867b0ee644b8c398756ec601deb8657830f4dcf9630840b62a265aab6ad81907ad7729574308c7085728c7cad8c7017d923a8170ae05c8ebb615ecfcd8bd48ba0796de38dd44c23967965538a9e33c715ede40b3ef047588594ae8a99ccc0bf70cca916f8716905876d5ba9c49bc57c313223023c5ae75b2aea696f1c6d6b1a4207542260d698995d93cd71bbee3701e64bb80d972deb837d0ee8c8c23dd8c3396723a8a788c2a9f29b3331378e96f84a05cad3c6980c21ebb53858470cf0649fb027a3ee017b4b6c7061b9bd89700e66b1c13b318c1ae39c4b04fc6fac13b4118dec1ee453378db39986cc43d7708c41386be6613b6c36c6848a51b5714b08a1d4ff1366eaa1c067645c6f4cabd4ac6c53ee8722e09d4afac07bc12fbd724813ee1c794eb964847956e549487bd490a56007bb543bc4b39188f029f6e73df64736af709c298b5764212c516bcaba34b2ddcb086ac5b5bebdd40c31bb961cbed57854c6d2d2840cac281ce84ac13fa4fc7adf2cad0853bb15861230842df09d86aba9844309d8 (Nat.shiftLeft
    0xe942cf2d5a405bb85e18409d82650091ab70b2d1848caf056ed234b565131a5b33cfa1dda04f9f666374ff3f6adac6bbc040a8cbe31db3b46c681485ab2839806407bee8878cb813e8157c0db57b4e18fa1489846af6995985df00e38004f814786009d304db801634dd8009d30415f8c6c0ea92b4ad87de4408bdea92b4adb5899508bdea92b4fb77c830924a77b650a3e80e4929dd9a43ba0385229ff774bb0205942e8c273c08165291abb0e04889d68c8d877c0a1b38ac4843cfca87c8a72a999890a2723a34b8b61dce986a64083e14efd30d4c8eb08b5c396a6458772227358df42df0bba9de226f617740f237d4ef1137b1bed97704399907693323bbd4d35b332203d420e6612ec1bf742b888615c4027f230ae249c4b38370b48c336861829ef15d4077c06f1020615c427ba95702f985209831946d053e20850eed2881e154b8428778bb7042a27e850ef16cbbad30c16c0abc9ad43d4c318c3326b50f530c632c3bc178c01300881e9b0e009c1e34d8701b8365dc88d632842e1b9962ed0aed6b8c9b44dec24776a676d6e1c0af72839070219fad6ae522ed097aca97d6372c1ef572860dc0b80176815deda520e1781ca8471e399dd7a0d5897e 3584)) 10752)) (Nat.shiftLeft (Nat.add (Nat.add
    0x00bd89805e38174874bafd7b232810b329087defdc8d21033a90e9bf7234844c6c3a9de8f6ada5da1a50c0ed3207434831c4c10cc7fbb4ced56a502818b3fd92adea502b02f509d8595bd4a007fbd240ba70bf724258e1da408ebe0b61009e0b6f6ff876b6391c02a7865287ad39655328d88756272442f6da4dbb823a8c7db6989cb51a95cebb996a36ac08e75ed2ef86784ae14833e06dab0ed0b8970368584cc091c1e79ba9dc9b881817864a696417fa995601f56e00fec13b5b194803802fc3441eccc8c1ee12744037ceea45c593f99d9130d0c1af792e1b09ab02ef2a76f8da522e71953b609ca45c49cdddf38c854a098a606147d6321cec534be9460cbed012eda99b611780591db163811c02c8ed85dc19f6c6d2d709a7ebc54c0d2a62706ad285f8d37706ad20afb451b0a9161161f600a7a771b21dac211c2c2ef6530428d87ef6a670a4a10ab9da544e14c94fc76d2cee2582ea844d2e0d3c6d73b58c8d2e831b8a772cb656271adbc06448363d7b4f50f423d448907ef509776c43df6c53c5d4e36d2e5891ecae1c6da5cb1af60608bd928ca01908e141e00606317899728150ef7dda4c98268918f9e5de4d1ea4ad0c6c3b9871347a9c3bae (Nat.shiftLeft
    0x8e1d316eb2f0564fa259b621cad89c4c285e4e0c23746260df2d603dff3b80430509d15fc932850bc4638e456ca13ce10b037dd2acb568d95ac2cf08e6dca379cb5a184736e563cb5d9760e3c440c59818d74a524dcad795c6ea297c1494231ca0ddd0800a7c76d250805681dcc0f31db0d50433aeb76ddd88f7495bdef42bf63232ef2692b7bde8d958c8cbbc9a4a57ded577c252197ca1594aade399a6c84681c66e691a7733b2eec56c0eebcf1fd790d8c2e532b89270961bec868650b94d4b86c3c1dbb694a1ab54bc42903fdb526ed29272b3aed2c9876f83b78604689068d074f103918b62bde0e38e602fb854b0c5d44c0c26f2f68c6ca39e2d751303131b896eca39f8c4c0efbbc264658b093c216446346e264658b0320b22658c5cb177ddd020166f626700b0bd39a700c36e05dcc0b950818fbc04a4d6b4157c203852a163071a134e508e72b2ef342b123c8c1a360e64dda158d9d91918642c58ec601fb9d790a9509a621ff453143936b706754c4ae54795dd0298bd48a1c23f49c71614d09ca96967482bec176044b13b8017966c836c030bbf984af604db00c0d3e12b360525618b30cfc6d47200e47376c9bd52eb3bcee39cd80440f06e57 3584)) (Nat.shiftLeft (Nat.add
    0x3958f52afa5db0ebdaf8f2245ff03899d18f870b19cd1b2e27ade236b59ea59c225e5f45391ab19d3bcf7b188908bde887aca26b1cb50e672b4eca394b76ddb09595a4616be3296ee2ed870bc63601dcc846f003916cf4d842c00e45b3dc5d629da984ec2c5ca7765c4f326f641e4ea50baa9cdbdcc63635c0e577820eccc4847010b185939ea690227df2e90227dd0ef66ad34f15c631215718c01f6bb32b8ea79b05b73628336d6b1b133e873b2a5c1d41c3e594a56f664846f73a1dc6c8c0beb708f16267611d4fa162616b13e858996753b6ec19f42761620794255252aa72b40fa1606a71295b65c3817caef3dc5b164e61dfc52b772977038b4a50e18e70b4a5659de7764d0fb05a18d1308bd8e2cdfb05a18d734be326fda8e22771dd8ba4f516e92f35d576b6d4cb92dcadb05659c2f2c173071e816129f7f0e5a22d709183649cb446d03842df70cc1b84a4aa978c6255748e6dcbb0b32b7a656d49b97781dfe856d1b85e76ee38dd46eec9ba5e59408dd61bb613722e577764c4d72811e50cccb08958bc49804cccb092297bedbb035af58197a5a19c7035139b48f616f553a4b5139b495de0891e9d5a11c4f2a79ce571afed4dafac6b3386beb0 (Nat.shiftLeft
    0x3ce0ce0767d88c10dcb85609e2d42ee1c0c460227d44dc28e18e3093e25a039da62201da1606e49d29aa63f3ba562b794b3912ad2c6728db4b272448a5d4cb55d90ba91b5b195ec6cb2616cde3a641ca7fec463a521c35ccc2a43ce93348c6276d2161520172898ee97ae5d728f77e2d2cb10ac4c0cdac48f9300cc3c9ddb9c980661f7bb19dc1b04e1a76bab1ae2dba7d037318e2f235f43b5a1b010205c3bf0d180700c6b1a07a047391f700c4b02343300fe2202146c4e2c24e035f38635843f027232a9fd7c37318ee75a622615fecb472047d98173b1aea6d767965020d7af07a15b3b03aa970f4379c6e2c83d42c13c58d 3584)) 7168)) 17920)) 35840))
def zt84 := eval% unpackZ 12 107 (Nat.add (Nat.add (Nat.add
    0x7a3ef9964a4fa5dc0c8111c0de39b74bdf40be49ec34609cb2478fe49894121f16ef9da91ae4afa625013eb320ef80a7457d2d12025c63c4513e85d772691a4ecada244fab64d2349db6fe1691a4cc46bc2c2d2349dde746be81246d08fda49d12f696696add245c0afeb8eda56879eb4b37b3b88389bb7b02bfeceda4e7d056caff189036cc7039ae89fec49d2aeb66624eb663961e5b89b32750adf92bbd585a5de93a32b0de984fada30d3eac275e2b9d1945b8103ef193be4619ca2f8d217f84a39cfff3b03eb68f8c8393701fccdac736ac2f350b1eb58e6f1a45b8472301fc296c752bbebd0ec619e9672c58c1a1eaf7e35e6e684ad24f10b7dab1c6c6c4b962c6443d24e36369f7d5b1c30766f74617b2ccfdf4b62e035c2f6599271b0037e3d12d1ba72015c0decb32efd537ea2b0ac48e26963422f1a29e2771a70ad939071a50f91744bc20e345ef884ed14e36c3ce56898dda733436b4a40a199b4ec201da0f6946c20d95ac53fed2714ed28d841b2b59e752be913a8fd63583df2c104f4b00d838968e0c61a78a0a7958b5c6c0a8685c7334f1548fa50ca57109df38652b88613c3dbb287feb6950f918f040878d205d6c2167b9a872ee1273eb (Nat.shiftLeft
    0x56b731300e668c7d46e0a7291b2b453bd761130b05b309b917633dac5ef4c6d937435b4318e9435b68986be17ac26fe719947f3b1c403adb57124579368d8729ab8ce2480ee4fe42968bc21ceed5ca9655b89db81c8712a6226217a2fe2a79cf87d6f6a5c98e2770b9846477eb7b4ef1bff08ddc04c089ed94ed0395f4f00af230221db3811348c7ca2700bf1b18ed9ca764ffc959c6c20972f7db04b87bed917ee54ffa7e312caff16cc6f53638905efae7acc3d6018d6333e14e3691639ff66ce835869ca36ac6817507afeb02dac373edcb4ee365ac62adca78b594f3380fa5caa6b677170f154d3a6562278bb4b954d6cedc3e4a54fd2044e20527fae199d4219caea64789915d7cbb5942eb9657544e9d78e712b21e5b0e058363f71c0f0b08b06c0abc2e73d27910e661613d9568167f683c996bf30066247f3e6cdae372c2b1a0fdf09b2ccd24cfc7986624273e5284ecac2d93815c0c38f82ba04fb17ff0766cde83e578328d7a3a7b8683809e607c7d1cab9f7724e2641826cf9b75cee6107730af99e267568e6711ee14ee0625c306dae11b273e82ae7a789bf679a4e80879e5b3896cc0865e1d373b32b139ba1def7db10b3722f76f696fb9709b 3584)) (Nat.shiftLeft (Nat.add
    0xa9c516e61fbd2ce563a4e5632b5ef1dd4c0af90fc07fc9493cc655b8c2c43e10a25c21499f0a44b84295c591085d3230854ae49ca18f969f108788bfe01ccc307e78774ce10b183fe5a4ca964c205784ec21197ca9f7b29b2e0dc246ace1cb7f30e0c67930ed5be1749e71b86984e52c869610f3cd9f94a26b1fef93d5838d827821fa80ff2b7043cbb63989d613f477b537c8c896728dd5c3d5ee41da2604785917b4cd0f4ce45cae659ecd8cba5cb26661d8879b07b8e65330ae12f94b1f940866f17d9810ccaae579602bf13b12e588c3ad02344c203af94cd1af990c2caaf700b2a92af3572ff35612830f9073bb354e54bb0225a873cb90710e76fd12dd2d6debd6ea47845c5d6708364412317ad926452c98e360db422ce7cb19ca31f20879070b09648fd7bb27fb232d9dcb515cb00de39cba5ca58fbc4742a09a2732e54d2e41c8b035808826747831ec6441cbda097b191000f367eb2998d3a382722aa7e4708d72819e122e09eb122e8dd211ae1008f2848b93bf0242a53e160e8214adc3887d237da9e30a11314ae748f4fc135c0c25ac575a6e57d857d7ba6aadeb9287b21c8d8b85d991942f1d1bd6251cd4fdf9ead6b88dd52efec6a56fb07e (Nat.shiftLeft
    0x6b9706e96127e5afb9720ed43734ce6ffa18d78636cdb42566719302ed293c41ff70ed64afcd76845e3705f2c8c298b03126b7463dd62f5dd4c3961cae7a784684ec3c64bf8d09d872c2067476b1a13b0e5a33e342761cb1ef4b60381603408c9dfc1ac20f7bd9423285fe01644289843ea750437e63218831ae7a84782f2ba77321892dc4d8f2b07bea09ee7a35ce57370795ea09ee7a3232cbea5b3bf308e52a59bd6312561b3747c64f8e8986ac430a1744e51afda15c4342be56a5846e1853329682bdbec581a5aff02919be33a9372ec0c2b070c461f5cfd02e61fd594ee50a7c37fdafadc13c77297c535300e668decc7ba09eb7512e109d948e5daa61398ce15da4871ef90ce0dad521f7e9775d225c80fe2e1dea309f00e5cb2652c758cc8cebf59df34e0cf801994d9d724675fb89c4fa00f899d04fd6ce567d229df396367757ef33ec42d6277c278c1b6ec9c9f62103136c57f96306dba567cb01c872a5968bb5946b843ed658dbc5bb62ec70d43055c312c2979ae48fc357a03644489dc08b48890b9645a1763c732c79878d17e3ecee57ce56344e1125338a1650b2b1861e25ead4dbbb29f0759e13b1b67298fe2779e28278573a5b197b1613 3584)) 7168)) (Nat.shiftLeft (Nat.add (Nat.add
    0xb833cbe21314e41ea39f8d4bc971304e4499f9aeddc2be6cda177b9b98871ba881c73d5c743f4c1f840b2b5a04ff96811d1ff8af71f3f2e68a704f226c7563638857167d8cb6f800b2219835e5878178db700fc8812f92644ef2d3d130b32b7c0c3a7298058437ce19c439671cc1cf2790a7d4c7b6ced4f3c27f037ccc20980f7a3703b90738b573f3cb58ce44ff9881e2448f12ef650308bf638a354c2e2be40c15ffcbf56f43bd0580170953c07ba52399fb01ef52a59843f0f702d77048b7484ca1bf40989604e12182970f43b49e26d1b00bfa2751a3c4cb026261643f5c42273532fa80c6c1398ff56827a9a7013f4ba729047fecd749115bc48b9adf11b4d78c5bf82ae2b9c4c2442bd8ecdded739108d5bfdd423487cb5bcd62dcbba13f55f83c27deaa1c241770b46cfc9322e05ba7ca9e5a3829d6c633ee4991702dd3e54f2d5d0bb18617d453ba94ecb3848c7bf2848cb5b4eeddac8b94efbb942587d453c44b1b9a0e9cac34f88a64635203ed81ef0b839b6ee1c1e05f38e760e57580e50cdd64dad6ca593294cbb5d9b0704eac47f32b3e70388989b724ea03ed84383e79122e88fa572a98965c4cc1d9a39e57b24ca41e90c45ba31ac54f6ee7 (Nat.shiftLeft
    0xe0b28070ee147c0b60dc2930d139a70f6029f0d6d48f02eb66e716e39dac2edc0bd54c00bb5ae7eb012e39dac27dfd7059102fd4c4d48f3b081cda1aa7eb4b06fe6d0c73a9b1a1b5812840781c984cca2f88ce2102bf80e34a8afbd70c27eb4af09e21072efb6146f4709fa1abee52700e477645d33c185917303f8c53e320e0dc2bd9cd718f9fbe314f8c838370af66c6d9c63e4adf8dac8b85ffc1ca76873de6e267663661c6c225e2d7c4c6d9ba9c423c062625dbd6544e55b7e383b6344e1605ad3463ac72e598fa4e45f2637ac4970af35d269c3ee8dc42be4432d10be6528e5a6827958fd35b0809ed820f2cd00e58ac319c2287a1fe89ca0de66b04f93b20e037942bb5a9a1b60da19fe1c5a57bb084a07d0b4b0945df047c8be9ad7f09533d1463a5947b89be45da2609fac78b133e8a81ca3dda3c5b67be438f1b7c2d0b578a7b9a774fd2ba075b031efca2792b42cccad6677609c210bccfb5ea1181267df28da41ff484713a390c2af839fafc1f4ca7610be1d32b874e99dc1353f4d226a639c8bcaddc06b4a9031c654a1c61f56940c0afe8272a48ca1f7952cafafc209b5a0702e4f2c56ebe7a5748fadc2f29707d2338f924f0ca1db0e7cf3c 3584)) (Nat.shiftLeft (Nat.add
    0xdc4b9a517f053c3332bb585877e27702b04b4313f31039f1f205a07d4efdb3536b0ff11a7e0d5bb6cda46d0efdb333e855f09e396a6d26bdf30e5675d53e1a8defdd73866037fb16ed601c37322d71b32a1c2b04b2ae5406e8b7cb016ac5b1cf016ad6c3cfca16f1ca3816ac5318bc285bc724f09ab5b195f9e4ef173e2e83bd8f76ce617c1c5346d07fcee42ca9504c1b8372b6b03f8e08fc2722e1daeb6e1fa7716d693b1bfe1bf4ccae2b1393bb0f3cabf81217360775e6c57c841be5d236239ed691fe26f72449e79348d894781df1347ab28e4eecbb985ce6f8ba8e81c13fcb6320ecc0c33d4cfeda65c0b2bee95d50b85cdad885e06857b9987b0ed716217b9987c926d08a7e33ec2ccdc3b434fe08738b71b289c4a14a3605a589b7de0dc4ff22e02fef9c25edc710f52229ce3f857b8dc9191b42500c8c37f7b012f91a9afbe9fc799ce3616111c7df1baa62399f0c38746c9cb4fe8f361cba8d3e31926f9c6308e5d543b45bb772cbe4439b5beb495d0c701844766765ab18c0d27e05d52a6165afb81f09579b04e267056863b6067a392fc2c6c294aa781ff1b0accb817f30b82c2157bab7f389d6a557cf73381b2807ae531ee6c349607fe25c9b (Nat.shiftLeft
    0x15c4bc99260603f9d947803cbc79070dbeceb3d589a9b8786c52fd9f4e54a1371ad73bf3381be19dbbad9130f2ea51ebc1e4eada066d7bb56b5a9d41bd5ad6a75036c1e172cf56b5c46eab17a595b58a73d3c6ead91f7c689dd8eb5da64daf27958536650d7fbc687d6a372ce561694621fdda64cbbf6a5cfcc05a8528bdc42e15de716e252cb0580408566a7857f3639784245fb50b9b5f371805854e41b8574b657ecc2c6443ff01329408f102ba98578cd692736fe5c130aa4fd56de29d8035f01c45ceafd0ff61bb5b2869ec636a635e1cda590786b8412fc9df893398712e115eb9c839f699cfbe49bfb30b6fb30bbf6bc1dc8ba6ac8b550224ad1380582ddb026df7817285628fa874ef55bc97604eb4f6fa95df2c176bc83fe6443b9e9965e502fc9bc5cbc070ef55ed4c4d4bd583dc2b1b774ea6677c4d5e2e68adb10b44ded0395b58bf36e360cf96ada46d671d2da21c2a5e3b09bc2d138eda7efd25dc23193b59c61 3584)) 7168)) 14336))
def zt56 := eval% unpackZ 7 73 (Nat.add
    0x9100e588753249065e93d6545369db52c90e1e56c226260ca961202b0d7639acc0246d926077284e5a1a5ad6f640d081dda5438845b30a18b5b6a47103f32939ab19543b3e6514ac6d0b12e6c4e25548c985aa616fd940035c231bb324212e58db4a8634ab66674c8c356085864b19a9031237674f0ea526ae5328d6470465d0141ae06c6e6542719f594a533299960dd2244ec9d64a5ae8a15a6a7d97e7582eb582e7b282513561981d40cb1665d604e60427519c875684eda5bb0919475d41b1b506c8331a502e12300c0302b660191d72d647675204c6f2d646c7d224816d9992b6966ccc0940c6b4b02169e32c6862e77d9671282d2c52c20650fdad965e809a35b6b7b28cdcd244532275ecc6d1f68227443526680dc0b0ac0b28ca00b00381691226f66047b0801fa064e9a0da5edd12aca94dad46c2e206d68df5accc818f3931185d19847d94601956544bb0cc2c18c6b2ced0fae231e4a9216952665d3c842a6266358cab41b2ad30cc1a516460d87724265be631b4ab2a0cba8a60d00e58d3211cc8d2a1b19805849324cc33a59f6104cc935bd96d2d5946da58a36d7b300681f4220746584fb6818d685a6ccbb301ac20017286e5998d69db5eca (Nat.shiftLeft
    0x2df40eb19d58308597182e5b494ae39eb2c25122dc8c90328963386872d4c2d12c2e65d6acb65b9291ad9469b4ce2588c1ecb1201e3089a42c4d2f6687189810cc14d6cc9301aa644fb28c9041ae1b31b293d93a350f62bb32c084ad8d392b1b32cb0adb4bf666d494a265940c2f2112c289c9e4c2a5206da3139390ca22c284299 3584))
def zt65 := eval% unpackZ 9 149 (Nat.add (Nat.add (Nat.add
    0x6d6add106d6a11e209859b84b16967af9a445eb3585d38dd52009eb092ed280e50a6692ac2c40a9a42389d74c023e899cbac2b33bedec4ba2006450a9943dab878b99d710e8a5847ee5803c9138962f9c47ba21ec1429de245e258231e08d744a5dc2bb9850ee042b0b0428f0e6a1429c942c5e0b8ad792a1c0b732e9c5ec92cc1e21db92588e21db132eea85cd22c5368bd430e461e8a74e3464c17b8538599847868dbd748aeac7934e41a60c232ae0c24e851c432e642f520dcc85ea5a3a41281842560f06ce1842523481e1b4d3ab10533cd18f1044c638608c74802c05381db42e9c2d2ce35b9a564334131d3c5d1131af11320e8848c295e1a5c6113b31073c0e751ba654b7256d5bc1ca0dcd03d22457a832231e4b4dd4e3a8568d9502419712079fb15d201385a5bb4b281807908465ab06f7698039c2ad7bacc839430f79cecd306c2cf498027266645a009a4750a271a50ed0d3a420cf52a41ba4055027cea61604eb8b9d1095024400bcfb9369176d11a113bf4339d0be94e9b712d114ca20040b444ea7906e456ea79d60a81cc5c69c72634e34ae80dcd6a1f259c31c6a5dcd631d16b153b414ed32d210ed063a0d2c522ed2c588ed6b12362d1 (Nat.shiftLeft
    0x1a4f139533ce14b49397a450d4b9e870562661e0cf3d8a1627933c95a07508cb2641ce36841ba453c408973d4c2c0e4c79f326564f2265654eba5a61d22f10ac83810382ecc3a3119572ba89a5f7246544e3b24e805940fcd4ebd3b3b0d1fdd560e792184a77186704e5310c23a50ba611226deb082675bbf42df39e17d02c03201326e2586538a745237358a71383b3a04e267db9c07548c917ab2998d5ca500f4581289a3109c7030866b032626065b80a075053b483c49a5b670573481a3742236d69978491a43bb48d2bdcfba54919563b62e75a2db6d9c7454c29776a9170aeb6d486b5671d04c25c83a4cc354692b330d51a463a6512c13ba5a40db2694b481e18c7452d2948f1a91ab13ac6a0dab02c7ba8dc8d1e3b6ecaf61b3ada4641d202ded43862593eb185a164f206dd32256d61595cf2d9c2ba847bb2b422058172a71acafd86712ac5d24b8bb331b470671135b04e73a2451038771b609c259b60f74e0c6997053233b4b0536e4eccba393a500e43819d3d03029c859d281b92ed2a5250ef50294950ba25e812e994fbadb4ab0b6b9a57406c0edaf76656368e514ede338a595b811b696ac085946da5ab28c750ca5be629da0752b7303820 3584)) (Nat.shiftLeft
    0x16a6d93c9d7346e2182d3b8d236e2b0f43121d402baa97add815d5209c123a11a310b852861db8814a1876c6ba316b47396af2792a7297279299749a580da59638dc591c580ca2796d68f755398b01b4ce22d043c20654004ea65c81da360609da360691d0e85d56cb1e3ce44656f41a59d3130820457a2ea05dd33a1d000c2347031afac0c8b02320e9918426342a9fcc9380399f453a21d6147813b2de30302711f182dd61b87ee14918936ccc10c18ba452d58b27201b8198d0a4039874e33134a77bb238351bbb238235d08ac250a770c43b86a162225c20e98b60d1d3f63424654fdc4269d1a91c9dd307ec0b82d230f786ba6259a60a70206af62981c940e0d6c9bac01e40b67baca8f7d7d38e7852c6b1e49bb72cecadb96764dcf20ce205a876919443b48d27675d168668dc1bea48c0d2c1bea48d2ba22751352e040ede43902c14e69d14810d5a265ae64a3ab443ec67502a4099143df65326424e17752691b52384adb3332b4212b43b95a25d42d5252b7704e14a5693cca929974a3512bc4627518981189824746236c5c68363589846341b18c6c2eea9906c52e3420e5448107083a6397eab72ada5bb756269310c8e0cae02d1ba9cd8b72ad8 7168)) (Nat.shiftLeft (Nat.add
    0x9d0e4c27d8408e0423633a21149276c8d87aa9b5b42ae8ca6218994abb1a4a05c6f2966e794cca861e952ae8645b669cb678e9c068614a9f98a651ae13ab6114f267699632124ae271063c5b521309c750bd659c6962bd04ed6953d60e88de7a265649d312b989c7b10a1e573a5d60e11324eb1230858498d859d1a91b48e3587b9dd7b4798a1f44b6a483ab908df4eea51d2ccf2d23ca599a47406e80e04a0c7b085810d975a9483aa04204a51ce1620a57ee8859463d6b14a0650d929d91b4a0650a875a0308d6b52267ce9a1a5b9d36b18e9f73062150f1921d30a6718f59c74c094a06e3c01e7a05c48e79d0080708b8a7103165741d0a23603917452e3989b886dd293900cec8d245dcc438985b64c93a065dcca7ee589421d6c219a01076d55bea37685cc2dfb068074a534b284271cad63752adf995299748eda3699a3dc0e4f2b69b32750eba491a528d43134829d2d3daddc48b907502e6c27154c4f76985cf8efd919db4b2796aa71bab28db4b123514ccc2142f52b13c95eebd689e4a65d28cca4583c06969db80d2c2ab74468d1c0edae2e6066358d7402ea6d9271b5303631b97b0363063a2d285a7dcad2cd6b2859db4b3543a7500db3b64ea (Nat.shiftLeft
    0x148d3276736d9b43481ce73009521ad575318e77c791b34cf4dbbb181d8641337bace3d2d265c3cecc3217b0a99073c6c08109eb968e7af56867b49b842bc81ca96c66043c01d11b4b2a985f195c56b69626d636b609ced100d2943c35ae94a1bdb46fa21da468919092b5efa654c1874f271cf0334819d2062d0ba70c2b85a9a12600e30e54e25e1baed944ba2a61acd229c06c8c4398c84f2d5b3cea8587aa5c2e8f355b52d7ec8b45ba501d419e2ce45ca10ce6b3742acaccbb66c1bc6a908953ae7cd2b6cd2a5c4af7dc8e965cbea201 3584)) 10752))
def zt74 := eval% unpackZ 10 150 (Nat.add (Nat.add (Nat.add
    0x00ed1d4ce0b7f1d20b71ce66ea6d0ce4ea19c18fb0b716d6560c7b18573b938e2646665655b43ee46f0d8f43b124b8625942af868d968e201e4a99d91b4a66c7b5ee3b609d0fbbd52086265681c86598434f5c3284dbd3018f70f3e4a05734685abdca39052f93898057446ff6dac2cf08cad572b228611846ab99c6cba837901b1baa422240117cce255fcd2c28f11c7da0b070185c08fe87550cb5d8e13e6a6417ae98d34b0c7caf1cbe6e656452b894387cd6c361d91b4f63b657110fd3769c8de527641f6d37698cc6c637d5db53e322fa5c4c16ea62dca772709809f2a72726767075ca61cce285650abccc0da534ccc83801db11323f6d1a09fbb77d9c08d1b2a50256b61c85c3c50cc80b08317ba0432f2303a5c0954e29a2c465578b11969da22e1f715a7b38374b7a0963e703b917a096079ee0a704ebe601c6eb8e0f7c9973aaa707be4cb9d428f668b119d1c4e2c5766d23123cc7d0cd08f35b3ea7708b3201c456c0afc6e345f21db18dc6db9dea7612156b9ee689ff572ef7345bd5cbbdcdf8eb1de46b2807657a077f39c530acc3a0e219e5da025d88649839c2ca1e8e4f79b00e0c730f37c5d7030aed6218c675e58c66dc18c303c20e35d5 (Nat.shiftLeft
    0xdd28da58572138920e44a83be55a36b0a7121163da0cd81842baf7ab772f48d0dc0c0f13f4c89ce7582dae0ea987626f998590728519d899c9397a087b05068f7016956064e91a01f9678ce437b1168d89b5891310eb7e745c6e7b9876bfafb7e766557acdfefa41c14e89db19c689acd2323143a403f5e38618a40b458f2d189946391ddd2790b34c38e07fb254843fc090a0dcac2d20384a90201170b4281fef458c0dad237b7d6b710f1e4a65c08c4b9172b0937dafc72dda86b670a7cdb1b364c7224d912b99104fd7333a165038a67b7c790b4a1c2599a51e26096b9d915b937ec192723023f78d9b11cac93956819b5d314ee8ca0138ca347481113cb86107c9a409876b2c2a665c06f02ca8906ed02cec5b89089231308e8624fb70d7f93b0df52bc4a0e712e9a90a4654e02fb45d8a63a7d6e553a3236b4ee8612b9ab09b669f25caed0da4adcf47136bea1c4ada6ed6a75895e3e2756edada5de2c0b3c6b8d14e007132b294639172fbaa112e9a857f55cb87cc0d35685f72d52e29c395d60322c2508019f9803de41ccb84330f1a9b481f66fb831533861f568657ce16b1942ca5612b2b270361da1338e114b0807035ef1023f81a41f1fc71ef24 3584)) (Nat.shiftLeft (Nat.add
    0xe1d587681ebbbbab031f6baca98db4380d7c4e5ef71a9877d232bba996dd92d429b600985268586dec65701c02bb195c173cbb84423806544af14cae9c0c1ce2990e9c0c00fd81a6190661048f00b05b94dc02c43c3052f692596a61878c6b9f8c2b2b1a986aba9dc74c2920c25c8815f9daf7aa25ea269330a53b80419f6c00e24089f06b804cdac02b5c1ae01336b00801ee9469c696142cf3b8ad78d5a9948caa6a9e245ee3ae51b8a1946e3c5e2c74d2ca371a336ed4da69651b8d1835ee06782174e1308525fda45ca27bdeba9d3a9770c615fc31a87cddcd651326ba6f35d8763a41e3b0cf025f26add0c0e205e4d93e17402ee5296704e1a958b8c738e49debd2788377b490c0ffc821e41ae2af94000f24ceb48eb996e925e8cc38a1f5cf1f5b9007c6ba6e646908a78491c52cbc5c16fd6a50c6bd633a5853ec21886c66636170dc093e6c0ce56867e90b3a669c22634eda92e407f46e1d3ac43b04bb5827b6caf13b4dc809e41fcc291c23fcb6cd3b841d6da2613b4cec0e4d1bd42ebb85a42f614ddc5e74d5b840d6f286043ec842521bc10ed29187254f7cebc677b118fa3629f7e3ba9689027ceca124faceca5cf078bb81a43365dd339da61a (Nat.shiftLeft
    0xd7c99d87680b8102b09caa0779928cdcf54a303df61ec035b7b09fc0308e13700d4c7b1b091b64da4dc4c236fa772a18ee53312e0057c0c5b339b13b62cc950bbed770003c0c9d000e1618ae164e811906768dc0cbeef24299d8fabd98deb6ae2bdc694b94b1b91b56357bdf77448e31f470306b8c64e9c35fb06c94c837f61b865614a1dc8d327a9c30e0d70a077bcb2c25fac9080066c087700457fab38971302a3809ed247b46e40dd325ce38cd303ff502df0631cd89210af61602918927fcba1da504e242af613c6092a166d937e24a859b75ddb90b36ee3b215db766b6ddaecedbcd0d6f0d13f981630ce037ed009c28148e5130c7c6ca663d7033ac3329987beb8f7c810b3c2fa9bcf90276019b9033178ede40d8dde03d385ff013a83701b31c003a83786895ec17604ad0b689fe99303d932d6249f8d32607b6758927e2ef153225811a01706c087e04e379a6f29b58de452f6ea92ccb11a4103ebb962349c70612b572c4693d3b6d24c2d2032d38c2bf9ee534e4270b3a0debbb20d82702cf2c85955b5bdc41b5300c2c89af6018c2cf0ae37063430ae37063b2ea010346418c659b9e4091f1dac0b859070af908ea61618fba0489ef26048dee35 3584)) 7168)) (Nat.shiftLeft (Nat.add (Nat.add
    0x4ec750a51289ca9472894b4ce39f3627a9137e2e138f1eb6a211c0b800ed6e690c7c4bb774b216c836b057d60d5810837b00f1e0649ca94af11c1af51a148c2d8d2eef8f2d231d287f646ddb52e15c6d2feba463a46bb641ca7de16c36be1adc568626548b9dd86b619835306fdc2843272424610b276ec74c177b0817aa982ef601fb010d9842109d86cc221c21087be11ee116e8dc23dc3fdd91324f06980807e69d8d231e0f1c12ae76948c78365d90a5d9d12cdb023f1306f91ee6dc4e3c729f33ac243051d0964267aad00ffce805f881ed0d700ec5380407f00b18e0421553cdc4afafb600716c489c1472ef39cc2e6d7db2ce00575c5b013b772204bf504336e6571ee0d0e35c1323015e9088372335ea99b398181b653e855eda42086ec247514f65c124fca865ac634f909c72e5773316660dbd7437ae1646719971b2b50eb66671d3816b9e6dbba879f8714cf54841ae8710b62156e517fbb414c3095284620e9f3403b5e6ed2bb50b829ec031a7a50cbd3d8ae0c69e94cc00fb15ed3c6ecc9927530bfc5b2b2a643b33323175b2b2a643b3bc9f1de9ad08e130b5e01da50b16e1767f65936942c2b9de876ba2afd279a368dddbd284ed43326c6a (Nat.shiftLeft
    0x74c5ae00fb229e6bb174e46ee17920b81b46d404fd40ea631d4c83b099eae6d4c489103cad7eb543d1b633dda407ac0102ca7604c914ad438402cab8fc375eee246de308fc4c18c4b30ea7c7d132266258b7eb9120e0372b672987031ee0b5c6c06e51ff38da5d9e57e82724c3cfa5c2eab595ccf39dfdf42d312a52c93d4a027b65ab2a594aca965d3063e9b8197ec0bb3aedfa754b242f76610769b1e55c6c186283c45941bae270756907cb8852ce0e81c23b1d199850d2dec73b1f175e4815af24080d851c92ac700ce027632a25ed81726e5846908c725bf0ca965a2ed65aae9c3605224ac038e701fc0d265c29695b970ee0afb5ac77c6075c0cf0b220476af55b82c8edd6f30a7d729c614b0a28fc1c7269e2264146bc1c53b84ccbfdda0aa42d5ca1822e5061522970a1944f63ad8b89c043da4572a4a31ca9697436f541b8d177c2ee158d072f061c08c6806fec12997cc4e3145af9ad17b89c62b47b956aa76ff76da519bc4d598dea984ada60852b137d51314cadb09f983713017f10e38796f8c5eeb765d630f96e4a69ca965285952cb0654b44cd39db4b55d8a2826041c4c6cf537317badd9a1c53b891f475f2c5b121ff8372b836d6906e67 3584)) (Nat.shiftLeft
    0x3d76a276976da05c838181095de7834ee523cb14f19b7b62430ace011ea4593dc885d905c00f133bb2d897a262dda70b1bb053f83ae78b284265dadcd63ed2c6ef9645c2fab9553829e128971b1bed42a42b615f9da323eae41c1ce97edfa3d948e56a091b490702e2eb4e85c33877c907231ba86704bd60306e12b2ae8606cdcab69267ed7b13262645d2bb5a169d6da9deadaeab611ad3bc49815eb88717bc8a6bc75ac9b6cf3914d6cda57443860e7b5142eb49a181921e16f5d29798f180661bd963a5d84c6599950afe28e69778996775ed4ce2397b0e745c8dee6c6bdd867834b9bcb06e06377dc235fad3cd9a27034c5ec36f5b2cf92b4c1799b7b0a1e4b395d976008422dc240dd8c6da04245057f2c2c286ff361795db3396c0816540f8c4fa077a779344f543eb16e4c1cf61adb4e655c12fc070174f458372b0a 7168)) 14336))
def tests (k i : Nat) : Sparse :=
  cond (Nat.beq k 5) (
    cond (Nat.beq i 6) (⟨73,zt56.1,zt56.2⟩) (
    ⟨0,0,0⟩)) (
  cond (Nat.beq k 6) (
    cond (Nat.beq i 6) (⟨155,zt66.1,zt66.2⟩) (
    cond (Nat.beq i 5) (⟨149,zt65.1,zt65.2⟩) (
    ⟨0,0,0⟩))) (
  cond (Nat.beq k 7) (
    cond (Nat.beq i 5) (⟨359,zt75.1,zt75.2⟩) (
    cond (Nat.beq i 4) (⟨150,zt74.1,zt74.2⟩) (
    ⟨0,0,0⟩))) (
  cond (Nat.beq k 8) (
    cond (Nat.beq i 4) (⟨107,zt84.1,zt84.2⟩) (
    ⟨0,0,0⟩)) (
  ⟨0,0,0⟩))))

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 150000 in
theorem gatesChecked : allGates tests := by
  unfold allGates
  refine
    (more (more
      (by rw [Bool.or_eq_true]; right; unfold gateCheck; refine splitB ?_ (more ?_ (more ?_ (more ?_ (more ?_ (more ?_ rfl))))) <;> decide +kernel) (more ?_ rfl))
    (more (more
      (by rw [Bool.or_eq_true]; right; unfold gateCheck; refine splitB ?_ (more ?_ (more ?_ (more ?_ (more ?_ rfl)))) <;> decide +kernel) (more ?_ rfl))
    (more (more
      (by rw [Bool.or_eq_true]; right; unfold gateCheck; refine splitB ?_ (more ?_ (more ?_ (more ?_ (more ?_ rfl)))) <;> decide +kernel) (more ?_ rfl)) (more ?_ (more ?_ (more ?_ (more ?_ (more ?_ rfl)))))))) <;> decide +kernel

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 150000 in
theorem compatibilityChecked : zone 10 (atQuery tests) := by
  unfold zone
  refine
    (more (more ?_ (more ?_ (more ?_ (more ?_ (more ?_ ?_)))))
    (more (more ?_ (more ?_ (more ?_ (more ?_ (more ?_ ?_)))))
    (more (more ?_ (more ?_ (more ?_ (more ?_ (more ?_ ?_)))))
    (more (more ?_ (more ?_ (more ?_ (more ?_ (more ?_ ?_))))) (more ?_ (more ?_ (more ?_ (more ?_ rfl)))))))) <;> decide +kernel

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 150000 in
theorem forksChecked : zone 13 (allArms sx sy) := by
  unfold zone
  refine
    (more (more ?_ (more ?_ (more ?_ (more ?_ ?_))))
    (more (more ?_ (more ?_ (more ?_ (more ?_ ?_)))) (more ?_ (more ?_ (more ?_ (more ?_ (more ?_ (more ?_ rfl)))))))) <;> decide +kernel

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 150000 in
theorem endingsChecked : zone 10 (endings sx sy) := by
  unfold zone
  refine
    (more (more ?_ (more ?_ (more ?_ (more ?_ (more ?_ (more ?_ ?_))))))
    (more (more ?_ (more ?_ (more ?_ (more ?_ (more ?_ (more ?_ ?_))))))
    (more (more ?_ (more ?_ (more ?_ (more ?_ (more ?_ (more ?_ ?_))))))
    (more (more ?_ (more ?_ (more ?_ (more ?_ (more ?_ (more ?_ ?_)))))) (more ?_ (more ?_ (more ?_ (more ?_ rfl)))))))) <;> decide +kernel

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 150000 in
theorem rotationsChecked : zone 13 checkBack := by
  unfold zone
  refine
    (more (more ?_ (more ?_ (more ?_ (more ?_ ?_))))
    (more (more ?_ (more ?_ (more ?_ (more ?_ ?_)))) (more ?_ (more ?_ (more ?_ (more ?_ (more ?_ (more ?_ rfl)))))))) <;> decide +kernel

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 150000 in
theorem projectionsChecked : zone 10 (fun k i => checkQ k i && checkN k i) := by
  unfold zone
  refine
    (more (more ?_ (more ?_ (more ?_ (more ?_ ?_))))
    (more (more ?_ (more ?_ (more ?_ (more ?_ ?_))))
    (more (more ?_ (more ?_ (more ?_ (more ?_ ?_))))
    (more (more ?_ (more ?_ (more ?_ (more ?_ ?_)))) (more ?_ (more ?_ (more ?_ (more ?_ rfl)))))))) <;> decide +kernel

end
end Prism.Bits

/-!
The network / lattice-minor construction below is extracted and adapted from
proofs/wp-barnette-s-conjecture.lean, the port by @my-other-github-account of
OpenAI's proof (openai/math@3344da59991ed94f9ba711217b29c1d760badfa6, Apache-2.0).
Only the planar duality part and the elementary two-regular graph lemma are used.
-/
namespace OAI

namespace Barnette

universe u

/-- A topological plane drawing of a simple graph, with no crossings. -/
structure PlaneEmbedding {V : Type u} (G : SimpleGraph V) where
  point : V → ℝ × ℝ
  point_injective : Function.Injective point
  arc : ∀ (v w : V), G.Adj v w → Path (point v) (point w)
  arc_injective : ∀ (v w : V) (h : G.Adj v w),
    Function.Injective (arc v w h)
  arc_reverse : ∀ (v w : V) (h : G.Adj v w),
    arc w v h.symm = (arc v w h).symm
  arc_avoids_vertices : ∀ (v w : V) (h : G.Adj v w)
    (t : unitInterval) (z : V),
    arc v w h t = point z →
      (t = 0 ∧ z = v) ∨ (t = 1 ∧ z = w)
  interiors_disjoint : ∀ (v w x y : V) (h : G.Adj v w) (k : G.Adj x y)
    (t s : unitInterval),
    t ≠ 0 → t ≠ 1 → s ≠ 0 → s ≠ 1 →
    arc v w h t = arc x y k s →
      (v = x ∧ w = y) ∨ (v = y ∧ w = x)

/-- Planarity means existence of a crossing-free topological plane embedding. -/
def Planar {V : Type u} (G : SimpleGraph V) : Prop :=
  Nonempty (PlaneEmbedding G)

/-- Deleting any set of at most two vertices leaves a connected graph of order at least two. -/
def ThreeVertexConnected {V : Type u} [Fintype V] (G : SimpleGraph V) : Prop :=
  4 ≤ Fintype.card V ∧
    ∀ S : Finset V, S.card ≤ 2 → (G.induce {v | v ∉ S}).Connected

end Barnette

end OAI

namespace OAI

/-! Oriented finite networks, cycle and cut spaces, and graph realization. -/

namespace Barnette

structure Network (V E : Type*) where
  tail : E → V
  head : E → V

namespace Network
noncomputable section
variable {V E : Type*} (N : Network V E)

def graph : SimpleGraph V where
  Adj v w := v ≠ w ∧ ∃ e, (N.tail e = v ∧ N.head e = w) ∨
    (N.tail e = w ∧ N.head e = v)
  symm := ⟨by rintro v w ⟨h, e, hi⟩; exact ⟨h.symm, e, hi.symm⟩⟩
  loopless := ⟨fun v h => h.1 rfl⟩

theorem edge_reachable (e : E) : N.graph.Reachable (N.tail e) (N.head e) := by
  by_cases h : N.tail e = N.head e
  · rw [h]
  · exact (show N.graph.Adj (N.tail e) (N.head e) from
      ⟨h, e, Or.inl ⟨rfl, rfl⟩⟩).reachable

def gradient : (V → ℝ) →ₗ[ℝ] (E → ℝ) where
  toFun f e := f (N.head e) - f (N.tail e)
  map_add' f g := by ext e; dsimp; ring
  map_smul' c f := by ext e; dsimp; ring

@[simp] theorem gradient_apply (f : V → ℝ) (e : E) :
    N.gradient f e = f (N.head e) - f (N.tail e) := rfl

@[simp] theorem gradient_const (a : ℝ) : N.gradient (fun _ => a) = 0 := by
  ext e; simp

theorem gradient_eq_zero_iff (f : V → ℝ) :
    N.gradient f = 0 ↔ ∀ e, f (N.head e) = f (N.tail e) := by
  simp only [funext_iff, gradient_apply, Pi.zero_apply, sub_eq_zero]

theorem gradient_zero_adj {f : V → ℝ} (hf : N.gradient f = 0)
    {v w : V} (h : N.graph.Adj v w) : f v = f w := by
  obtain ⟨_, e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · exact ((N.gradient_eq_zero_iff f).mp hf e).symm
  · exact (N.gradient_eq_zero_iff f).mp hf e

theorem gradient_zero_reachable {f : V → ℝ} (hf : N.gradient f = 0)
    {v w : V} (h : N.graph.Reachable v w) : f v = f w := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | cons h p ih => exact (N.gradient_zero_adj hf h).trans ih

def constant : ℝ →ₗ[ℝ] (V → ℝ) where
  toFun a _ := a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem ker_gradient (h : N.graph.Connected) :
    N.gradient.ker = (constant (V := V)).range := by
  obtain ⟨v⟩ := h.nonempty
  ext f
  constructor
  · intro hf
    refine ⟨f v, ?_⟩
    ext w
    exact N.gradient_zero_reachable hf (h v w)
  · rintro ⟨a, rfl⟩
    exact N.gradient_const a

variable [Fintype V] [Fintype E]
local instance : DecidableEq V := Classical.decEq _
local instance : DecidableEq E := Classical.decEq _

def incidence : Matrix V E ℝ := fun v e =>
  (if N.head e = v then 1 else 0) - (if N.tail e = v then 1 else 0)

def boundary : (E → ℝ) →ₗ[ℝ] (V → ℝ) := Matrix.toLin' N.incidence

omit [Fintype V] in
@[simp] theorem boundary_apply (x : E → ℝ) (v : V) :
    N.boundary x v = ∑ e, ((if N.head e = v then x e else 0) -
      (if N.tail e = v then x e else 0)) := by
  classical
  simp [boundary, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, incidence,
    sub_mul, ite_mul]

omit [Fintype E] in
theorem gradient_matrix : N.gradient = Matrix.toLin' N.incidence.transpose := by
  classical
  apply LinearMap.ext
  intro f
  ext e
  simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, incidence,
    sub_mul, ite_mul, Finset.sum_sub_distrib]

omit [Fintype E] in
theorem rank_gradient (h : N.graph.Connected) :
    Module.finrank ℝ N.gradient.range + 1 = Fintype.card V := by
  obtain ⟨v⟩ := h.nonempty
  have hi : Function.Injective (constant (V := V)) := by
    intro a b hab
    exact congrFun hab v
  have hk : Module.finrank ℝ N.gradient.ker = 1 := by
    rw [N.ker_gradient h, LinearMap.finrank_range_of_inj hi]
    exact Module.finrank_self ℝ
  have hh := N.gradient.finrank_range_add_finrank_ker
  simpa only [hk, Module.finrank_pi] using hh

theorem rank_boundary (h : N.graph.Connected) :
    Module.finrank ℝ N.boundary.range + 1 = Fintype.card V := by
  have hh := N.rank_gradient h
  have he : Module.finrank ℝ N.boundary.range = Module.finrank ℝ N.gradient.range := by
    rw [N.gradient_matrix, boundary, Matrix.toLin'_apply', Matrix.toLin'_apply',
      ← Matrix.rank, ← Matrix.rank, Matrix.rank_transpose]
  rwa [he]

theorem dim_cycles (h : N.graph.Connected) :
    Module.finrank ℝ N.boundary.ker + Fintype.card V = Fintype.card E + 1 := by
  have hr := N.rank_boundary h
  have hk := N.boundary.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at hk
  omega

theorem boundary_adjoint (x : E → ℝ) (f : V → ℝ) :
    ∑ v, N.boundary x v * f v = ∑ e, x e * N.gradient f e := by
  classical
  simp only [boundary_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  simp [sub_mul, ite_mul, Finset.sum_sub_distrib, mul_sub]

variable {F : Type*} [Fintype F] (D : Network F E)

theorem orthogonal_symm (h : ∀ f, N.boundary (D.gradient f) = 0) :
    ∀ f, D.boundary (N.gradient f) = 0 := by
  classical
  intro f
  ext y
  calc
    D.boundary (N.gradient f) y =
        ∑ z, D.boundary (N.gradient f) z * (fun z : F => if z = y then (1 : ℝ) else 0) z := by
          simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    _ = ∑ e, N.gradient f e * D.gradient ((fun z : F => if z = y then (1 : ℝ) else 0)) e :=
      D.boundary_adjoint _ _
    _ = ∑ e, D.gradient ((fun z : F => if z = y then (1 : ℝ) else 0)) e * N.gradient f e := by
      apply Finset.sum_congr rfl
      intro e _
      exact mul_comm _ _
    _ = ∑ v, N.boundary (D.gradient ((fun z : F => if z = y then (1 : ℝ) else 0))) v * f v :=
      (N.boundary_adjoint _ _).symm
    _ = 0 := by rw [h]; simp

structure Duality : Prop where
  connected : N.graph.Connected
  dual_connected : D.graph.Connected
  cycles_eq_cuts : N.boundary.ker = D.gradient.range
  dual_cycles_eq_cuts : D.boundary.ker = N.gradient.range

private theorem ker_eq_range_of_orth_card
    (hN : N.graph.Connected) (hD : D.graph.Connected)
    (hc : Fintype.card V + Fintype.card F = Fintype.card E + 2)
    (ho : ∀ f, N.boundary (D.gradient f) = 0) :
    N.boundary.ker = D.gradient.range := by
  have hle : D.gradient.range ≤ N.boundary.ker := by
    rintro _ ⟨f, rfl⟩
    exact ho f
  have hd₁ := N.dim_cycles hN
  have hd₂ := D.rank_gradient hD
  exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm

theorem duality_of_orth_card
    (hN : N.graph.Connected) (hD : D.graph.Connected)
    (hc : Fintype.card V + Fintype.card F = Fintype.card E + 2)
    (ho : ∀ f, N.boundary (D.gradient f) = 0) : N.Duality D where
  connected := hN
  dual_connected := hD
  cycles_eq_cuts := N.ker_eq_range_of_orth_card D hN hD hc ho
  dual_cycles_eq_cuts := D.ker_eq_range_of_orth_card N hD hN (by omega)
    (N.orthogonal_symm D ho)

theorem Duality.euler (h : N.Duality D) :
    Fintype.card V + Fintype.card F = Fintype.card E + 2 := by
  have h₁ := N.dim_cycles h.connected
  rw [h.cycles_eq_cuts] at h₁
  have h₂ := D.rank_gradient h.dual_connected
  omega

end
end Network
end Barnette

namespace Barnette
noncomputable section
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj]
omit [DecidableRel G.Adj] in

lemma boundary_cover_of_threeConnected (h : ThreeVertexConnected G)
    (A S : Finset V) (hS : S.card ≤ 2) (hSA : S ⊆ A)
    (hout : ∃ w, w ∉ A)
    (hboundary : ∀ v ∈ A, ∀ w, w ∉ A → G.Adj v w → v ∈ S) : A ⊆ S := by
  intro v hv
  by_contra hvS
  obtain ⟨w, hw⟩ := hout
  have hwS : w ∉ S := fun hs => hw (hSA hs)
  let H := G.induce {v | v ∉ S}
  have hr := (h.2 S hS) (⟨v,hvS⟩ : {v | v ∉ S}) ⟨w,hwS⟩
  obtain ⟨p⟩ := hr
  have hp : ∀ {a b : {v | v ∉ S}}, H.Walk a b → a.val ∈ A → b.val ∈ A := by
    intro a b p
    induction p with
    | nil => exact id
    | @cons a z b haz p ih =>
      intro ha
      apply ih
      by_contra hz
      exact a.property (hboundary a.val ha z.val hz haz)
  exact hw (hp p hv)

end
end Barnette

end OAI

namespace OAI

/-! Cuts, simplicity, and connectivity of finite oriented networks. -/

namespace Barnette.Network
noncomputable section
open scoped Classical
variable {V E : Type*} [Fintype V] [Fintype E] (N : Network V E)

def cut (A : Finset V) : Finset E := Finset.univ.filter fun e =>
  (N.tail e ∈ A ∧ N.head e ∉ A) ∨ (N.head e ∈ A ∧ N.tail e ∉ A)

omit [Fintype V] in
@[simp] lemma mem_cut (A : Finset V) (e : E) : e ∈ N.cut A ↔
    (N.tail e ∈ A ∧ N.head e ∉ A) ∨ (N.head e ∈ A ∧ N.tail e ∉ A) := by
  simp [cut]

@[simp] lemma cut_compl (A : Finset V) : N.cut Aᶜ = N.cut A := by
  ext e
  simp only [mem_cut, Finset.mem_compl]
  tauto

lemma region_card_le_cut (h : ThreeVertexConnected N.graph)
    (A : Finset V) (hout : ∃ w, w ∉ A) (hc : (N.cut A).card ≤ 2) :
    A.card ≤ (N.cut A).card := by
  let p : E → V := fun e => if N.tail e ∈ A then N.tail e else N.head e
  let S := (N.cut A).image p
  have hS : S.card ≤ 2 := (Finset.card_image_le).trans hc
  have hSA : S ⊆ A := by
    intro v hv
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hv
    rcases (N.mem_cut A e).mp he with ⟨ht,hh⟩ | ⟨hh,ht⟩
    · simpa only [p, if_pos ht] using ht
    · simpa only [p, if_neg ht] using hh
  have hsubset : A ⊆ S := by
    apply boundary_cover_of_threeConnected h A S hS hSA hout
    intro v hv w hw hvw
    obtain ⟨_, e, he⟩ := hvw
    apply Finset.mem_image.mpr
    rcases he with ⟨ht,hh⟩ | ⟨ht,hh⟩
    · refine ⟨e, (N.mem_cut A e).mpr (Or.inl ?_), ?_⟩
      · simpa only [ht,hh] using And.intro hv hw
      · simp only [p, ht, hv, ite_true]
    · refine ⟨e, (N.mem_cut A e).mpr (Or.inr ?_), ?_⟩
      · simpa only [ht,hh] using And.intro hv hw
      · simp only [p, ht, hh, hw, ite_false]
  exact (Finset.card_le_card hsubset).trans Finset.card_image_le

lemma cut_card_three (h : ThreeVertexConnected N.graph)
    (hV : 5 ≤ Fintype.card V) (A : Finset V) (hin : A.Nonempty)
    (hout : ∃ w, w ∉ A) : 3 ≤ (N.cut A).card := by
  by_contra hc
  have hc' : (N.cut A).card ≤ 2 := by omega
  have ha := N.region_card_le_cut h A hout hc'
  have hccompl : (N.cut Aᶜ).card ≤ 2 := by simpa only [cut_compl] using hc'
  have hb := N.region_card_le_cut h Aᶜ (by
    obtain ⟨v,hv⟩ := hin; exact ⟨v, by simpa only [Finset.mem_compl, not_not] using hv⟩) hccompl
  rw [cut_compl] at hb
  have he := Finset.card_add_card_compl A
  omega

lemma gradient_small_support (h : ThreeVertexConnected N.graph)
    (hV : 5 ≤ Fintype.card V) (f : V → ℝ) (s : Finset E) (hs : s.card ≤ 2)
    (hf : ∀ e, e ∉ s → N.gradient f e = 0) : N.gradient f = 0 := by
  ext e
  by_contra he
  have hne : f (N.head e) ≠ f (N.tail e) := by
    simpa only [gradient_apply, Pi.zero_apply, sub_eq_zero] using he
  let A := Finset.univ.filter fun v => f v = f (N.tail e)
  have hin : A.Nonempty := ⟨N.tail e, by simp [A]⟩
  have hout : ∃ w, w ∉ A := ⟨N.head e, by simp [A, hne]⟩
  have hsub : N.cut A ⊆ s := by
    intro k hk
    by_contra hks
    have hg : f (N.head k) = f (N.tail k) := sub_eq_zero.mp (hf k hks)
    rcases (N.mem_cut A k).mp hk with ⟨ht,hh⟩ | ⟨hh,ht⟩
    · apply hh; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      exact hg.trans ht
    · apply ht; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
      exact hg.symm.trans hh
  have h₁ := N.cut_card_three h hV A hin hout
  have h₂ := Finset.card_le_card hsub
  omega

end
end Barnette.Network

namespace Barnette.Network
noncomputable section
open scoped Classical
variable {V E : Type*} (N : Network V E)

structure Simple : Prop where
  loopless : ∀ e, N.tail e ≠ N.head e
  pair_injective : Function.Injective (fun e => s(N.tail e, N.head e))

def basisVec (e : E) : E → ℝ := fun k => if k = e then 1 else 0

variable [Fintype V] [Fintype E]
omit [Fintype V] in
lemma boundary_basis (e : E) : N.boundary (basisVec e) = fun v => N.incidence v e := by
  ext v
  rw [boundary_apply, Finset.sum_eq_single e]
  · simp [basisVec, incidence]
  · intro k _ hke; simp [basisVec, hke]
  · simp

variable {F : Type*} [Fintype F] (D : Network F E)

omit [Fintype F] in

theorem Duality.simple_dual (h : N.Duality D)
    (h3 : ThreeVertexConnected N.graph) (hV : 5 ≤ Fintype.card V) : D.Simple := by
  have lift_zero (x : E → ℝ) (hx : D.boundary x = 0)
      (s : Finset E) (hs : s.card ≤ 2) (hxs : ∀ e, e ∉ s → x e = 0) : x = 0 := by
    have hx' : x ∈ N.gradient.range := by rw [← h.dual_cycles_eq_cuts]; exact hx
    obtain ⟨f,hf⟩ := hx'
    rw [← hf]
    exact N.gradient_small_support h3 hV f s hs (by simpa only [hf] using hxs)
  refine ⟨?_, ?_⟩
  · intro e he
    have hz : D.boundary (basisVec e) = 0 := by
      rw [D.boundary_basis]
      ext v
      simp [incidence, he]
    have hzero := lift_zero (basisVec e) hz {e} (by simp) (by
      intro k hk; simp only [Finset.mem_singleton] at hk; simp [basisVec, hk])
    have hh := congrFun hzero e
    norm_num [basisVec] at hh
  · intro e f hef
    by_contra hne
    rcases Sym2.eq_iff.mp hef with ⟨ht,hh⟩ | ⟨ht,hh⟩
    · have hz : D.boundary (basisVec e - basisVec f) = 0 := by
        rw [map_sub, D.boundary_basis, D.boundary_basis]
        ext v
        simp [incidence, ht, hh]
      have hzero := lift_zero (basisVec e - basisVec f) hz {e,f}
        (by simpa using Finset.card_insert_le e ({f} : Finset E))
        (by intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
            simp [basisVec, hk.1, hk.2])
      have hv := congrFun hzero e
      norm_num [basisVec, hne] at hv
    · have hz : D.boundary (basisVec e + basisVec f) = 0 := by
        rw [map_add, D.boundary_basis, D.boundary_basis]
        ext v
        dsimp [incidence]
        rw [ht, hh]
        ring
      have hzero := lift_zero (basisVec e + basisVec f) hz {e,f}
        (by simpa using Finset.card_insert_le e ({f} : Finset E))
        (by intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
            simp [basisVec, hk.1, hk.2])
      have hv := congrFun hzero e
      norm_num [basisVec, hne] at hv

end
end Barnette.Network
namespace Barnette.Network
noncomputable section
open scoped Classical
variable {V E : Type*} [Fintype V] [Fintype E] (N : Network V E)

omit [Fintype V] [Fintype E] in
def Incident (e : E) (v : V) : Prop := N.tail e = v ∨ N.head e = v

omit [Fintype V] [Fintype E] in
lemma incident_iff_mem_pair (e : E) (v : V) :
    N.Incident e v ↔ v ∈ s(N.tail e, N.head e) := by
  simp only [Incident, Sym2.mem_iff]
  tauto

omit [Fintype V] [Fintype E] in
lemma pair_eq_of_incident {e : E} {v w : V} (hne : v ≠ w)
    (hv : N.Incident e v) (hw : N.Incident e w) : s(N.tail e,N.head e) = s(v,w) := by
  rcases hv with ht | hh <;> rcases hw with ht' | hh'
  · exact (hne (ht.symm.trans ht')).elim
  · rw [ht,hh']
  · rw [ht',hh,Sym2.eq_swap]
  · exact (hne (hh.symm.trans hh')).elim

omit [Fintype V] [Fintype E] in
lemma Simple.incident_other (h : N.Simple) {e : E} {v : V} (hi : N.Incident e v) :
    ∃ w, v ≠ w ∧ s(N.tail e,N.head e) = s(v,w) := by
  rcases hi with ht | hh
  · exact ⟨N.head e, ht ▸ h.loopless e, by rw [ht]⟩
  · exact ⟨N.tail e, hh ▸ (h.loopless e).symm, by rw [hh,Sym2.eq_swap]⟩

def flowSupport (_N : Network V E) (x : E → ℝ) : Finset E := Finset.univ.filter fun e => x e ≠ 0

omit [Fintype V] in
@[simp] lemma mem_flowSupport (x : E → ℝ) (e : E) :
    e ∈ N.flowSupport x ↔ x e ≠ 0 := by simp [flowSupport]

omit [Fintype V] in

lemma flow_no_leaf (hN : N.Simple) (x : E → ℝ) (hx : N.boundary x = 0)
    {e : E} {v : V} (he : x e ≠ 0) (hev : N.Incident e v) :
    ∃ f, f ≠ e ∧ x f ≠ 0 ∧ N.Incident f v := by
  by_contra hn
  have other (f : E) (hfe : f ≠ e) :
      (if N.head f = v then x f else 0) - (if N.tail f = v then x f else 0) = 0 := by
    by_cases hxf : x f = 0
    · simp [hxf]
    · have hif : ¬N.Incident f v := fun hf => hn ⟨f,hfe,hxf,hf⟩
      have hh : N.head f ≠ v := fun h => hif (Or.inr h)
      have ht : N.tail f ≠ v := fun h => hif (Or.inl h)
      simp [hh,ht]
  have hz := congrFun hx v
  rw [boundary_apply, Finset.sum_eq_single e] at hz
  · rcases hev with ht | hh
    · have hh : N.head e ≠ v := fun hh => (hN.loopless e) (ht.trans hh.symm)
      simp only [hh, ht, ite_false, ite_true, zero_sub, Pi.zero_apply, neg_eq_zero] at hz
      exact he hz
    · have ht : N.tail e ≠ v := fun ht => (hN.loopless e) (ht.trans hh.symm)
      simp only [hh, ht, ite_false, ite_true, sub_zero, Pi.zero_apply] at hz
      exact he hz
  · intro f _ hfe; exact other f hfe
  · simp

structure Triangle (s : Finset E) where
  corner : Fin 3 → V
  corner_injective : Function.Injective corner
  edge : Fin 3 → E
  edge_injective : Function.Injective edge
  edge_range : Finset.univ.image edge = s
  edge_ends : ∀ i, s(N.tail (edge i), N.head (edge i)) = s(corner i, corner (i+1))

omit [Fintype V] in

theorem triangle_of_flow (hN : N.Simple) (x : E → ℝ) (hx : N.boundary x = 0)
    (hs : (N.flowSupport x).card = 3) : Nonempty (N.Triangle (N.flowSupport x)) := by
  let s := N.flowSupport x
  have hspos : s.Nonempty := Finset.card_pos.mp (by dsimp [s]; omega)
  obtain ⟨e,he⟩ := hspos
  have hxe : x e ≠ 0 := (N.mem_flowSupport x e).mp he
  let a := N.tail e
  let b := N.head e
  have hab : a ≠ b := hN.loopless e
  obtain ⟨f,hfe,hxf,hfa⟩ := N.flow_no_leaf hN x hx hxe (Or.inl rfl)
  have hf : f ∈ s := (N.mem_flowSupport x f).mpr hxf
  obtain ⟨c,hac,hfc⟩ := hN.incident_other N hfa
  have hbc : b ≠ c := by
    intro hbc
    have hef : e = f := hN.pair_injective (by dsimp [a,b] at hfc ⊢; rw [hfc, ← hbc])
    exact hfe hef.symm
  have hferase : f ∈ s.erase e := Finset.mem_erase.mpr ⟨hfe,hf⟩
  have hrest : ((s.erase e).erase f).card = 1 := by
    rw [Finset.card_erase_of_mem hferase, Finset.card_erase_of_mem he]
    dsimp [s]; omega
  obtain ⟨g,hg⟩ := Finset.card_eq_one.mp hrest
  have hsEq : s = {e,f,g} := by
    calc s = insert e (s.erase e) := (Finset.insert_erase he).symm
         _ = insert e (insert f ((s.erase e).erase f)) := by rw [Finset.insert_erase hferase]
         _ = _ := by rw [hg]
  have hgmem : g ∈ (s.erase e).erase f := by rw [hg]; simp
  obtain ⟨hgf,hge,hgs⟩ := by
    simpa only [Finset.mem_erase, and_assoc] using hgmem
  have fnotb : ¬N.Incident f b := by
    rw [N.incident_iff_mem_pair, hfc]
    simp only [Sym2.mem_iff]
    exact fun h => h.elim (fun h => hab h.symm) hbc
  have enotc : ¬N.Incident e c := by
    rw [N.incident_iff_mem_pair]
    show ¬(c ∈ s(a,b))
    simp only [Sym2.mem_iff]
    exact fun h => h.elim (fun h => hac h.symm) (fun h => hbc h.symm)
  have hgb : N.Incident g b := by
    obtain ⟨k,hke,hxk,hkb⟩ := N.flow_no_leaf hN x hx hxe (Or.inr rfl)
    have hk : k ∈ s := (N.mem_flowSupport x k).mpr hxk
    rw [hsEq] at hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl
    · exact (hke rfl).elim
    · exact (fnotb hkb).elim
    · exact hkb
  have hgc : N.Incident g c := by
    have hfc' : N.Incident f c := (N.incident_iff_mem_pair f c).mpr (by rw [hfc]; simp)
    obtain ⟨k,hkf,hxk,hkc⟩ := N.flow_no_leaf hN x hx hxf hfc'
    have hk : k ∈ s := (N.mem_flowSupport x k).mpr hxk
    rw [hsEq] at hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl
    · exact (enotc hkc).elim
    · exact (hkf rfl).elim
    · exact hkc
  have hgend := N.pair_eq_of_incident hbc hgb hgc
  refine ⟨{
    corner := ![a,b,c]
    corner_injective := ?_
    edge := ![e,g,f]
    edge_injective := ?_
    edge_range := ?_
    edge_ends := ?_ }⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp at hij <;> first | rfl | exact (hab hij).elim | exact (hab hij.symm).elim | exact (hac hij).elim | exact (hac hij.symm).elim | exact (hbc hij).elim | exact (hbc hij.symm).elim
  · intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp at hij <;> first | rfl | exact (hge hij).elim | exact (hge hij.symm).elim | exact (hfe hij).elim | exact (hfe hij.symm).elim | exact (hgf hij).elim | exact (hgf hij.symm).elim
  · change Finset.univ.image ![e,g,f] = s
    rw [hsEq]
    ext k
    simp [Fin.exists_fin_succ]
    tauto
  · intro i
    fin_cases i
    · rfl
    · exact hgend
    · change s(N.tail f, N.head f) = s(c,a)
      exact hfc.trans Sym2.eq_swap

end
end Barnette.Network

end OAI

namespace OAI

/-! Minimal flow circuits, triangular faces, and simple cycle coordinates. -/

namespace Barnette.Network
noncomputable section
open scoped Classical
variable {V E F : Type*} [Fintype V] [Fintype E] [Fintype F]
  (N : Network V E) (D : Network F E)

structure FlowCircuit (x : E → ℝ) : Prop where
  conserved : N.boundary x = 0
  nonzero : x ≠ 0
  minimal : ∀ y, N.boundary y = 0 → N.flowSupport y ⊆ N.flowSupport x →
    y = 0 ∨ N.flowSupport y = N.flowSupport x

omit [Fintype V] in
lemma flowSupport_eq_empty_iff (x : E → ℝ) : N.flowSupport x = ∅ ↔ x = 0 := by
  simp only [Finset.eq_empty_iff_forall_notMem, mem_flowSupport, not_not,
    funext_iff, Pi.zero_apply]

omit [Fintype V] [Fintype F] in
lemma Duality.dual_conserved_gradient (h : N.Duality D) (f : V → ℝ) :
    D.boundary (N.gradient f) = 0 := by
  have hh : N.gradient f ∈ N.gradient.range := ⟨f,rfl⟩
  rwa [← h.dual_cycles_eq_cuts] at hh

omit [Fintype V] [Fintype F] in
lemma Duality.gradient_of_dual_conserved (h : N.Duality D) {x : E → ℝ}
    (hx : D.boundary x = 0) : ∃ f, N.gradient f = x := by
  have hh : x ∈ D.boundary.ker := hx
  rwa [h.dual_cycles_eq_cuts] at hh

omit [Fintype V] [Fintype F] in

theorem Duality.circuit_two_levels (h : N.Duality D) (x : E → ℝ)
    (hx : D.FlowCircuit x) (f : V → ℝ) (hf : N.gradient f = x)
    {e : E} (he : x e ≠ 0) :
    ∀ v, f v = f (N.tail e) ∨ f v = f (N.head e) := by
  have he' : f (N.head e) ≠ f (N.tail e) := by
    simpa only [← hf, gradient_apply, sub_ne_zero] using he
  intro v
  by_contra hv
  obtain ⟨hvt,hvh⟩ := not_or.mp hv
  let g : V → ℝ := fun w => if f w = f v then 1 else 0
  have hgsub : D.flowSupport (N.gradient g) ⊆ D.flowSupport x := by
    intro k hk
    apply (D.mem_flowSupport x k).mpr
    intro hxk
    have hfk : f (N.head k) = f (N.tail k) := by
      apply sub_eq_zero.mp
      simpa only [← hf, gradient_apply] using hxk
    have hgk : N.gradient g k = 0 := by simp only [gradient_apply, g, hfk, sub_self]
    exact (D.mem_flowSupport _ k).mp hk hgk
  have hg : N.gradient g ≠ 0 := by
    intro hg
    have hh := N.gradient_zero_reachable hg (h.connected v (N.tail e))
    have htv : f (N.tail e) ≠ f v := Ne.symm hvt
    norm_num [g,htv] at hh
  have hgs := (hx.minimal (N.gradient g) (h.dual_conserved_gradient N D g) hgsub).resolve_left hg
  have hek : N.gradient g e ≠ 0 := (D.mem_flowSupport _ e).mp (by
    rw [hgs]; exact (D.mem_flowSupport _ e).mpr he)
  have htv : f (N.tail e) ≠ f v := Ne.symm hvt
  have hhv : f (N.head e) ≠ f v := Ne.symm hvh
  exact hek (by simp [gradient_apply, g, htv, hhv])

omit [Fintype F] in

theorem Duality.circuit_cut (h : N.Duality D) (x : E → ℝ)
    (hx : D.FlowCircuit x) (root : V) :
    ∃ (A : Finset V) (c : ℝ), A.Nonempty ∧ root ∉ A ∧ c ≠ 0 ∧
      x = c • N.gradient (fun v => if v ∈ A then 1 else 0) ∧
      N.cut A = D.flowSupport x := by
  obtain ⟨f,hf⟩ := h.gradient_of_dual_conserved N D hx.conserved
  obtain ⟨e,he⟩ : ∃ e, x e ≠ 0 := by
    by_contra hn
    apply hx.nonzero
    ext e
    exact not_not.mp (fun he => hn ⟨e,he⟩)
  have he' : f (N.head e) ≠ f (N.tail e) := by
    simpa only [← hf, gradient_apply, sub_ne_zero] using he
  have hall := h.circuit_two_levels N D x hx f hf he
  let a := f root
  let b := if a = f (N.tail e) then f (N.head e) else f (N.tail e)
  have hab : b ≠ a := by
    dsimp [b,a]
    split_ifs with ha
    · rw [ha]; exact he'
    · exact Ne.symm ha
  have hlevels (v : V) : f v = a ∨ f v = b := by
    dsimp [b,a] at ⊢
    rcases hall root with ht | hh
    · rw [if_pos ht,ht]; exact hall v
    · have ht : f root ≠ f (N.tail e) := hh ▸ he'
      rw [if_neg ht,hh]
      exact (hall v).symm
  have hb : ∃ v, f v = b := by
    dsimp [b]
    split_ifs
    · exact ⟨N.head e,rfl⟩
    · exact ⟨N.tail e,rfl⟩
  let A := Finset.univ.filter fun v => f v = b
  have fform (v : V) : f v = a + (b-a) * (if v ∈ A then 1 else 0) := by
    rcases hlevels v with hv | hv
    · have hvA : v ∉ A := by simp [A,hv,Ne.symm hab]
      simp [hvA,hv]
    · have hvA : v ∈ A := by simp [A,hv]
      simp [hvA,hv]
  refine ⟨A,b-a,?_,?_,sub_ne_zero.mpr hab,?_,?_⟩
  · obtain ⟨v,hv⟩ := hb; exact ⟨v,by simp [A,hv]⟩
  · simp [A,show f root = a from rfl, Ne.symm hab]
  · rw [← hf]
    ext k
    simp only [gradient_apply, Pi.smul_apply, smul_eq_mul]
    rw [fform (N.head k), fform (N.tail k)]
    ring
  · ext k
    simp only [mem_cut, mem_flowSupport, ← hf, gradient_apply, sub_ne_zero]
    rw [fform (N.head k), fform (N.tail k)]
    by_cases ht : N.tail k ∈ A <;> by_cases hh : N.head k ∈ A <;>
      simp [ht,hh,hab,Ne.symm hab]

end
end Barnette.Network
namespace Barnette.Network
noncomputable section
open scoped Classical
variable {V E F : Type*} [Fintype V] [Fintype E] [Fintype F]
  (N : Network V E) (D : Network F E)

omit [Fintype V] in
def star (v : V) : Finset E := Finset.univ.filter fun e => N.Incident e v

omit [Fintype V] in
@[simp] lemma mem_star (e : E) (v : V) : e ∈ N.star v ↔ N.Incident e v := by
  simp [star]

omit [Fintype V] in
def otherEnd (e : E) (v : V) : V := if N.tail e = v then N.head e else N.tail e

omit [Fintype V] [Fintype E] in
lemma otherEnd_spec (h : N.Simple) {e : E} {v : V} (hi : N.Incident e v) :
    v ≠ N.otherEnd e v ∧ s(N.tail e,N.head e) = s(v,N.otherEnd e v) := by
  rcases hi with ht | hh
  · rw [otherEnd,if_pos ht]
    exact ⟨ht ▸ h.loopless e, by rw [ht]⟩
  · by_cases ht : N.tail e = v
    · exact (h.loopless e (ht.trans hh.symm)).elim
    · rw [otherEnd,if_neg ht]
      exact ⟨hh ▸ (h.loopless e).symm, by rw [hh,Sym2.eq_swap]⟩

omit [Fintype V] [Fintype E] in
lemma otherEnd_adj (h : N.Simple) {e : E} {v : V} (hi : N.Incident e v) :
    N.graph.Adj v (N.otherEnd e v) := by
  obtain ⟨hne,he⟩ := N.otherEnd_spec h hi
  exact ⟨hne,e,Sym2.eq_iff.mp he⟩

lemma card_star (h : N.Simple) (v : V) : (N.star v).card = N.graph.degree v := by
  let f : {e // e ∈ N.star v} → N.graph.neighborSet v := fun e =>
    ⟨N.otherEnd e.val v, N.otherEnd_adj h ((N.mem_star _ _).mp e.property)⟩
  have hf : Function.Bijective f := by
    constructor
    · intro e k hek
      apply Subtype.ext
      apply h.pair_injective
      change s(N.tail e.val, N.head e.val) = s(N.tail k.val, N.head k.val)
      rw [(N.otherEnd_spec h ((N.mem_star _ _).mp e.property)).2,
        (N.otherEnd_spec h ((N.mem_star _ _).mp k.property)).2]
      exact congrArg (fun w => s(v,w)) (congrArg Subtype.val hek)
    · intro w
      obtain ⟨hne,e,he⟩ := w.property
      have hi : N.Incident e v := he.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)
      refine ⟨⟨e,(N.mem_star _ _).mpr hi⟩,Subtype.ext ?_⟩
      change N.otherEnd e v = w.val
      rcases he with ⟨ht,hh⟩ | ⟨ht,hh⟩
      · simp only [otherEnd,ht,ite_true,hh]
      · have ht' : N.tail e ≠ v := by rw [ht]; exact hne.symm
        rw [otherEnd,if_neg ht',ht]
  have hh := Fintype.card_congr (Equiv.ofBijective f hf)
  simpa only [Fintype.card_coe, SimpleGraph.card_neighborSet_eq_degree] using hh

omit [Fintype V] [Fintype F] in
lemma gradient_indicator_support (h : N.Simple) (v : V) :
    D.flowSupport (N.gradient (fun w => if w = v then 1 else 0)) = N.star v := by
  ext e
  simp only [mem_flowSupport, mem_star, gradient_apply, Incident]
  have hne := h.loopless e
  by_cases ht : N.tail e = v <;> by_cases hh : N.head e = v <;> simp [ht,hh] at *

omit [Fintype F] in

theorem Duality.cubic_face_triangles (h : N.Duality D) (hN : N.Simple)
    (h3 : ThreeVertexConnected N.graph) (hV : 5 ≤ Fintype.card V)
    (hc : N.graph.IsRegularOfDegree 3) : ∀ v, Nonempty (D.Triangle (N.star v)) := by
  intro v
  have hD := h.simple_dual N D h3 hV
  have hx := h.dual_conserved_gradient N D (fun w => if w = v then 1 else 0)
  have hs : (D.flowSupport (N.gradient (fun w => if w = v then 1 else 0))).card = 3 := by
    rw [N.gradient_indicator_support D hN, N.card_star hN, hc v]
  simpa only [N.gradient_indicator_support D hN] using D.triangle_of_flow hD _ hx hs

end
end Barnette.Network
namespace Barnette

open Fin.NatCast

theorem cyclic_propagation {n : ℕ} [NeZero n] (P : Fin n → Prop)
    (hstep : ∀ i, P (i + 1) → P i) {q : Fin n} (hq : P q) : ∀ i, P i := by
  have h : ∀ k : ℕ, P (q - (k : Fin n)) := by
    intro k
    induction k with
    | zero => simpa using hq
    | succ k hk =>
      apply hstep (q - ((k + 1 : ℕ) : Fin n))
      simpa only [Nat.cast_add, Nat.cast_one, sub_add_eq_sub_sub, sub_add_cancel] using hk
  intro i
  simpa only [Fin.cast_val_eq_self, sub_sub_cancel] using h (q - i).val

theorem cyclic_two_ne_zero (n : ℕ) : (2 : Fin (n + 3)) ≠ 0 := by
  intro h
  have := congrArg Fin.val h
  simp [Nat.mod_eq_of_lt (show 2 < n + 3 by omega)] at this

structure CycleCoordinates {V : Type*} (G : SimpleGraph V) where
  n : ℕ
  vertex : Fin (n + 3) ↪ V
  adjacent : ∀ i, G.Adj (vertex i) (vertex (i + 1))

namespace CycleCoordinates

variable {V : Type*} {G : SimpleGraph V} (C : CycleCoordinates G)

theorem edge_indices_unique (i j : Fin (C.n + 3))
    (h : (C.vertex i = C.vertex j ∧ C.vertex (i + 1) = C.vertex (j + 1)) ∨
      (C.vertex i = C.vertex (j + 1) ∧ C.vertex (i + 1) = C.vertex j)) : i = j := by
  rcases h with h | h
  · exact C.vertex.injective h.1
  · have hi := C.vertex.injective h.1
    have hj := C.vertex.injective h.2
    have hh : (2 : Fin (C.n + 3)) = 0 := by
      have : j + (1 + 1) = j + 0 := by simpa [hi, add_assoc] using hj
      simpa only [show (1 : Fin (C.n + 3)) + 1 = 2 by
        apply Fin.ext
        simp [Fin.val_add, Nat.mod_eq_of_lt (show 2 < C.n + 3 by omega)]] using (add_left_cancel this)
    exact (cyclic_two_ne_zero C.n hh).elim

end CycleCoordinates
end Barnette

namespace Barnette.Network
noncomputable section
open scoped Classical
variable {V E : Type*} [Fintype V] [Fintype E]
  (N : Network V E) (C : Barnette.CycleCoordinates N.graph)

omit [Fintype V] [Fintype E] in
def cycleEdge (i : Fin (C.n+3)) : E := (C.adjacent i).2.choose

omit [Fintype V] [Fintype E] in
lemma cycleEdge_ends (i : Fin (C.n+3)) :
    s(N.tail (N.cycleEdge C i),N.head (N.cycleEdge C i)) = s(C.vertex i,C.vertex (i+1)) :=
  Sym2.eq_iff.mpr (C.adjacent i).2.choose_spec

omit [Fintype V] [Fintype E] in
lemma cycleEdge_injective : Function.Injective (N.cycleEdge C) := by
  intro i j hij
  apply C.edge_indices_unique i j
  apply Sym2.eq_iff.mp
  rw [← N.cycleEdge_ends C i, ← N.cycleEdge_ends C j, hij]

omit [Fintype V] [Fintype E] in
lemma cycleEdge_incident (i : Fin (C.n+3)) (v : V) :
    N.Incident (N.cycleEdge C i) v ↔ v = C.vertex i ∨ v = C.vertex (i+1) := by
  rw [N.incident_iff_mem_pair, N.cycleEdge_ends]
  exact Sym2.mem_iff

omit [Fintype V] [Fintype E] in
def cycleEdges : Finset E := Finset.univ.image (N.cycleEdge C)

omit [Fintype V] [Fintype E] in
@[simp] lemma mem_cycleEdges (e : E) : e ∈ N.cycleEdges C ↔ ∃ i, N.cycleEdge C i = e := by
  simp [cycleEdges]

omit [Fintype V] in

lemma cycle_support_minimal (hN : N.Simple) (y : E → ℝ) (hy : N.boundary y = 0)
    (hsub : N.flowSupport y ⊆ N.cycleEdges C) (hne : y ≠ 0) :
    N.flowSupport y = N.cycleEdges C := by
  have hs : (N.flowSupport y).Nonempty := Finset.nonempty_iff_ne_empty.mpr (by
    exact fun h => hne ((N.flowSupport_eq_empty_iff y).mp h))
  obtain ⟨e,he⟩ := hs
  obtain ⟨q,hq⟩ := (N.mem_cycleEdges C e).mp (hsub he)
  have hq' : y (N.cycleEdge C q) ≠ 0 := by rw [hq]; exact (N.mem_flowSupport _ _).mp he
  have hall : ∀ i, y (N.cycleEdge C i) ≠ 0 := by
    apply Barnette.cyclic_propagation (fun i => y (N.cycleEdge C i) ≠ 0) _ hq'
    intro i hi
    have hv : N.Incident (N.cycleEdge C (i+1)) (C.vertex (i+1)) :=
      (N.cycleEdge_incident C _ _).mpr (Or.inl rfl)
    obtain ⟨f,hfe,hyf,hfv⟩ := N.flow_no_leaf hN y hy hi hv
    obtain ⟨j,rfl⟩ := (N.mem_cycleEdges C f).mp (hsub ((N.mem_flowSupport y f).mpr hyf))
    rcases (N.cycleEdge_incident C j _).mp hfv with hj | hj
    · have hj' := C.vertex.injective hj
      exact (hfe (congrArg (N.cycleEdge C) hj'.symm)).elim
    · have hj' := add_right_cancel (C.vertex.injective hj)
      simpa only [← hj'] using hyf
  apply Finset.Subset.antisymm hsub
  intro e he
  obtain ⟨i,rfl⟩ := (N.mem_cycleEdges C e).mp he
  exact (N.mem_flowSupport y _).mpr (hall i)

omit [Fintype V] in
lemma flowCircuit_of_cycle (hN : N.Simple) (x : E → ℝ)
    (hx : N.boundary x = 0) (hs : N.flowSupport x = N.cycleEdges C) : N.FlowCircuit x := by
  have hcs : (N.cycleEdges C).Nonempty := ⟨N.cycleEdge C 0, by simp⟩
  refine ⟨hx,?_,?_⟩
  · intro hz; subst x
    have he := (N.flowSupport_eq_empty_iff 0).mpr rfl
    rw [he] at hs
    exact hcs.ne_empty hs.symm
  · intro y hy hsub
    by_cases hzero : y = 0
    · exact Or.inl hzero
    · right
      rw [hs] at hsub ⊢
      exact N.cycle_support_minimal C hN y hy hsub hzero

end
end Barnette.Network

end OAI

namespace OAI

/-! Cycle flows, minimal cuts, and connected shores. -/

namespace Barnette.Network
noncomputable section
open scoped Classical
variable {V E : Type*} [Fintype V] [Fintype E]
  (N : Network V E) (C : Barnette.CycleCoordinates N.graph)

omit [Fintype V] [Fintype E] in
def arcSign (e : E) (v : V) : ℝ := if N.tail e = v then 1 else -1

omit [Fintype V] [Fintype E] in
lemma arcSign_ne_zero (e : E) (v : V) : N.arcSign e v ≠ 0 := by
  simp only [arcSign]; split_ifs <;> norm_num

omit [Fintype V] in
lemma boundary_directed_unit {e : E} {v w : V} (hne : v ≠ w)
    (he : s(N.tail e,N.head e) = s(v,w)) :
    N.boundary (N.arcSign e v • basisVec e) =
      fun z => (if z = w then 1 else 0) - (if z = v then 1 else 0) := by
  rw [map_smul, N.boundary_basis]
  ext z
  rcases Sym2.eq_iff.mp he with ⟨ht,hh⟩ | ⟨ht,hh⟩
  · simp only [Pi.smul_apply, smul_eq_mul, incidence, arcSign, ht, hh, ite_true, one_mul]
    congr 1 <;> simp only [eq_comm]
  · have htv : N.tail e ≠ v := by rw [ht]; exact hne.symm
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [arcSign, if_neg htv]
    simp only [incidence, ht, hh, neg_one_mul, neg_sub]
    congr 1 <;> simp only [eq_comm]

omit [Fintype V] [Fintype E] in
def cycleFlow : E → ℝ :=
  ∑ i, N.arcSign (N.cycleEdge C i) (C.vertex i) • basisVec (N.cycleEdge C i)

omit [Fintype V] in
lemma cycleFlow_conserved : N.boundary (N.cycleFlow C) = 0 := by
  rw [cycleFlow,map_sum]
  have hi (i : Fin (C.n+3)) :
      N.boundary (N.arcSign (N.cycleEdge C i) (C.vertex i) • basisVec (N.cycleEdge C i)) =
        fun z => (if z = C.vertex (i+1) then 1 else 0) - (if z = C.vertex i then 1 else 0) :=
    N.boundary_directed_unit (C.adjacent i).ne (N.cycleEdge_ends C i)
  simp_rw [hi]
  ext z
  simp only [Finset.sum_apply, Pi.zero_apply, Finset.sum_sub_distrib]
  apply sub_eq_zero.mpr
  exact Equiv.sum_comp (Equiv.addRight (1 : Fin (C.n+3))) (fun i => if z = C.vertex i then (1:ℝ) else 0)

omit [Fintype V] [Fintype E] in
lemma cycleFlow_apply_edge (i : Fin (C.n+3)) :
    N.cycleFlow C (N.cycleEdge C i) = N.arcSign (N.cycleEdge C i) (C.vertex i) := by
  simp only [cycleFlow, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basisVec]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    have hne : N.cycleEdge C i ≠ N.cycleEdge C j := fun h => hji ((N.cycleEdge_injective C h).symm)
    simp [hne]
  · simp

omit [Fintype V] [Fintype E] in
lemma cycleFlow_zero_outside {e : E} (he : e ∉ N.cycleEdges C) : N.cycleFlow C e = 0 := by
  have hi : ∀ i, e ≠ N.cycleEdge C i := by
    intro i h
    apply he
    exact (N.mem_cycleEdges C e).mpr ⟨i,h.symm⟩
  simp only [cycleFlow, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basisVec, hi,
    ite_false, mul_zero, Finset.sum_const_zero]

omit [Fintype V] in
lemma cycleFlow_support : N.flowSupport (N.cycleFlow C) = N.cycleEdges C := by
  ext e
  constructor
  · intro he
    by_contra hn
    exact (N.mem_flowSupport _ _).mp he (N.cycleFlow_zero_outside C hn)
  · intro he
    obtain ⟨i,rfl⟩ := (N.mem_cycleEdges C e).mp he
    rw [mem_flowSupport, N.cycleFlow_apply_edge]
    exact N.arcSign_ne_zero _ _

omit [Fintype V] in
lemma cycleFlow_circuit (hN : N.Simple) : N.FlowCircuit (N.cycleFlow C) :=
  N.flowCircuit_of_cycle C hN _ (N.cycleFlow_conserved C) (N.cycleFlow_support C)

end
end Barnette.Network
namespace Barnette.Network
noncomputable section
open scoped Classical
variable {V E F : Type*} [Fintype V] [Fintype E] [Fintype F]
  (N : Network V E) (D : Network F E)

omit [Fintype V] [Fintype F] in
lemma support_cut (A : Finset V) :
    D.flowSupport (N.gradient (fun v => if v ∈ A then 1 else 0)) = N.cut A := by
  ext e
  simp only [mem_flowSupport,mem_cut,gradient_apply]
  by_cases ht : N.tail e ∈ A <;> by_cases hh : N.head e ∈ A <;> simp [ht,hh]

structure Bond (A : Finset V) : Prop where
  nonempty : (N.cut A).Nonempty
  minimal : ∀ B, N.cut B ⊆ N.cut A → N.cut B = ∅ ∨ N.cut B = N.cut A

omit [Fintype V] [Fintype F] in
lemma Duality.bond_of_circuit (h : N.Duality D) (x : E → ℝ) (hx : D.FlowCircuit x)
    (A : Finset V) (hA : N.cut A = D.flowSupport x) : N.Bond A := by
  refine ⟨?_,?_⟩
  · rw [hA]
    apply Finset.nonempty_iff_ne_empty.mpr
    exact fun he => hx.nonzero ((D.flowSupport_eq_empty_iff x).mp he)
  · intro B hB
    let y := N.gradient (fun v => if v ∈ B then 1 else 0)
    have hy : D.flowSupport y = N.cut B := N.support_cut D B
    have hys : D.flowSupport y ⊆ D.flowSupport x := by rwa [hy,← hA]
    rcases hx.minimal y (h.dual_conserved_gradient N D _) hys with hzero | heq
    · left
      rw [← hy]
      exact (D.flowSupport_eq_empty_iff y).mpr hzero
    · right
      rwa [hy,← hA] at heq

omit [Fintype V] in
lemma cuts_equal_subset (h : N.graph.Connected) {A B : Finset V} (hBA : B ⊆ A)
    (hout : ∃ v, v ∉ A) (hc : N.cut B = N.cut A) : B = A := by
  let f : V → ℝ := fun v => (if v ∈ A then 1 else 0) - (if v ∈ B then 1 else 0)
  have hf : N.gradient f = 0 := by
    ext e
    have he := Finset.ext_iff.mp hc e
    simp only [mem_cut] at he
    have ht := hBA (x := N.tail e)
    have hh := hBA (x := N.head e)
    dsimp only [gradient_apply,f,Pi.zero_apply]
    by_cases hta : N.tail e ∈ A <;> by_cases hha : N.head e ∈ A <;>
      by_cases htb : N.tail e ∈ B <;> by_cases hhb : N.head e ∈ B <;>
      simp_all
  obtain ⟨r,hr⟩ := hout
  have hrB : r ∉ B := fun h => hr (hBA h)
  apply Finset.Subset.antisymm hBA
  intro v hv
  have hh := N.gradient_zero_reachable hf (h r v)
  by_contra hvB
  norm_num [f,hr,hrB,hv,hvB] at hh

omit [Fintype V] in
lemma cut_nonempty (h : N.graph.Connected) (A : Finset V) (hin : A.Nonempty)
    (hout : ∃ v, v ∉ A) : (N.cut A).Nonempty := by
  by_contra hc
  have hc' : N.cut A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hc
  have hf : N.gradient (fun v => if v ∈ A then (1:ℝ) else 0) = 0 := by
    apply (N.flowSupport_eq_empty_iff _).mp
    rwa [N.support_cut N A]
  obtain ⟨v,hv⟩ := hin
  obtain ⟨w,hw⟩ := hout
  have hh := N.gradient_zero_reachable hf (h v w)
  norm_num [hv,hw] at hh

omit [Fintype V] in

lemma Bond.connected_shore (h : N.graph.Connected) {A : Finset V} (hA : N.Bond A)
    (hin : A.Nonempty) (hout : ∃ v, v ∉ A) :
    (N.graph.induce {v | v ∈ A}).Connected := by
  obtain ⟨a,ha⟩ := hin
  let H := N.graph.induce {v | v ∈ A}
  let B := A.filter fun v => ∃ hv : v ∈ A, H.Reachable ⟨a,ha⟩ ⟨v,hv⟩
  have hBA : B ⊆ A := Finset.filter_subset _ _
  have haB : a ∈ B := Finset.mem_filter.mpr ⟨ha,ha,SimpleGraph.Reachable.refl _⟩
  have hsub : N.cut B ⊆ N.cut A := by
    intro e he
    have step {v w : V} (hv : v ∈ B) (hw : w ∈ A) (hvw : N.graph.Adj v w) : w ∈ B := by
      obtain ⟨hvA,hvR⟩ := Finset.mem_filter.mp hv
      obtain ⟨hv',hp⟩ := hvR
      exact Finset.mem_filter.mpr ⟨hw,hw,hp.trans (show H.Adj ⟨v,hv'⟩ ⟨w,hw⟩ from hvw).reachable⟩
    rcases (N.mem_cut B e).mp he with ⟨ht,hh⟩ | ⟨hh,ht⟩
    · apply (N.mem_cut A e).mpr
      refine Or.inl ⟨hBA ht,?_⟩
      intro hha
      have hne : N.tail e ≠ N.head e := fun heq => hh (heq ▸ ht)
      exact hh (step ht hha ⟨hne,e,Or.inl ⟨rfl,rfl⟩⟩)
    · apply (N.mem_cut A e).mpr
      refine Or.inr ⟨hBA hh,?_⟩
      intro hta
      have hne : N.head e ≠ N.tail e := fun heq => ht (heq ▸ hh)
      exact ht (step hh hta ⟨hne,e,Or.inr ⟨rfl,rfl⟩⟩)
  have hBout : ∃ v, v ∉ B := by
    obtain ⟨r,hr⟩ := hout
    exact ⟨r,fun h => hr (hBA h)⟩
  have hc := (hA.minimal B hsub).resolve_left (N.cut_nonempty h B ⟨a,haB⟩ hBout).ne_empty
  have hEq := N.cuts_equal_subset h hBA hout hc
  apply (SimpleGraph.connected_iff_exists_forall_reachable H).mpr
  refine ⟨⟨a,ha⟩,?_⟩
  intro v
  have hvB : v.val ∈ B := by rw [hEq]; exact v.property
  obtain ⟨_,hv,hp⟩ := Finset.mem_filter.mp hvB
  exact hp

lemma Bond.compl {A : Finset V} (hA : N.Bond A) : N.Bond Aᶜ where
  nonempty := by simpa only [cut_compl] using hA.nonempty
  minimal B hB := by
    rw [cut_compl] at hB ⊢
    exact hA.minimal B hB

end
end Barnette.Network
namespace Barnette.Network
noncomputable section
open scoped Classical
variable {V E F : Type*} [Fintype V] [Fintype E] [Fintype F]
  (N : Network V E) (D : Network F E)

omit [Fintype E] [Fintype F] in
lemma Triangle.corner_iff_incident {s : Finset E} (t : D.Triangle s) (v : F) :
    v ∈ Set.range t.corner ↔ ∃ e ∈ s, D.Incident e v := by
  constructor
  · rintro ⟨i,rfl⟩
    refine ⟨t.edge i,?_,?_⟩
    · have hm : t.edge i ∈ Finset.univ.image t.edge := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
      rwa [t.edge_range] at hm
    · rw [D.incident_iff_mem_pair,t.edge_ends]; simp
  · rintro ⟨e,he,hv⟩
    rw [← t.edge_range] at he
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
    rw [D.incident_iff_mem_pair,t.edge_ends,Sym2.mem_iff] at hv
    rcases hv with rfl | rfl
    · exact ⟨i,rfl⟩
    · exact ⟨i+1,rfl⟩

omit [Fintype E] [Fintype F] in
lemma Triangle.clique {s : Finset E} (t : D.Triangle s) {i j : Fin 3} (hij : i ≠ j) :
    D.graph.Adj (t.corner i) (t.corner j) := by
  have hne : t.corner i ≠ t.corner j := fun h => hij (t.corner_injective h)
  have hfin : ∀ i j : Fin 3, i ≠ j → j = i+1 ∨ i = j+1 := by decide
  have h := hfin i j hij
  rcases h with rfl | rfl
  · exact ⟨hne,t.edge i,Sym2.eq_iff.mp (t.edge_ends i)⟩
  · exact ⟨hne,t.edge j,(Sym2.eq_iff.mp (t.edge_ends j)).symm⟩

omit [Fintype E] [Fintype F] in
end
end Barnette.Network
end OAI
namespace OAI

/-! Vertex quotients and connected fibers of incidence networks. -/

namespace Barnette.Network
noncomputable section
variable {V W E K : Type*}
open scoped Classical

def push [Fintype V] (q : V → W) : (V → ℝ) →ₗ[ℝ] (W → ℝ) where
  toFun x w := ∑ v, if q v = w then x v else 0
  map_add' x y := by
    ext w
    simp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v _
    split_ifs <;> simp
  map_smul' c x := by
    ext w
    simp [Finset.mul_sum, mul_ite]

def pull (q : V → W) : (W → ℝ) →ₗ[ℝ] (V → ℝ) :=
  LinearMap.funLeft ℝ ℝ q

@[simp] theorem pull_apply (q : V → W) (f : W → ℝ) (v : V) :
    pull q f v = f (q v) := rfl

@[simp] theorem push_apply [Fintype V] (q : V → W) (x : V → ℝ) (w : W) :
    push q x w = ∑ v, if q v = w then x v else 0 := rfl

def mapVertices (N : Network V E) (q : V → W) : Network W E :=
  ⟨q ∘ N.tail, q ∘ N.head⟩

def restrict (N : Network V E) (j : K → E) : Network V K :=
  ⟨N.tail ∘ j, N.head ∘ j⟩

@[simp] theorem gradient_mapVertices (N : Network V E) (q : V → W) (f : W → ℝ) :
    (N.mapVertices q).gradient f = N.gradient (pull q f) := rfl

@[simp] theorem gradient_restrict (N : Network V E) (j : K → E) (f : V → ℝ) :
    (N.restrict j).gradient f = pull j (N.gradient f) := rfl

variable [Fintype V] [Fintype W] [Fintype E] [Fintype K]

lemma push_adjoint (q : V → W) (x : V → ℝ) (f : W → ℝ) :
    ∑ w, push q x w * f w = ∑ v, x v * pull q f v := by
  classical
  simp only [push_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul]

lemma push_surjective {q : V → W} (hq : Function.Surjective q) :
    Function.Surjective (push q) := by
  classical
  let r := Function.surjInv hq
  have hr : Function.RightInverse r q := Function.rightInverse_surjInv hq
  intro f
  refine ⟨fun v => if h : v ∈ Set.range r then f (q v) else 0, ?_⟩
  ext w
  simp only [push_apply]
  rw [Finset.sum_eq_single (r w)]
  · simp [hr w]
  · intro v _ hv
    by_cases h : v ∈ Set.range r
    · obtain ⟨z, rfl⟩ := h
      have hz : z ≠ w := fun he => hv (congrArg r he)
      simp [hr z, hz]
    · simp [h]
  · simp

omit [Fintype V] [Fintype W] in
lemma pull_injective {q : V → W} (hq : Function.Surjective q) :
    Function.Injective (pull q) := by
  intro f g h
  ext w
  obtain ⟨v, rfl⟩ := hq w
  exact congrFun h v

lemma eq_of_dot_eq (x y : V → ℝ)
    (h : ∀ f : V → ℝ, ∑ v, x v * f v = ∑ v, y v * f v) : x = y := by
  ext v
  have hh := h (fun w => if w = v then 1 else 0)
  simpa only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] using hh

lemma boundary_mapVertices (N : Network V E) (q : V → W) (x : E → ℝ) :
    (N.mapVertices q).boundary x = push q (N.boundary x) := by
  apply eq_of_dot_eq
  intro f
  rw [(N.mapVertices q).boundary_adjoint, N.gradient_mapVertices,
    push_adjoint, N.boundary_adjoint]

lemma boundary_restrict (N : Network V E) (j : K → E) (x : K → ℝ) :
    (N.restrict j).boundary x = N.boundary (push j x) := by
  apply eq_of_dot_eq
  intro f
  rw [(N.restrict j).boundary_adjoint, N.gradient_restrict,
    N.boundary_adjoint, push_adjoint]

omit [Fintype E] in
lemma pull_push_injective {j : K → E} (hj : Function.Injective j) (x : K → ℝ) :
    pull j (push j x) = x := by
  classical
  ext k
  simp [hj.eq_iff]

omit [Fintype E] in
lemma push_eq_zero_outside {j : K → E} (x : K → ℝ) {e : E} (he : e ∉ Set.range j) :
    push j x e = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro k _
  have hk : j k ≠ e := fun h => he ⟨k, h⟩
  simp [hk]

lemma push_pull_subtype (s : Set E) (x : E → ℝ) :
    push (Subtype.val : s → E) (pull Subtype.val x) = fun e => if e ∈ s then x e else 0 := by
  classical
  ext e
  by_cases he : e ∈ s
  · change (pull Subtype.val (push Subtype.val (pull Subtype.val x))) ⟨e, he⟩ = _
    rw [pull_push_injective Subtype.val_injective]
    simp [he]
  · rw [push_eq_zero_outside _ (by simpa using he)]
    simp [he]

def internal (N : Network V E) (q : V → W) : Set E :=
  {e | q (N.tail e) = q (N.head e)}

lemma push_boundary_internal (N : Network V E) (q : V → W)
    (x : N.internal q → ℝ) :
    push q ((N.restrict Subtype.val).boundary x) = 0 := by
  apply eq_of_dot_eq
  intro f
  rw [push_adjoint, (N.restrict _).boundary_adjoint]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero]
  apply Finset.sum_eq_zero
  intro e _
  have he : (N.restrict (Subtype.val : N.internal q → E)).gradient (pull q f) e = 0 := by
    change f (q (N.head e.val)) - f (q (N.tail e.val)) = 0
    rw [e.property]
    exact sub_self _
  rw [he, mul_zero]

def ConnectedFibers (N : Network V E) (q : V → W) : Prop :=
  ∀ v w, q v = q w → (N.restrict (Subtype.val : N.internal q → E)).graph.Reachable v w

omit [Fintype V] [Fintype W] [Fintype E] in
lemma ker_internal_gradient (N : Network V E) {q : V → W}
    (hq : Function.Surjective q) (hc : N.ConnectedFibers q) :
    (N.restrict (Subtype.val : N.internal q → E)).gradient.ker = (pull q).range := by
  classical
  ext f
  constructor
  · intro hf
    let r := Function.surjInv hq
    have hr := Function.rightInverse_surjInv hq
    refine ⟨fun w => f (r w), ?_⟩
    ext v
    exact (N.restrict _).gradient_zero_reachable hf (hc _ _ (hr (q v)))
  · rintro ⟨f, rfl⟩
    apply (N.restrict _).gradient_eq_zero_iff _ |>.mpr
    intro e
    exact congrArg f e.property.symm

lemma range_internal_boundary (N : Network V E) {q : V → W}
    (hq : Function.Surjective q) (hc : N.ConnectedFibers q) :
    (N.restrict (Subtype.val : N.internal q → E)).boundary.range = (push q).ker := by
  classical
  let : DecidableEq (N.internal q) := Classical.decEq _
  let I := N.restrict (Subtype.val : N.internal q → E)
  have hle : I.boundary.range ≤ (push q).ker := by
    rintro _ ⟨x, rfl⟩
    exact N.push_boundary_internal q x
  apply Submodule.eq_of_le_of_finrank_eq hle
  have hk : Module.finrank ℝ I.gradient.ker = Fintype.card W := by
    rw [show I.gradient.ker = (pull q).range from N.ker_internal_gradient hq hc,
      LinearMap.finrank_range_of_inj (pull_injective hq), Module.finrank_pi]
  have hgrad := I.gradient.finrank_range_add_finrank_ker
  have hpush := (push q).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (push_surjective hq), finrank_top,
    Module.finrank_pi, Module.finrank_pi] at hpush
  have hr : Module.finrank ℝ I.boundary.range = Module.finrank ℝ I.gradient.range := by
    rw [I.gradient_matrix, boundary, Matrix.toLin'_apply', Matrix.toLin'_apply',
      ← Matrix.rank, ← Matrix.rank, Matrix.rank_transpose]
  rw [Module.finrank_pi, hk] at hgrad
  omega

end
end Barnette.Network

end OAI

namespace OAI

/-! Connected face regions and the exact disk Euler formula. -/

namespace Barnette.Network
noncomputable section
open scoped Classical
variable {V E F : Type*} [Fintype V] [Fintype E] [Fintype F]
  (N : Network V E) (D : Network F E)

def regionEdges (A : Finset V) : Finset E :=
  Finset.univ.filter fun e => N.tail e ∈ A ∨ N.head e ∈ A

omit [Fintype V] in
@[simp] lemma mem_regionEdges (A : Finset V) (e : E) :
    e ∈ N.regionEdges A ↔ N.tail e ∈ A ∨ N.head e ∈ A := by
  simp [regionEdges]

def regionVertices (A : Finset V) : Finset F :=
  Finset.univ.filter fun z => ∃ e ∈ N.regionEdges A, D.Incident e z

omit [Fintype V] in
@[simp] lemma mem_regionVertices (A : Finset V) (z : F) :
    z ∈ N.regionVertices D A ↔ ∃ e ∈ N.regionEdges A, D.Incident e z := by
  simp [regionVertices]

def region (A : Finset V) : Network (N.regionVertices D A) (N.regionEdges A) where
  tail e := ⟨D.tail e.val, (N.mem_regionVertices D A _).mpr ⟨e.val,e.property,Or.inl rfl⟩⟩
  head e := ⟨D.head e.val, (N.mem_regionVertices D A _).mpr ⟨e.val,e.property,Or.inr rfl⟩⟩

omit [Fintype V] in
lemma region_map (A : Finset V) :
    (N.region D A).mapVertices Subtype.val = D.restrict (Subtype.val : N.regionEdges A → E) := rfl

omit [Fintype V] in
lemma region_boundary (A : Finset V) (x : N.regionEdges A → ℝ) :
    push (Subtype.val : N.regionVertices D A → F) ((N.region D A).boundary x) =
      D.boundary (push Subtype.val x) := by
  rw [← boundary_mapVertices, N.region_map, boundary_restrict]

omit [Fintype V] in
lemma push_subtype_apply (A : Finset V) (f : A → ℝ) (v : A) :
    push (Subtype.val : A → V) f v.val = f v := by
  have h := congrFun (pull_push_injective (E := V) Subtype.val_injective f) v
  exact h

omit [Fintype V] in
lemma push_subtype_outside (A : Finset V) (f : A → ℝ) {v : V} (hv : v ∉ A) :
    push (Subtype.val : A → V) f v = 0 :=
  push_eq_zero_outside f (by simpa using hv)

omit [Fintype V] in
lemma extend_gradient_outside (A : Finset V) (f : A → ℝ) {e : E}
    (he : e ∉ N.regionEdges A) : N.gradient (push (Subtype.val : A → V) f) e = 0 := by
  have hh : N.head e ∉ A := fun h => he ((N.mem_regionEdges A e).mpr (Or.inr h))
  have ht : N.tail e ∉ A := fun h => he ((N.mem_regionEdges A e).mpr (Or.inl h))
  simp only [gradient_apply, push_subtype_outside A f hh, push_subtype_outside A f ht, sub_self]

omit [Fintype V] in
lemma extend_restrict_gradient (A : Finset V) (f : A → ℝ) :
    push (Subtype.val : N.regionEdges A → E)
      (pull Subtype.val (N.gradient (push (Subtype.val : A → V) f))) =
        N.gradient (push (Subtype.val : A → V) f) := by
  ext e
  by_cases he : e ∈ N.regionEdges A
  · exact push_subtype_apply (N.regionEdges A) _ ⟨e,he⟩
  · rw [push_subtype_outside (N.regionEdges A) _ he]
    exact (N.extend_gradient_outside A f he).symm

omit [Fintype V] in

lemma region_connected (A : Finset V) (hA : (N.graph.induce {v | v ∈ A}).Connected)
    (sD : D.Simple) (face : ∀ v, D.Triangle (N.star v)) :
    (N.region D A).graph.Connected := by
  let R := N.region D A
  have in_face {v : V} (hv : v ∈ A) {z : F} (hz : z ∈ Set.range (face v).corner) :
      z ∈ N.regionVertices D A := by
    obtain ⟨e,he,hz⟩ := ((face v).corner_iff_incident D z).mp hz
    have hv' := (N.mem_star e v).mp he
    have heA : e ∈ N.regionEdges A := by
      apply (N.mem_regionEdges A e).mpr
      exact hv'.elim (fun he => Or.inl (he ▸ hv)) (fun he => Or.inr (he ▸ hv))
    exact (N.mem_regionVertices D A z).mpr ⟨e,heA,hz⟩
  let a (v : {v // v ∈ A}) : N.regionVertices D A :=
    ⟨(face v.val).corner 0,in_face v.property ⟨0,rfl⟩⟩
  have local_path {v : V} (hv : v ∈ A) {z w : N.regionVertices D A}
      (hz : z.val ∈ Set.range (face v).corner) (hw : w.val ∈ Set.range (face v).corner) :
      R.graph.Reachable z w := by
    obtain ⟨i,hi⟩ := hz
    obtain ⟨j,hj⟩ := hw
    by_cases hij : i = j
    · have he : z = w := Subtype.ext (hi.symm.trans (hij ▸ hj))
      rw [he]
    · have hadj := (face v).clique D hij
      rw [hi,hj] at hadj
      obtain ⟨hne,e,he⟩ := hadj
      have heface : e ∈ N.star v := by
        have hfin : ∀ i j : Fin 3, i ≠ j → j = i+1 ∨ i = j+1 := by decide
        rcases hfin i j hij with h | h
        · have ep : s(D.tail e,D.head e) = s(D.tail ((face v).edge i),D.head ((face v).edge i)) := by
            rw [(face v).edge_ends, ← h, hi, hj]
            exact Sym2.eq_iff.mpr he
          have ee := sD.pair_injective ep
          rw [ee]
          have hm : (face v).edge i ∈ Finset.univ.image (face v).edge :=
            Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
          rwa [(face v).edge_range] at hm
        · have ep : s(D.tail e,D.head e) = s(D.tail ((face v).edge j),D.head ((face v).edge j)) := by
            rw [(face v).edge_ends, ← h, hi, hj]
            exact Sym2.eq_iff.mpr he.symm
          rw [sD.pair_injective ep]
          have hm : (face v).edge j ∈ Finset.univ.image (face v).edge :=
            Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
          rwa [(face v).edge_range] at hm
      have heA : e ∈ N.regionEdges A := by
        rcases (N.mem_star e v).mp heface with h | h
        · exact (N.mem_regionEdges A e).mpr (Or.inl (h ▸ hv))
        · exact (N.mem_regionEdges A e).mpr (Or.inr (h ▸ hv))
      apply SimpleGraph.Adj.reachable
      refine ⟨fun h => hne (congrArg Subtype.val h),⟨e,heA⟩,?_⟩
      exact he.elim (fun h => Or.inl ⟨Subtype.ext h.1,Subtype.ext h.2⟩)
        (fun h => Or.inr ⟨Subtype.ext h.1,Subtype.ext h.2⟩)
  have step {v w : {v // v ∈ A}} (hvw : (N.graph.induce {v | v ∈ A}).Adj v w) :
      R.graph.Reachable (a v) (a w) := by
    obtain ⟨_,e,he⟩ := hvw
    have hv : N.Incident e v.val := he.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)
    have hw : N.Incident e w.val := he.elim (fun h => Or.inr h.2) (fun h => Or.inl h.1)
    have hf (u : V) (hu : N.Incident e u) : D.tail e ∈ Set.range (face u).corner :=
      ((face u).corner_iff_incident D _).mpr ⟨e,(N.mem_star e u).mpr hu,Or.inl rfl⟩
    let z : N.regionVertices D A := ⟨D.tail e,in_face v.property (hf _ hv)⟩
    exact (local_path v.property ⟨0,rfl⟩ (hf _ hv)).trans
      (local_path w.property (z := z) (hf _ hw) ⟨0,rfl⟩)
  have all_faces {v w : {v // v ∈ A}} : R.graph.Reachable (a v) (a w) := by
    obtain ⟨p⟩ := hA v w
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons h p ih => exact (step h).trans ih
  obtain ⟨v₀⟩ := hA.nonempty
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨a v₀,?_⟩
  intro z
  obtain ⟨e,he,hz⟩ := (N.mem_regionVertices D A z.val).mp z.property
  rcases (N.mem_regionEdges A e).mp he with ht | hh
  · have hf := ((face (N.tail e)).corner_iff_incident D z.val).mpr
      ⟨e,(N.mem_star _ _).mpr (Or.inl rfl),hz⟩
    exact (all_faces (w := ⟨N.tail e,ht⟩)).trans (local_path ht ⟨0,rfl⟩ hf)
  · have hf := ((face (N.head e)).corner_iff_incident D z.val).mpr
      ⟨e,(N.mem_star _ _).mpr (Or.inr rfl),hz⟩
    exact (all_faces (w := ⟨N.head e,hh⟩)).trans (local_path hh ⟨0,rfl⟩ hf)

end
end Barnette.Network

namespace Barnette.Network
noncomputable section
open scoped Classical
variable {V E F : Type*} [Fintype V] [Fintype E] [Fintype F]
  (N : Network V E) (D : Network F E)

def regionCycleMap (A : Finset V) : (A → ℝ) →ₗ[ℝ] (N.regionEdges A → ℝ) :=
  (pull (Subtype.val : N.regionEdges A → E)).comp
    (N.gradient.comp (push (Subtype.val : A → V)))

omit [Fintype V] in
lemma regionCycleMap_injective (hN : N.graph.Connected) (A : Finset V)
    (hout : ∃ v, v ∉ A) : Function.Injective (N.regionCycleMap A) := by
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro f hf
  change f = 0
  have hz : N.regionCycleMap A f = 0 := hf
  have hg : N.gradient (push (Subtype.val : A → V) f) = 0 := by
    rw [← N.extend_restrict_gradient A f]
    change push (Subtype.val : N.regionEdges A → E) (N.regionCycleMap A f) = 0
    rw [hz,map_zero]
  obtain ⟨r,hr⟩ := hout
  ext v
  have he := N.gradient_zero_reachable hg (hN r v.val)
  rw [push_subtype_outside A f hr, push_subtype_apply A f v] at he
  exact he.symm

omit [Fintype V] in
lemma region_cycles_eq_range (h : N.Duality D) (A : Finset V)
    (hAc : (N.graph.induce {v | v ∉ A}).Connected) :
    (N.region D A).boundary.ker = (N.regionCycleMap A).range := by
  ext x
  constructor
  · intro hx
    have hx' : (N.region D A).boundary x = 0 := hx
    let y : E → ℝ := push (Subtype.val : N.regionEdges A → E) x
    have hy : D.boundary y = 0 := by
      rw [← N.region_boundary D A x, hx',map_zero]
    obtain ⟨f,hf⟩ : ∃ f, N.gradient f = y := by
      have hm : y ∈ D.boundary.ker := hy
      rw [h.dual_cycles_eq_cuts] at hm
      exact hm
    obtain ⟨r⟩ := hAc.nonempty
    have fstep {v w : {v // v ∉ A}}
        (hvw : (N.graph.induce {v | v ∉ A}).Adj v w) : f v.val = f w.val := by
      obtain ⟨_,e,he⟩ := hvw
      have heA : e ∉ N.regionEdges A := by
        rw [N.mem_regionEdges]
        exact he.elim (fun he => by rw [he.1,he.2]; exact not_or.mpr ⟨v.property,w.property⟩)
          (fun he => by rw [he.1,he.2]; exact not_or.mpr ⟨w.property,v.property⟩)
      have hy0 : y e = 0 := push_eq_zero_outside x (by simpa using heA)
      have heq := congrFun hf e
      rw [hy0,gradient_apply,sub_eq_zero] at heq
      exact he.elim (fun he => by rw [he.1,he.2] at heq; exact heq.symm)
        (fun he => by rwa [he.1,he.2] at heq)
    have fconstant (v : {v // v ∉ A}) : f v.val = f r.val := by
      obtain ⟨p⟩ := hAc v r
      induction p with
      | nil => rfl
      | cons h p ih => exact (fstep h).trans ih
    let u : A → ℝ := fun v => f v.val - f r.val
    have hext : push (Subtype.val : A → V) u = f - (fun _ => f r.val) := by
      ext v
      by_cases hv : v ∈ A
      · exact push_subtype_apply A u ⟨v,hv⟩
      · rw [push_subtype_outside A u hv]
        exact (sub_eq_zero.mpr (fconstant ⟨v,hv⟩)).symm
    refine ⟨u,?_⟩
    change pull (Subtype.val : N.regionEdges A → E) (N.gradient (push Subtype.val u)) = x
    rw [hext,map_sub,N.gradient_const,sub_zero,hf]
    exact pull_push_injective Subtype.val_injective x
  · rintro ⟨f,rfl⟩
    have hz : push (Subtype.val : N.regionVertices D A → F)
        ((N.region D A).boundary (N.regionCycleMap A f)) = 0 := by
      rw [N.region_boundary]
      change D.boundary (push (Subtype.val : N.regionEdges A → E)
        (pull Subtype.val (N.gradient (push (Subtype.val : A → V) f)))) = 0
      rw [N.extend_restrict_gradient]
      exact h.dual_conserved_gradient N D _
    have hh := congrArg (pull (Subtype.val : N.regionVertices D A → F)) hz
    rw [pull_push_injective Subtype.val_injective,map_zero] at hh
    exact hh

omit [Fintype V] in
lemma region_dim_cycles (h : N.Duality D) (A : Finset V)
    (hAc : (N.graph.induce {v | v ∉ A}).Connected) :
    Module.finrank ℝ (N.region D A).boundary.ker = A.card := by
  rw [N.region_cycles_eq_range D h A hAc,
    LinearMap.finrank_range_of_inj (N.regionCycleMap_injective h.connected A ?_),
    Module.finrank_pi,Fintype.card_coe]
  obtain ⟨v⟩ := hAc.nonempty
  exact ⟨v.val,v.property⟩

omit [Fintype V] in

theorem region_euler (h : N.Duality D) (A : Finset V)
    (hA : (N.graph.induce {v | v ∈ A}).Connected)
    (hAc : (N.graph.induce {v | v ∉ A}).Connected)
    (sD : D.Simple) (face : ∀ v, D.Triangle (N.star v)) :
    A.card + (N.regionVertices D A).card = (N.regionEdges A).card + 1 := by
  have hh := (N.region D A).dim_cycles (N.region_connected D A hA sD face)
  rwa [N.region_dim_cycles D h A hAc,Fintype.card_coe,Fintype.card_coe] at hh

end
end Barnette.Network

namespace Barnette.Network
noncomputable section
open scoped Classical
variable {V E F : Type*} [Fintype V] [Fintype E] [Fintype F]
  (N : Network V E) (D : Network F E)

omit [Fintype V] in
lemma sum_stars (hN : N.Simple) (A : Finset V) :
    ∑ v ∈ A, (N.star v).card =
      ∑ e, ((if N.tail e ∈ A then 1 else 0) + (if N.head e ∈ A then 1 else 0)) := by
  calc
    ∑ v ∈ A, (N.star v).card =
      ∑ v ∈ A, ∑ e, ((if N.tail e = v then 1 else 0) + (if N.head e = v then 1 else 0)) := by
        apply Finset.sum_congr rfl
        intro v _
        rw [star,Finset.card_filter]
        simp only [Incident]
        apply Finset.sum_congr rfl
        intro e _
        have hne := hN.loopless e
        by_cases ht : N.tail e = v <;> by_cases hh : N.head e = v <;> simp_all
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e _
      simp [Finset.sum_add_distrib]

lemma cubic_region_count (hN : N.Simple) (hc : N.graph.IsRegularOfDegree 3) (A : Finset V) :
    3 * A.card + (N.cut A).card = 2 * (N.regionEdges A).card := by
  have hsum := N.sum_stars hN A
  have hv : (∑ v ∈ A, (N.star v).card) = 3 * A.card := by
    have hc' : ∀ v, N.graph.degree v = 3 := hc
    simp only [N.card_star hN,hc']
    simp [Nat.mul_comm]
  rw [hv] at hsum
  rw [hsum]
  simp only [cut,regionEdges,Finset.card_filter,
    ← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  by_cases ht : N.tail e ∈ A <;> by_cases hh : N.head e ∈ A <;> simp [ht,hh]

lemma disk_euler_count (h : N.Duality D) (hN : N.Simple)
    (hc : N.graph.IsRegularOfDegree 3) (A : Finset V)
    (hA : (N.graph.induce {v | v ∈ A}).Connected)
    (hAc : (N.graph.induce {v | v ∉ A}).Connected)
    (sD : D.Simple) (face : ∀ v, D.Triangle (N.star v)) :
    (A.card : ℤ) = 2 * (N.regionVertices D A).card - (N.cut A).card - 2 := by
  have he := N.region_euler D h A hA hAc sD face
  have hc := N.cubic_region_count hN hc A
  omega

end
end Barnette.Network

end OAI
namespace OAI
namespace Barnette.Network
noncomputable section
open scoped Classical
variable {V E : Type*} [Fintype V] [Fintype E] (N : Network V E)
omit [Fintype V] [Fintype E] in
lemma connected_of_kernel_constants [Nonempty V]
    (hc : ∀ f : V → ℝ, N.gradient f = 0 → ∀ v w, f v = f w) : N.graph.Connected := by
  rw [SimpleGraph.connected_iff]
  refine ⟨?_, inferInstance⟩
  intro v w
  by_contra hw
  let f : V → ℝ := fun z => if N.graph.Reachable v z then 1 else 0
  have hf : N.gradient f = 0 := by
    apply (N.gradient_eq_zero_iff f).mpr
    intro e
    have he := N.edge_reachable e
    have hh : N.graph.Reachable v (N.head e) ↔ N.graph.Reachable v (N.tail e) :=
      ⟨fun h => h.trans he.symm, fun h => h.trans he⟩
    simp only [f, hh]
  have he := hc f hf v w
  simp [f, hw] at he

variable {F : Type*} [Fintype F]
abbrev Components (H : Network F E) := H.graph.ConnectedComponent

instance componentsFintype (H : Network F E) : Fintype H.Components := Fintype.ofFinite _

def componentMap (H : Network F E) : F → H.Components := H.graph.connectedComponentMk

omit [Fintype E] [Fintype F] in
lemma componentMap_surjective (H : Network F E) : Function.Surjective H.componentMap := by
  intro c
  induction c using SimpleGraph.ConnectedComponent.ind with
  | h f => exact ⟨f, rfl⟩

omit [Fintype E] [Fintype F] in
lemma gradient_componentMap (H : Network F E) (f : H.Components → ℝ) :
    H.gradient (pull H.componentMap f) = 0 := by
  apply (H.gradient_eq_zero_iff _).mpr
  intro e
  exact congrArg f (SimpleGraph.ConnectedComponent.sound (H.edge_reachable e)).symm

omit [Fintype E] [Fintype F] in
lemma descends_components (H : Network F E) (g : F → ℝ) (hg : H.gradient g = 0) :
    ∃ f : H.Components → ℝ, pull H.componentMap f = g := by
  refine ⟨Quot.lift g (fun v w h => H.gradient_zero_reachable hg h), ?_⟩
  rfl

end
end Barnette.Network
namespace Barnette.Network
noncomputable section
open scoped Classical
variable {V E : Type*} [Fintype V] [Fintype E] (N : Network V E)

omit [Fintype V] in
lemma boundary_range_restrict (s : Set E) :
    (N.restrict (Subtype.val : s → E)).boundary.range =
      Submodule.span ℝ (N.incidence.col '' s) := by
  let : DecidableEq s := Classical.decEq _
  rw [boundary, Matrix.range_toLin']
  congr 1
  ext x
  constructor
  · rintro ⟨e, rfl⟩
    exact ⟨e.val, e.property, rfl⟩
  · rintro ⟨e, he, rfl⟩
    exact ⟨⟨e, he⟩, rfl⟩

omit [Fintype V] in

lemma exists_independent_restriction (s : Set E) :
    ∃ r ⊆ s,
      Function.Injective (N.restrict (Subtype.val : r → E)).boundary ∧
      (N.restrict (Subtype.val : r → E)).boundary.range =
        (N.restrict (Subtype.val : s → E)).boundary.range := by
  obtain ⟨r, hrs, _, hspan, hi⟩ := exists_linearIndepOn_extension
    (v := N.incidence.col) (linearIndepOn_empty ℝ _) (Set.empty_subset s)
  refine ⟨r, hrs, ?_, ?_⟩
  · exact Matrix.mulVec_injective_iff.mpr hi
  · rw [N.boundary_range_restrict, N.boundary_range_restrict]
    apply le_antisymm
    · exact Submodule.span_mono (Set.image_mono hrs)
    · exact Submodule.span_le.mpr hspan

variable {F : Type*} [Fintype F] (D : Network F E)

lemma duality_of_first_exact (hN : N.graph.Connected) (hD : D.graph.Connected)
    (he : N.boundary.ker = D.gradient.range) : N.Duality D := by
  have ho : ∀ f, N.boundary (D.gradient f) = 0 := by
    intro f
    change D.gradient f ∈ N.boundary.ker
    rw [he]
    exact ⟨f, rfl⟩
  have h₁ := N.dim_cycles hN
  rw [he] at h₁
  have h₂ := D.rank_gradient hD
  exact N.duality_of_orth_card D hN hD (by omega) ho

end
end Barnette.Network

end OAI

namespace OAI

/-! Exact duals of capped graphs and Hamiltonian walks in degree-two graphs. -/

namespace Barnette.Network
noncomputable section
open scoped Classical
universe uF
variable {V E W K : Type*} {F : Type uF} [Fintype V] [Fintype E] [Fintype F]
  [Fintype W] [Fintype K]

omit [Fintype E] in
lemma push_pull_injective {j : K → E} (hj : Function.Injective j) (x : E → ℝ) :
    push j (pull j x) = fun e => if e ∈ Set.range j then x e else 0 := by
  ext e
  by_cases he : e ∈ Set.range j
  · obtain ⟨k, rfl⟩ := he
    have h := congrFun (pull_push_injective hj (pull j x)) k
    simpa only [pull_apply, Set.mem_range_self, ite_true] using h
  · rw [push_eq_zero_outside _ he]
    simp only [he, ite_false]

omit [Fintype K] in
lemma pull_push_disjoint {j : K → E} (r : Set E)
    (hr : ∀ k, j k ∉ r) (x : r → ℝ) :
    pull j (push (Subtype.val : r → E) x) = 0 := by
  ext k
  exact push_eq_zero_outside x (by simpa using hr k)

lemma split_support {j : K → E} (hj : Function.Injective j) (r : Set E)
    (hr : ∀ k, j k ∉ r) (x : E → ℝ)
    (hx : ∀ e, e ∉ r → e ∉ Set.range j → x e = 0) :
    x = push j (pull j x) + push (Subtype.val : r → E) (pull Subtype.val x) := by
  rw [push_pull_injective hj, push_pull_subtype]
  ext e
  by_cases he : e ∈ r
  · have hj' : e ∉ Set.range j := by
      rintro ⟨k, rfl⟩
      exact hr k he
    simp only [Pi.add_apply, he, hj', ite_true, ite_false, zero_add]
  · by_cases hj' : e ∈ Set.range j
    · simp only [Pi.add_apply, he, hj', ite_true, ite_false, add_zero]
    · simp only [Pi.add_apply, he, hj', ite_false, hx e he hj', zero_add]

lemma push_boundary_on_internal (N : Network V E) (q : V → W) (r : Set E)
    (hr : r ⊆ N.internal q) (x : r → ℝ) :
    push q ((N.restrict Subtype.val).boundary x) = 0 := by
  apply eq_of_dot_eq
  intro f
  rw [push_adjoint, (N.restrict _).boundary_adjoint]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero]
  apply Finset.sum_eq_zero
  intro e _
  have he : (N.restrict (Subtype.val : r → E)).gradient (pull q f) e = 0 := by
    change f (q (N.head e.val)) - f (q (N.tail e.val)) = 0
    rw [show q (N.tail e.val) = q (N.head e.val) from hr e.property]
    exact sub_self _
  rw [he, mul_zero]

theorem Duality.minor (N : Network V E) (D : Network F E) (h : N.Duality D)
    (q : V → W) (hq : Function.Surjective q) (hc : N.ConnectedFibers q)
    (j : K → E) (hj : Function.Injective j)
    (hjext : ∀ k, q (N.tail (j k)) ≠ q (N.head (j k)))
    (hM : ((N.mapVertices q).restrict j).graph.Connected) :
    ∃ (L : Type uF) (_ : Fintype L) (dual : Network L K),
      ((N.mapVertices q).restrict j).Duality dual := by
  obtain ⟨r, hr, hir, her⟩ := N.exists_independent_restriction (N.internal q)
  have hrj : ∀ k, j k ∉ r := fun k hk => hjext k (hr hk)
  let d : Set E := {e | e ∉ r ∧ e ∉ Set.range j}
  let H := D.restrict (Subtype.val : d → E)
  let qD := H.componentMap
  let L := (D.mapVertices qD).restrict j
  let M := (N.mapVertices q).restrict j
  have hqD : Function.Surjective qD := H.componentMap_surjective
  have zeroD (f : H.Components → ℝ) (e : E) (he : e ∈ d) :
      D.gradient (pull qD f) e = 0 := congrFun (H.gradient_componentMap f) ⟨e, he⟩
  have orth (f : F → ℝ) : N.boundary (D.gradient f) = 0 := by
    change D.gradient f ∈ N.boundary.ker
    rw [h.cycles_eq_cuts]
    exact ⟨f, rfl⟩
  have hle : L.gradient.range ≤ M.boundary.ker := by
    rintro _ ⟨f, rfl⟩
    have hs := split_support hj r hrj (D.gradient (pull qD f))
      (fun e he hej => zeroD f e ⟨he, hej⟩)
    have hz := congrArg (push q) (orth (pull qD f))
    rw [hs, map_add, map_add, map_zero,
      ← boundary_restrict, ← boundary_restrict,
      push_boundary_on_internal N q r hr, add_zero] at hz
    change M.boundary (L.gradient f) = 0
    rw [boundary_restrict, boundary_mapVertices]
    simpa only [boundary_restrict, L, gradient_restrict, gradient_mapVertices] using hz
  have hge : M.boundary.ker ≤ L.gradient.range := by
    intro x hx
    have hz : push q (N.boundary (push j x)) = 0 := by
      have he : M.boundary x = 0 := hx
      simpa only [M, boundary_restrict, boundary_mapVertices] using he
    have hy : N.boundary (push j x) ∈ (N.restrict (Subtype.val : r → E)).boundary.range := by
      rw [her, N.range_internal_boundary hq hc]
      exact hz
    obtain ⟨y, hy⟩ := hy
    let z := push j x - push (Subtype.val : r → E) y
    have hzb : N.boundary z = 0 := by
      rw [map_sub, ← N.boundary_restrict (Subtype.val : r → E) y, hy, sub_self]
    have hzg : z ∈ D.gradient.range := by rw [← h.cycles_eq_cuts]; exact hzb
    obtain ⟨g, hg⟩ := hzg
    have hgH : H.gradient g = 0 := by
      ext e
      change D.gradient g e.val = 0
      rw [hg]
      have he : e.val ∉ Set.range (Subtype.val : r → E) := by simpa using e.property.1
      simp only [z, Pi.sub_apply, push_eq_zero_outside x e.property.2,
        push_eq_zero_outside y he, sub_self]
    obtain ⟨f, hf⟩ := H.descends_components g hgH
    refine ⟨f, ?_⟩
    change pull j (D.gradient (pull qD f)) = x
    rw [hf, hg, map_sub, pull_push_injective hj, pull_push_disjoint r hrj, sub_zero]
  have hLc : L.graph.Connected := by
    have : Nonempty F := h.dual_connected.nonempty
    have : Nonempty H.Components := Nonempty.map qD inferInstance
    apply L.connected_of_kernel_constants
    intro f hf a b
    have hs := split_support hj r hrj (D.gradient (pull qD f))
      (fun e he hej => zeroD f e ⟨he, hej⟩)
    have hjzero : pull j (D.gradient (pull qD f)) = 0 := hf
    rw [hjzero, map_zero, zero_add] at hs
    have hz := orth (pull qD f)
    rw [hs, ← boundary_restrict] at hz
    have hrzero : pull (Subtype.val : r → E) (D.gradient (pull qD f)) = 0 := by
      apply hir
      simpa only [map_zero] using hz
    rw [hrzero, map_zero] at hs
    obtain ⟨a', rfl⟩ := hqD a
    obtain ⟨b', rfl⟩ := hqD b
    exact D.gradient_zero_reachable hs (h.dual_connected a' b')
  exact ⟨H.Components, inferInstance, L, M.duality_of_first_exact L hM hLc (le_antisymm hge hle)⟩

end
end Barnette.Network
namespace Barnette.SimpleCycle
noncomputable section
open scoped Classical
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

lemma cycle_at_of_connected_two [DecidableEq V] (hc : G.Connected) (hd : G.IsRegularOfDegree 2) (v : V) :
    ∃ p : G.Walk v v, p.IsHamiltonianCycle := by
  have hi : G.IsCycles := by
    intro w _
    rw [← Set.fintypeCard_eq_ncard, SimpleGraph.card_neighborSet_eq_degree]
    exact hd w
  have hn : (G.neighborSet v).Nonempty := by
    apply Set.nonempty_of_ncard_ne_zero
    have hh : (G.neighborSet v).ncard = 2 := by
      rw [← Set.fintypeCard_eq_ncard, SimpleGraph.card_neighborSet_eq_degree]
      exact hd v
    omega
  obtain ⟨p,hp,hs⟩ := hi.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (c := G.connectedComponentMk v) rfl hn
  refine ⟨p,hp,hp.isPath_tail.isHamiltonian_of_mem ?_⟩
  intro w
  by_cases hw : w = v
  · subst w
    exact p.tail.end_mem_support
  · have hm : w ∈ p.support := by
      rw [← p.mem_verts_toSubgraph, hs]
      exact SimpleGraph.ConnectedComponent.eq.mpr (hc w v)
    rw [← p.cons_support_tail hp.not_nil] at hm
    exact (List.mem_cons.mp hm).resolve_left hw

end
end Barnette.SimpleCycle
end OAI
namespace OAI

/-! Compact connected arc traces and uniform positive thickenings. -/

namespace Barnette.PlaneEmbedding

noncomputable section

variable {V : Type*} {G : SimpleGraph V} (E : PlaneEmbedding G)

def curve (d : G.Dart) : Path (E.point d.fst) (E.point d.snd) :=
  E.arc d.fst d.snd d.adj

@[simp] theorem curve_zero (d : G.Dart) : E.curve d 0 = E.point d.fst :=
  (E.curve d).source

@[simp] theorem curve_one (d : G.Dart) : E.curve d 1 = E.point d.snd :=
  (E.curve d).target

theorem curve_injective (d : G.Dart) : Function.Injective (E.curve d) :=
  E.arc_injective d.fst d.snd d.adj

theorem curve_symm (d : G.Dart) (t : unitInterval) :
    E.curve d.symm t = E.curve d (unitInterval.symm t) := by
  change E.arc d.snd d.fst d.adj.symm t = _
  rw [E.arc_reverse]
  rfl

theorem curve_eq_point_iff (d : G.Dart) (t : unitInterval) (v : V) :
    E.curve d t = E.point v ↔ (t = 0 ∧ v = d.fst) ∨ (t = 1 ∧ v = d.snd) := by
  constructor
  · exact E.arc_avoids_vertices d.fst d.snd d.adj t v
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp

theorem curve_eq_curve_interior {d e : G.Dart} {t s : unitInterval}
    (ht₀ : t ≠ 0) (ht₁ : t ≠ 1) (hs₀ : s ≠ 0) (hs₁ : s ≠ 1)
    (h : E.curve d t = E.curve e s) : d = e ∨ d = e.symm := by
  rcases E.interiors_disjoint d.fst d.snd e.fst e.snd d.adj e.adj
    t s ht₀ ht₁ hs₀ hs₁ h with h | h
  · exact Or.inl (SimpleGraph.Dart.ext _ _ (Prod.ext h.1 h.2))
  · exact Or.inr (SimpleGraph.Dart.ext _ _ (Prod.ext h.1 h.2))

private def third : unitInterval := ⟨1 / 3, by norm_num⟩
private def twoThirds : unitInterval := ⟨2 / 3, by norm_num⟩

def trace (d : G.Dart) (a b : unitInterval) : Set (ℝ × ℝ) :=
  (E.curve d) '' Set.Icc a b

theorem trace_compact (d : G.Dart) (a b : unitInterval) :
    IsCompact (E.trace d a b) :=
  isCompact_Icc.image (E.curve d).continuous

theorem trace_preconnected (d : G.Dart) (a b : unitInterval) :
    IsPreconnected (E.trace d a b) :=
  isPreconnected_Icc.image _ (E.curve d).continuous.continuousOn

def branch (v : V) : Set (ℝ × ℝ) :=
  {E.point v} ∪ ⋃ d : {d : G.Dart // d.fst = v}, E.trace d.val 0 third

def core (d : G.Dart) : Set (ℝ × ℝ) := E.trace d third twoThirds

theorem branch_point (v : V) : E.point v ∈ E.branch v :=
  Or.inl rfl

theorem branch_compact [Finite V] (v : V) : IsCompact (E.branch v) := by
  classical
  have : Finite G.Dart := Finite.of_injective SimpleGraph.Dart.toProd
    SimpleGraph.Dart.toProd_injective
  exact isCompact_singleton.union (isCompact_iUnion fun d => E.trace_compact d.val 0 third)

theorem core_compact (d : G.Dart) : IsCompact (E.core d) := E.trace_compact _ _ _

theorem core_preconnected (d : G.Dart) : IsPreconnected (E.core d) :=
  E.trace_preconnected _ _ _

private theorem initial_meeting {d e : G.Dart} {t s : unitInterval}
    (ht : (t : ℝ) ≤ 1 / 3) (hs : (s : ℝ) ≤ 1 / 3)
    (h : E.curve d t = E.curve e s) : d.fst = e.fst := by
  have ht₁ : t ≠ 1 := by intro heq; subst t; norm_num at ht
  have hs₁ : s ≠ 1 := by intro heq; subst s; norm_num at hs
  by_cases ht₀ : t = 0
  · subst t
    rw [E.curve_zero] at h
    rcases (E.curve_eq_point_iff e s d.fst).mp h.symm with h | h
    · exact h.2
    · exact (hs₁ h.1).elim
  by_cases hs₀ : s = 0
  · subst s
    rw [E.curve_zero] at h
    rcases (E.curve_eq_point_iff d t e.fst).mp h with h | h
    · exact h.2.symm
    · exact (ht₁ h.1).elim
  rcases E.curve_eq_curve_interior ht₀ ht₁ hs₀ hs₁ h with heq | heq
  · exact congrArg (fun d : G.Dart => d.fst) heq
  · subst d
    rw [E.curve_symm] at h
    have hp := congrArg Subtype.val (E.curve_injective e h)
    simp only [unitInterval.coe_symm_eq] at hp
    linarith

theorem branch_disjoint {v w : V} (hvw : v ≠ w) :
    Disjoint (E.branch v) (E.branch w) := by
  rw [Set.disjoint_left]
  intro p hp hq
  rcases hp with hp | hp <;> rcases hq with hq | hq
  · exact hvw (E.point_injective (hp.symm.trans hq))
  · obtain ⟨⟨d, hd⟩, t, ht, heq⟩ := Set.mem_iUnion.mp hq
    have ha : E.curve d t = E.point v := heq.trans hp
    rcases (E.curve_eq_point_iff d t v).mp ha with ha | ha
    · exact hvw (ha.2.trans hd)
    · have : (1 : unitInterval) ≤ third := ha.1 ▸ ht.2
      change (1 : ℝ) ≤ 1 / 3 at this
      norm_num at this
  · obtain ⟨⟨d, hd⟩, t, ht, heq⟩ := Set.mem_iUnion.mp hp
    have ha : E.curve d t = E.point w := heq.trans hq
    rcases (E.curve_eq_point_iff d t w).mp ha with ha | ha
    · exact hvw (hd.symm.trans ha.2.symm)
    · have : (1 : unitInterval) ≤ third := ha.1 ▸ ht.2
      change (1 : ℝ) ≤ 1 / 3 at this
      norm_num at this
  · obtain ⟨⟨d, hd⟩, t, ht, heq⟩ := Set.mem_iUnion.mp hp
    obtain ⟨⟨e, he⟩, s, hs, heq'⟩ := Set.mem_iUnion.mp hq
    exact hvw (hd.symm.trans ((E.initial_meeting ht.2 hs.2 (heq.trans heq'.symm)).trans he))

private theorem middle_nonendpoint {t : unitInterval} (ht : t ∈ Set.Icc third twoThirds) :
    t ≠ 0 ∧ t ≠ 1 := by
  constructor
  · intro h
    have hh : (1 : ℝ) / 3 ≤ t := ht.1
    rw [h] at hh
    norm_num at hh
  · intro h
    have hh : (t : ℝ) ≤ 2 / 3 := ht.2
    rw [h] at hh
    norm_num at hh

theorem core_avoids_vertices (d : G.Dart) (v : V) : E.point v ∉ E.core d := by
  rintro ⟨t, ht, heq⟩
  have hn := middle_nonendpoint ht
  rcases (E.curve_eq_point_iff d t v).mp heq with h | h
  · exact hn.1 h.1
  · exact hn.2 h.1

theorem core_disjoint {d e : G.Dart} (hde : d.edge ≠ e.edge) :
    Disjoint (E.core d) (E.core e) := by
  rw [Set.disjoint_left]
  rintro p ⟨t, ht, heq⟩ ⟨s, hs, heq'⟩
  obtain ⟨ht₀, ht₁⟩ := middle_nonendpoint ht
  obtain ⟨hs₀, hs₁⟩ := middle_nonendpoint hs
  rcases E.curve_eq_curve_interior ht₀ ht₁ hs₀ hs₁ (heq.trans heq'.symm) with h | h
  · exact hde (congrArg SimpleGraph.Dart.edge h)
  · exact hde ((congrArg SimpleGraph.Dart.edge h).trans e.edge_symm)

theorem branch_core_disjoint {v : V} {e : G.Dart}
    (hv₁ : v ≠ e.fst) (hv₂ : v ≠ e.snd) : Disjoint (E.branch v) (E.core e) := by
  rw [Set.disjoint_left]
  intro p hp hq
  rcases hp with hp | hp
  · exact E.core_avoids_vertices e v (hp ▸ hq)
  obtain ⟨⟨d, hd⟩, t, ht, heq⟩ := Set.mem_iUnion.mp hp
  obtain ⟨s, hs, heq'⟩ := hq
  have h : E.curve d t = E.curve e s := heq.trans heq'.symm
  obtain ⟨hs₀, hs₁⟩ := middle_nonendpoint hs
  have ht₁ : t ≠ 1 := by
    intro heq
    have hh : (t : ℝ) ≤ 1 / 3 := ht.2
    rw [heq] at hh
    norm_num at hh
  by_cases ht₀ : t = 0
  · subst t
    rw [E.curve_zero] at h
    rcases (E.curve_eq_point_iff e s d.fst).mp h.symm with h | h
    · exact hs₀ h.1
    · exact hs₁ h.1
  rcases E.curve_eq_curve_interior ht₀ ht₁ hs₀ hs₁ h with h | h
  · exact hv₁ (hd.symm.trans (congrArg (fun d : G.Dart => d.fst) h))
  · exact hv₂ (hd.symm.trans (congrArg (fun d : G.Dart => d.fst) h))

theorem branch_preconnected (v : V) : IsPreconnected (E.branch v) := by
  apply isPreconnected_of_forall (E.point v)
  intro y hy
  rcases hy with hy | hy
  · exact ⟨{E.point v}, Set.subset_union_left, rfl, hy, isPreconnected_singleton⟩
  · obtain ⟨d, hd⟩ := Set.mem_iUnion.mp hy
    refine ⟨E.trace d.val 0 third, ?_, ?_, hd, E.trace_preconnected _ _ _⟩
    · exact fun x hx => Or.inr (Set.mem_iUnion.mpr ⟨d, hx⟩)
    · refine ⟨0, ⟨le_rfl, ?_⟩, ?_⟩
      · change (0 : ℝ) ≤ 1 / 3
        norm_num
      · simpa only [E.curve_zero] using congrArg E.point d.property

theorem branch_connected (v : V) : IsConnected (E.branch v) :=
  ⟨⟨_, E.branch_point v⟩, E.branch_preconnected v⟩

private theorem third_le_twoThirds : third ≤ twoThirds := by
  change (1 : ℝ) / 3 ≤ 2 / 3
  norm_num

private theorem symm_third : unitInterval.symm third = twoThirds := by
  apply Subtype.ext
  change 1 - (1 : ℝ) / 3 = 2 / 3
  norm_num

theorem core_connected (d : G.Dart) : IsConnected (E.core d) :=
  ⟨⟨E.curve d third, third, ⟨le_rfl, third_le_twoThirds⟩, rfl⟩,
    E.core_preconnected d⟩

theorem branch_core_meets (d : G.Dart) :
    (E.branch d.fst ∩ E.core d).Nonempty ∧ (E.branch d.snd ∩ E.core d).Nonempty := by
  constructor
  · refine ⟨E.curve d third, ?_, third, ⟨le_rfl, third_le_twoThirds⟩, rfl⟩
    refine Or.inr (Set.mem_iUnion.mpr ⟨⟨d, rfl⟩, third, ⟨?_, le_rfl⟩, rfl⟩)
    change (0 : ℝ) ≤ 1 / 3
    norm_num
  · refine ⟨E.curve d twoThirds, ?_, twoThirds, ⟨third_le_twoThirds, le_rfl⟩, rfl⟩
    refine Or.inr (Set.mem_iUnion.mpr ⟨⟨d.symm, rfl⟩, third, ⟨?_, le_rfl⟩, ?_⟩)
    · change (0 : ℝ) ≤ 1 / 3
      norm_num
    · rw [E.curve_symm, symm_third]

theorem finite_positive_radius {ι : Type*} [Finite ι] (r : ι → ℝ)
    (hr : ∀ i, 0 < r i) : ∃ δ : ℝ, 0 < δ ∧ ∀ i, δ ≤ r i := by
  classical
  let _ := Fintype.ofFinite ι
  have aux (s : Finset ι) : ∃ δ : ℝ, 0 < δ ∧ ∀ i ∈ s, δ ≤ r i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, by simp⟩
    | @insert a s ha ih =>
      obtain ⟨δ, hδ, h⟩ := ih
      refine ⟨min δ (r a), lt_min hδ (hr a), ?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (h i hi)
  obtain ⟨δ, hδ, h⟩ := aux Finset.univ
  exact ⟨δ, hδ, fun i => h i (Finset.mem_univ i)⟩

theorem uniform_thickening {ι : Type*} [Finite ι] (K : ι → Set (ℝ × ℝ))
    (hK : ∀ i, IsCompact (K i)) (R : ι → ι → Prop)
    (hR : ∀ i j, R i j → Disjoint (K i) (K j)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i j, R i j →
      Disjoint (Metric.thickening δ (K i)) (Metric.thickening δ (K j)) := by
  classical
  let I := {p : ι × ι // R p.1 p.2}
  have hex (p : I) : ∃ δ : ℝ, 0 < δ ∧
      Disjoint (Metric.thickening δ (K p.val.1)) (Metric.thickening δ (K p.val.2)) :=
    (hR _ _ p.property).exists_thickenings (hK _) (hK _).isClosed
  choose r hr hd using hex
  obtain ⟨δ, hδ, hle⟩ := finite_positive_radius r hr
  refine ⟨δ, hδ, ?_⟩
  intro i j hij
  let p : I := ⟨(i, j), hij⟩
  exact (hd p).mono (Metric.thickening_mono (hle p) _) (Metric.thickening_mono (hle p) _)

end
end Barnette.PlaneEmbedding

end OAI

namespace OAI

/-! Ordinary square cells and connected finite lattice corridors. -/

namespace Barnette.SquareGrid

noncomputable section

def graph : SimpleGraph (ℤ × ℤ) where
  Adj a b := ((a.1 + 1 = b.1 ∨ b.1 + 1 = a.1) ∧ a.2 = b.2) ∨
    ((a.2 + 1 = b.2 ∨ b.2 + 1 = a.2) ∧ a.1 = b.1)
  symm := ⟨by
    intro a b h
    rcases h with ⟨h, he⟩ | ⟨h, he⟩
    · exact Or.inl ⟨h.symm, he.symm⟩
    · exact Or.inr ⟨h.symm, he.symm⟩⟩
  loopless := ⟨by intro a h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> omega⟩

def cell (δ : ℝ) (z : ℤ × ℤ) : Set (ℝ × ℝ) :=
  Set.Icc (δ * z.1) (δ * ((z.1 : ℝ) + 1)) ×ˢ
    Set.Icc (δ * z.2) (δ * ((z.2 : ℝ) + 1))

def cells (δ : ℝ) (K : Set (ℝ × ℝ)) : Set (ℤ × ℤ) :=
  {z | (cell δ z ∩ K).Nonempty}

theorem cell_closed (δ : ℝ) (z : ℤ × ℤ) : IsClosed (cell δ z) :=
  isClosed_Icc.prod isClosed_Icc

theorem cell_cover {δ : ℝ} (hδ : 0 < δ) (p : ℝ × ℝ) : ∃ z, p ∈ cell δ z := by
  refine ⟨(⌊p.1 / δ⌋, ⌊p.2 / δ⌋), ?_⟩
  constructor
  · constructor
    · have h := (le_div_iff₀ hδ).mp (Int.floor_le (p.1 / δ))
      simpa only [mul_comm] using h
    · have h := (div_lt_iff₀ hδ).mp (Int.lt_floor_add_one (p.1 / δ))
      exact le_of_lt (by simpa only [mul_comm] using h)
  · constructor
    · have h := (le_div_iff₀ hδ).mp (Int.floor_le (p.2 / δ))
      simpa only [mul_comm] using h
    · have h := (div_lt_iff₀ hδ).mp (Int.lt_floor_add_one (p.2 / δ))
      exact le_of_lt (by simpa only [mul_comm] using h)

theorem subset_union_cells {δ : ℝ} (hδ : 0 < δ) (K : Set (ℝ × ℝ)) :
    K ⊆ ⋃ z : cells δ K, cell δ z.val := by
  intro p hp
  obtain ⟨z, hz⟩ := cell_cover hδ p
  exact Set.mem_iUnion.mpr ⟨⟨z, p, hz, hp⟩, hz⟩

private theorem int_bound_of_cell {δ R : ℝ} (hδ : 0 < δ) {a : ℤ} {x : ℝ}
    (hx : -R ≤ x ∧ x ≤ R) (ha : δ * a ≤ x ∧ x ≤ δ * ((a : ℝ) + 1)) :
    -(R / δ + 1) ≤ (a : ℝ) ∧ (a : ℝ) ≤ R / δ + 1 := by
  have hu : (a : ℝ) ≤ R / δ :=
    (le_div_iff₀ hδ).mpr (by nlinarith [ha.1, hx.2])
  have hl : -R / δ ≤ (a : ℝ) + 1 :=
    (div_le_iff₀ hδ).mpr (by nlinarith [ha.2, hx.1])
  rw [neg_div] at hl
  constructor <;> linarith

theorem cells_finite {δ : ℝ} (hδ : 0 < δ) {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) : (cells δ K).Finite := by
  obtain ⟨R, _, hR⟩ := hK.isBounded.exists_pos_norm_le
  obtain ⟨N, hN⟩ := exists_int_ge (R / δ + 1)
  apply ((Set.finite_Icc (-N) N).prod (Set.finite_Icc (-N) N)).subset
  rintro z ⟨p, hp, hpK⟩
  have hp₁ : -R ≤ p.1 ∧ p.1 ≤ R := abs_le.mp ((norm_fst_le p).trans (hR p hpK))
  have hp₂ : -R ≤ p.2 ∧ p.2 ≤ R := abs_le.mp ((norm_snd_le p).trans (hR p hpK))
  obtain ⟨hz₁, hz₁'⟩ := int_bound_of_cell hδ hp₁ hp.1
  obtain ⟨hz₂, hz₂'⟩ := int_bound_of_cell hδ hp₂ hp.2
  have hb₁ : (-(N : ℝ)) ≤ z.1 ∧ (z.1 : ℝ) ≤ N := by constructor <;> linarith
  have hb₂ : (-(N : ℝ)) ≤ z.2 ∧ (z.2 : ℝ) ≤ N := by constructor <;> linarith
  exact ⟨⟨by exact_mod_cast hb₁.1, by exact_mod_cast hb₁.2⟩,
    ⟨by exact_mod_cast hb₂.1, by exact_mod_cast hb₂.2⟩⟩

theorem dist_le_of_mem_cell {δ : ℝ} {z : ℤ × ℤ} {p q : ℝ × ℝ}
    (hp : p ∈ cell δ z) (hq : q ∈ cell δ z) : dist p q ≤ δ := by
  rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq]
  constructor <;> rw [abs_le] <;> constructor <;>
    nlinarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2, hq.1.1, hq.1.2, hq.2.1, hq.2.2]

theorem cell_subset_thickening {δ ε : ℝ} (hδε : δ < ε) {K : Set (ℝ × ℝ)}
    {z : ℤ × ℤ} (hz : z ∈ cells δ K) : cell δ z ⊆ Metric.thickening ε K := by
  obtain ⟨q, hq, hqK⟩ := hz
  intro p hp
  exact Metric.mem_thickening_iff.mpr ⟨q, hqK, (dist_le_of_mem_cell hp hq).trans_lt hδε⟩

theorem cells_disjoint {δ ε : ℝ} (hδε : δ < ε)
    {K L : Set (ℝ × ℝ)}
    (hKL : Disjoint (Metric.thickening ε K) (Metric.thickening ε L)) :
    Disjoint (cells δ K) (cells δ L) := by
  rw [Set.disjoint_left] at hKL ⊢
  intro z hz hz'
  have hzp := hz
  obtain ⟨p, hp, _⟩ := hzp
  exact hKL (cell_subset_thickening hδε hz hp) (cell_subset_thickening hδε hz' hp)

end
end Barnette.SquareGrid
namespace Barnette.SquareGrid

noncomputable section

theorem finite_closed_cover_preconnected {ι α : Type*} [Finite ι] [TopologicalSpace α]
    (H : SimpleGraph ι) (K : Set α) (C : ι → Set α)
    (hK : IsPreconnected K) (hC : ∀ i, IsClosed (C i))
    (hcover : K ⊆ ⋃ i, C i) (hne : ∀ i, (K ∩ C i).Nonempty)
    (hjoin : ∀ p ∈ K, ∀ i j, p ∈ C i → p ∈ C j → H.Reachable i j) :
    H.Preconnected := by
  classical
  intro a b
  by_contra hab
  let U : Set α := ⋃ i : {i // H.Reachable a i}, C i.val
  let W : Set α := ⋃ i : {i // ¬H.Reachable a i}, C i.val
  have hU : IsClosed U := isClosed_iUnion_of_finite (fun i => hC i.val)
  have hW : IsClosed W := isClosed_iUnion_of_finite (fun i => hC i.val)
  have hUW : K ⊆ U ∪ W := by
    intro p hp
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcover hp)
    by_cases hai : H.Reachable a i
    · exact Or.inl (Set.mem_iUnion.mpr ⟨⟨i, hai⟩, hi⟩)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨i, hai⟩, hi⟩)
  have haU : (K ∩ U).Nonempty := by
    obtain ⟨p, hpK, hpa⟩ := hne a
    exact ⟨p, hpK, Set.mem_iUnion.mpr ⟨⟨a, .rfl⟩, hpa⟩⟩
  have hbW : (K ∩ W).Nonempty := by
    obtain ⟨p, hpK, hpb⟩ := hne b
    exact ⟨p, hpK, Set.mem_iUnion.mpr ⟨⟨b, hab⟩, hpb⟩⟩
  obtain ⟨p, hpK, hpU, hpW⟩ :=
    isPreconnected_closed_iff.mp hK U W hU hW hUW haU hbW
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hpU
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hpW
  exact j.property (i.property.trans (hjoin p hpK i.val j.val hi hj))

private theorem coordinates_close {δ : ℝ} (hδ : 0 < δ) {a b : ℤ} {p : ℝ}
    (ha : δ * a ≤ p ∧ p ≤ δ * ((a : ℝ) + 1))
    (hb : δ * b ≤ p ∧ p ≤ δ * ((b : ℝ) + 1)) :
    a ≤ b + 1 ∧ b ≤ a + 1 := by
  have hab : (a : ℝ) ≤ (b : ℝ) + 1 := (mul_le_mul_iff_right₀ hδ).mp (ha.1.trans hb.2)
  have hba : (b : ℝ) ≤ (a : ℝ) + 1 := (mul_le_mul_iff_right₀ hδ).mp (hb.1.trans ha.2)
  exact ⟨by exact_mod_cast hab, by exact_mod_cast hba⟩

theorem reachable_of_common_point {δ : ℝ} (hδ : 0 < δ) {K : Set (ℝ × ℝ)}
    {p : ℝ × ℝ} (hp : p ∈ K) (a b : cells δ K)
    (ha : p ∈ cell δ a.val) (hb : p ∈ cell δ b.val) :
    (graph.induce (cells δ K)).Reachable a b := by
  obtain ⟨hx, hx'⟩ := coordinates_close hδ ha.1 hb.1
  obtain ⟨hy, hy'⟩ := coordinates_close hδ ha.2 hb.2
  let c : cells δ K := ⟨(b.val.1, a.val.2), p, ⟨hb.1, ha.2⟩, hp⟩
  have hac : (graph.induce (cells δ K)).Reachable a c := by
    by_cases h : a.val.1 = b.val.1
    · have heq : a = c := Subtype.ext (Prod.ext h rfl)
      rw [← heq]
    · apply SimpleGraph.Adj.reachable
      change graph.Adj a.val c.val
      exact Or.inl ⟨by dsimp [c]; omega, rfl⟩
  have hcb : (graph.induce (cells δ K)).Reachable c b := by
    by_cases h : a.val.2 = b.val.2
    · have heq : c = b := Subtype.ext (Prod.ext rfl h)
      rw [heq]
    · apply SimpleGraph.Adj.reachable
      change graph.Adj c.val b.val
      exact Or.inr ⟨by dsimp [c]; omega, rfl⟩
  exact hac.trans hcb

theorem cells_connected {δ : ℝ} (hδ : 0 < δ) {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) (hc : IsConnected K) :
    (graph.induce (cells δ K)).Connected := by
  classical
  let _ : Fintype (cells δ K) := (cells_finite hδ hK).fintype
  have hone : Nonempty (cells δ K) := by
    obtain ⟨p, hp⟩ := hc.nonempty
    obtain ⟨z, hz⟩ := cell_cover hδ p
    exact ⟨⟨z, p, hz, hp⟩⟩
  refine ⟨finite_closed_cover_preconnected _ K (fun z : cells δ K => cell δ z.val)
    hc.isPreconnected (fun z => cell_closed _ _) (subset_union_cells hδ K) ?_ ?_⟩
  · intro z
    obtain ⟨p, hp, hpK⟩ := z.property
    exact ⟨p, hpK, hp⟩
  · intro p hp a b ha hb
    exact reachable_of_common_point hδ hp a b ha hb

end
end Barnette.SquareGrid

end OAI

namespace OAI

/-! Disjoint lattice corridors obtained from a crossing-free plane embedding. -/

namespace Barnette

structure CorridorModel {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) where
  branch : V → Set W
  corridor : G.Dart → Set W
  branch_finite : ∀ v, (branch v).Finite
  corridor_finite : ∀ d, (corridor d).Finite
  branch_connected : ∀ v, (H.induce (branch v)).Connected
  corridor_connected : ∀ d, (H.induce (corridor d)).Connected
  branches_disjoint : ∀ v w, v ≠ w → Disjoint (branch v) (branch w)
  corridors_disjoint : ∀ d e, d.edge ≠ e.edge → Disjoint (corridor d) (corridor e)
  nonincident_disjoint : ∀ v d, v ≠ d.fst → v ≠ d.snd →
    Disjoint (branch v) (corridor d)
  incident_meets : ∀ d, (branch d.fst ∩ corridor d).Nonempty ∧
    (branch d.snd ∩ corridor d).Nonempty

namespace PlaneEmbedding

noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] (E : PlaneEmbedding G)

private def allSets : V ⊕ G.Dart → Set (ℝ × ℝ)
  | .inl v => E.branch v
  | .inr d => E.core d

private def apart : V ⊕ G.Dart → V ⊕ G.Dart → Prop
  | .inl v, .inl w => v ≠ w
  | .inl v, .inr d => v ≠ d.fst ∧ v ≠ d.snd
  | .inr d, .inl v => v ≠ d.fst ∧ v ≠ d.snd
  | .inr d, .inr e => d.edge ≠ e.edge

omit [DecidableEq V] [DecidableRel G.Adj] in
private theorem allSets_compact (i : V ⊕ G.Dart) : IsCompact (E.allSets i) := by
  cases i with
  | inl v => exact E.branch_compact v
  | inr d => exact E.core_compact d

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem allSets_disjoint (i j : V ⊕ G.Dart) (h : apart i j) :
    Disjoint (E.allSets i) (E.allSets j) := by
  cases i with
  | inl v =>
    cases j with
    | inl w => exact E.branch_disjoint h
    | inr d => exact E.branch_core_disjoint h.1 h.2
  | inr d =>
    cases j with
    | inl v => exact (E.branch_core_disjoint h.1 h.2).symm
    | inr e => exact E.core_disjoint h

omit [DecidableEq V] in
include E in

theorem exists_lattice_corridor_model : Nonempty (CorridorModel G SquareGrid.graph) := by
  classical
  obtain ⟨ε, hε, hsep⟩ := uniform_thickening E.allSets E.allSets_compact apart E.allSets_disjoint
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := half_pos hε
  have hδε : δ < ε := half_lt_self hε
  have hdis (i j : V ⊕ G.Dart) (h : apart i j) :
      Disjoint (SquareGrid.cells δ (E.allSets i)) (SquareGrid.cells δ (E.allSets j)) :=
    SquareGrid.cells_disjoint hδε (hsep i j h)
  refine ⟨{
    branch := fun v => SquareGrid.cells δ (E.branch v)
    corridor := fun d => SquareGrid.cells δ (E.core d)
    branch_finite := fun v => SquareGrid.cells_finite hδ (E.branch_compact v)
    corridor_finite := fun d => SquareGrid.cells_finite hδ (E.core_compact d)
    branch_connected := fun v => SquareGrid.cells_connected hδ (E.branch_compact v)
      (E.branch_connected v)
    corridor_connected := fun d => SquareGrid.cells_connected hδ (E.core_compact d)
      (E.core_connected d)
    branches_disjoint := fun v w h => hdis (.inl v) (.inl w) h
    corridors_disjoint := fun d e h => hdis (.inr d) (.inr e) h
    nonincident_disjoint := fun v d h₁ h₂ => hdis (.inl v) (.inr d) ⟨h₁, h₂⟩
    incident_meets := ?_
  }⟩
  intro d
  have meets {K L : Set (ℝ × ℝ)} (h : (K ∩ L).Nonempty) :
      (SquareGrid.cells δ K ∩ SquareGrid.cells δ L).Nonempty := by
    obtain ⟨p, hpK, hpL⟩ := h
    obtain ⟨z, hz⟩ := SquareGrid.cell_cover hδ p
    exact ⟨z, ⟨p, hz, hpK⟩, ⟨p, hz, hpL⟩⟩
  exact ⟨meets (E.branch_core_meets d).1, meets (E.branch_core_meets d).2⟩

end
end PlaneEmbedding
end Barnette

end OAI

namespace OAI

/-! Clean finite walks, disjoint grown branches, and lattice minors. -/

namespace Barnette

noncomputable section

structure MinorModel {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) where
  branch : V → Set W
  branch_finite : ∀ v, (branch v).Finite
  branch_connected : ∀ v, (H.induce (branch v)).Connected
  branches_disjoint : ∀ v w, v ≠ w → Disjoint (branch v) (branch w)
  adjacency : ∀ v w, G.Adj v w → ∃ a ∈ branch v, ∃ b ∈ branch w, H.Adj a b

namespace WalkSelection

variable {W : Type*} {H : SimpleGraph W}

theorem shortest_join {A B : Set W}
    (hex : ∃ a ∈ A, ∃ b ∈ B, H.Reachable a b) :
    ∃ (a : W) (_ha : a ∈ A) (b : W) (_hb : b ∈ B) (p : H.Walk a b),
      p.IsPath ∧ (∀ x ∈ p.support, x ∈ A → x = a) ∧
        (∀ x ∈ p.support, x ∈ B → x = b) := by
  classical
  let P : ℕ → Prop := fun n => ∃ a ∈ A, ∃ b ∈ B, ∃ p : H.Walk a b, p.length = n
  have hp : ∃ n, P n := by
    obtain ⟨a, ha, b, hb, ⟨p⟩⟩ := hex
    exact ⟨p.length, a, ha, b, hb, p, rfl⟩
  obtain ⟨a, ha, b, hb, p, hlen⟩ := Nat.find_spec hp
  have minimal {x y : W} (hx : x ∈ A) (hy : y ∈ B) (q : H.Walk x y) :
      p.length ≤ q.length := by
    rw [hlen]
    exact Nat.find_min' hp ⟨x, hx, y, hy, q, rfl⟩
  have hpath : p.IsPath := by
    obtain ⟨q, hq⟩ := p.reachable.exists_walk_length_eq_dist
    apply p.isPath_of_length_eq_dist
    exact le_antisymm (hq ▸ minimal ha hb q) (SimpleGraph.dist_le p)
  refine ⟨a, ha, b, hb, p, hpath, ?_, ?_⟩
  · intro x hx hxA
    by_contra hxa
    have hshort := p.length_dropUntil_lt_length hx hxa
    exact (not_lt_of_ge (minimal hxA hb (p.dropUntil x hx))) hshort
  · intro x hx hxB
    by_contra hxb
    have hshort := p.length_takeUntil_lt_length hx hxb
    exact (not_lt_of_ge (minimal ha hxB (p.takeUntil x hx))) hshort

structure CleanConnection (A B C : Set W) where
  start : W
  finish : W
  start_mem : start ∈ A
  finish_mem : finish ∈ B
  walk : H.Walk start finish
  isPath : walk.IsPath
  support_subset : ∀ x ∈ walk.support, x ∈ C
  clean_start : ∀ x ∈ walk.support, x ∈ A → x = start
  clean_finish : ∀ x ∈ walk.support, x ∈ B → x = finish

theorem exists_clean_connection {A B C : Set W}
    (hC : (H.induce C).Connected) (hA : (A ∩ C).Nonempty) (hB : (B ∩ C).Nonempty) :
    Nonempty (CleanConnection (H := H) A B C) := by
  classical
  obtain ⟨a, ha, haC⟩ := hA
  obtain ⟨b, hb, hbC⟩ := hB
  obtain ⟨u, hu, v, hv, p, hpath, hcleanA, hcleanB⟩ :=
    shortest_join (H := H.induce C) (A := {x | x.val ∈ A}) (B := {x | x.val ∈ B})
      ⟨⟨a, haC⟩, ha, ⟨b, hbC⟩, hb, hC _ _⟩
  let f : H.induce C →g H := ⟨Subtype.val, fun h => h⟩
  let q : H.Walk u.val v.val := p.map f
  have hs : q.support = p.support.map Subtype.val := p.support_map _
  refine ⟨{
    start := u.val
    finish := v.val
    start_mem := hu
    finish_mem := hv
    walk := q
    isPath := hpath.map Subtype.val_injective
    support_subset := ?_
    clean_start := ?_
    clean_finish := ?_
  }⟩
  · intro x hx
    rw [hs] at hx
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hx
    exact z.property
  · intro x hx hxA
    rw [hs] at hx
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
    exact congrArg Subtype.val (hcleanA z hz hxA)
  · intro x hx hxB
    rw [hs] at hx
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
    exact congrArg Subtype.val (hcleanB z hz hxB)

namespace CleanConnection
variable {A B C : Set W} (p : CleanConnection (H := H) A B C)

def leftSet : Set W := {x | x ∈ p.walk.dropLast.support}

theorem leftSet_finite : p.leftSet.Finite := p.walk.dropLast.support.finite_toSet

theorem leftSet_connected : (H.induce p.leftSet).Connected :=
  p.walk.dropLast.connected_induce_support

theorem start_mem_leftSet : p.start ∈ p.leftSet := p.walk.dropLast.start_mem_support

theorem leftSet_subset : p.leftSet ⊆ C := by
  intro x hx
  apply p.support_subset x
  exact (p.walk.isSubwalk_take _).support_subset hx

theorem leftSet_disjoint_finish (hAB : Disjoint A B) : Disjoint p.leftSet B := by
  have hne : p.start ≠ p.finish := by
    intro heq
    exact Set.disjoint_left.mp hAB p.start_mem (heq ▸ p.finish_mem)
  have hn : ¬p.walk.Nil := SimpleGraph.Walk.not_nil_of_ne hne
  have hd := p.isPath.support_nodup
  rw [← p.walk.support_dropLast_concat hn] at hd
  have hfinish : p.finish ∉ p.leftSet := by
    intro h
    exact hd.disjoint h (by simp)
  rw [Set.disjoint_left]
  intro x hx hxB
  have hs : x ∈ p.walk.support := (p.walk.isSubwalk_take _).support_subset hx
  have heq := p.clean_finish x hs hxB
  exact hfinish (heq ▸ hx)

theorem leftSet_adj_finish (hAB : Disjoint A B) :
    ∃ a ∈ p.leftSet, H.Adj a p.finish := by
  have hne : p.start ≠ p.finish := by
    intro heq
    exact Set.disjoint_left.mp hAB p.start_mem (heq ▸ p.finish_mem)
  exact ⟨p.walk.penultimate, p.walk.dropLast.end_mem_support,
    p.walk.adj_penultimate (SimpleGraph.Walk.not_nil_of_ne hne)⟩

end CleanConnection

end WalkSelection
end
end Barnette

namespace Barnette

namespace CorridorModel
noncomputable section
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

private theorem exists_edgeDart (e : G.edgeSet) : ∃ d : G.Dart, d.edge = e.val := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.inductionOn with
  | _ a b => exact ⟨⟨(a, b), he⟩, rfl⟩

def edgeDart (e : G.edgeSet) : G.Dart := Classical.choose (exists_edgeDart e)

@[simp] theorem edgeDart_edge (e : G.edgeSet) : (edgeDart e).edge = e.val :=
  Classical.choose_spec (exists_edgeDart e)

variable (M : CorridorModel G H)

def connection (e : G.edgeSet) : WalkSelection.CleanConnection (H := H)
    (M.branch (edgeDart e).fst) (M.branch (edgeDart e).snd) (M.corridor (edgeDart e)) :=
  Classical.choice (WalkSelection.exists_clean_connection
    (M.corridor_connected _) (M.incident_meets _).1 (M.incident_meets _).2)

def extension (e : G.edgeSet) : Set W := (M.connection e).leftSet

theorem extension_finite (e : G.edgeSet) : (M.extension e).Finite :=
  (M.connection e).leftSet_finite

theorem extension_connected (e : G.edgeSet) : (H.induce (M.extension e)).Connected :=
  (M.connection e).leftSet_connected

theorem extension_subset (e : G.edgeSet) : M.extension e ⊆ M.corridor (edgeDart e) :=
  (M.connection e).leftSet_subset

theorem extension_disjoint_branch (e : G.edgeSet) (v : V) (hv : v ≠ (edgeDart e).fst) :
    Disjoint (M.extension e) (M.branch v) := by
  by_cases hs : v = (edgeDart e).snd
  · subst v
    exact (M.connection e).leftSet_disjoint_finish
      (M.branches_disjoint _ _ (edgeDart e).fst_ne_snd)
  · exact ((M.nonincident_disjoint _ _ hv hs).mono_right (M.extension_subset e)).symm

theorem extensions_disjoint (e f : G.edgeSet) (hef : e ≠ f) :
    Disjoint (M.extension e) (M.extension f) := by
  have hne : (edgeDart e).edge ≠ (edgeDart f).edge := by
    simpa only [edgeDart_edge] using (fun h => hef (Subtype.ext h) : e.val ≠ f.val)
  exact (M.corridors_disjoint _ _ hne).mono (M.extension_subset e) (M.extension_subset f)

def grownBranch (v : V) : Set W := M.branch v ∪
  ⋃ e : {e : G.edgeSet // (edgeDart e).fst = v}, M.extension e.val

theorem branch_subset_grown (v : V) : M.branch v ⊆ M.grownBranch v :=
  Set.subset_union_left

theorem extension_subset_grown (e : G.edgeSet) : M.extension e ⊆ M.grownBranch (edgeDart e).fst :=
  fun _ hx => Or.inr (Set.mem_iUnion.mpr ⟨⟨e, rfl⟩, hx⟩)

theorem grownBranch_connected (v : V) : (H.induce (M.grownBranch v)).Connected := by
  obtain ⟨⟨a, ha⟩⟩ := (M.branch_connected v).nonempty
  apply H.induce_connected_of_patches a (M.branch_subset_grown v ha)
  intro x hx
  rcases hx with hx | hx
  · exact ⟨M.branch v, M.branch_subset_grown v, ha, hx, M.branch_connected v _ _⟩
  · obtain ⟨⟨e, he⟩, hx⟩ := Set.mem_iUnion.mp hx
    have hext : M.extension e ⊆ M.grownBranch v := by
      simpa only [he] using M.extension_subset_grown e
    have hi : (M.branch v ∩ M.extension e).Nonempty := by
      refine ⟨(M.connection e).start, ?_, (M.connection e).start_mem_leftSet⟩
      simpa only [he] using (M.connection e).start_mem
    exact ⟨M.branch v ∪ M.extension e,
      Set.union_subset (M.branch_subset_grown v) hext, Or.inl ha, Or.inr hx,
      SimpleGraph.induce_union_connected (M.branch_connected v).preconnected
        (M.extension_connected e).preconnected hi _ _⟩

theorem grownBranches_disjoint (v w : V) (hvw : v ≠ w) :
    Disjoint (M.grownBranch v) (M.grownBranch w) := by
  rw [Set.disjoint_left]
  intro x hx hy
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact Set.disjoint_left.mp (M.branches_disjoint v w hvw) hx hy
  · obtain ⟨⟨e, he⟩, hy⟩ := Set.mem_iUnion.mp hy
    exact Set.disjoint_left.mp (M.extension_disjoint_branch e v (he ▸ hvw)) hy hx
  · obtain ⟨⟨e, he⟩, hx⟩ := Set.mem_iUnion.mp hx
    exact Set.disjoint_left.mp (M.extension_disjoint_branch e w (he ▸ hvw.symm)) hx hy
  · obtain ⟨⟨e, he⟩, hx⟩ := Set.mem_iUnion.mp hx
    obtain ⟨⟨f, hf⟩, hy⟩ := Set.mem_iUnion.mp hy
    have hef : e ≠ f := by
      intro h
      subst f
      exact hvw (he.symm.trans hf)
    exact Set.disjoint_left.mp (M.extensions_disjoint e f hef) hx hy

theorem grownBranch_adjacency (v w : V) (hvw : G.Adj v w) :
    ∃ a ∈ M.grownBranch v, ∃ b ∈ M.grownBranch w, H.Adj a b := by
  let e : G.edgeSet := ⟨s(v, w), hvw⟩
  have hAB := M.branches_disjoint _ _ (edgeDart e).fst_ne_snd
  obtain ⟨a, ha, hadj⟩ := (M.connection e).leftSet_adj_finish hAB
  have ha' : a ∈ M.grownBranch (edgeDart e).fst := M.extension_subset_grown e ha
  have hb' : (M.connection e).finish ∈ M.grownBranch (edgeDart e).snd :=
    M.branch_subset_grown _ (M.connection e).finish_mem
  have hd : (edgeDart e).edge = s(v, w) := edgeDart_edge e
  rcases SimpleGraph.dart_edge_eq_mk'_iff'.mp hd with ⟨h₁, h₂⟩ | ⟨h₂, h₁⟩
  · exact ⟨a, h₁ ▸ ha', (M.connection e).finish, h₂ ▸ hb', hadj⟩
  · exact ⟨(M.connection e).finish, h₁ ▸ hb', a, h₂ ▸ ha', hadj.symm⟩

variable [Fintype V]

theorem grownBranch_finite (v : V) : (M.grownBranch v).Finite := by
  classical
  exact (M.branch_finite v).union (Set.finite_iUnion (fun e => M.extension_finite e.val))

def toMinorModel : MinorModel G H where
  branch := M.grownBranch
  branch_finite := M.grownBranch_finite
  branch_connected := M.grownBranch_connected
  branches_disjoint := M.grownBranches_disjoint
  adjacency := M.grownBranch_adjacency

end
end CorridorModel
end Barnette

namespace Barnette.PlaneEmbedding
noncomputable section
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

theorem exists_lattice_minor_model (E : PlaneEmbedding G) :
    Nonempty (MinorModel G SquareGrid.graph) := by
  classical
  obtain ⟨M⟩ := E.exists_lattice_corridor_model
  exact ⟨M.toMinorModel⟩
end
end Barnette.PlaneEmbedding

end OAI

namespace OAI

/-! Extending disjoint connected branches to a connected vertex partition. -/

namespace Barnette
noncomputable section
open scoped Classical

namespace BranchPartition
variable {V W : Type*} [Fintype V] [Fintype W] [Nonempty V]
  (H : SimpleGraph W)

omit [Fintype W] in
lemma walk_crosses_boundary {S : Set W} {v w : W} (p : H.Walk v w)
    (hv : v ∈ S) (hw : w ∉ S) :
    ∃ a ∈ S, ∃ b ∉ S, H.Adj a b := by
  induction p with
  | nil => exact (hw hv).elim
  | @cons u z w h p ih =>
    by_cases hz : z ∈ S
    · exact ih hz hw
    · exact ⟨u, hv, z, hz, h⟩

theorem extend (hH : H.Connected) (B₀ : V → Set W)
    (hB₀ : ∀ v, (H.induce (B₀ v)).Connected)
    (hd₀ : ∀ v w, v ≠ w → Disjoint (B₀ v) (B₀ w)) :
    ∃ B : V → Set W,
      (∀ v, B₀ v ⊆ B v) ∧
      (∀ v, (H.induce (B v)).Connected) ∧
      (∀ v w, v ≠ w → Disjoint (B v) (B w)) ∧
      (∀ w, ∃ v, w ∈ B v) := by
  let S : Set (V → Set W) := {B | (∀ v, B₀ v ⊆ B v) ∧
    (∀ v, (H.induce (B v)).Connected) ∧
    (∀ v w, v ≠ w → Disjoint (B v) (B w))}
  let size (B : V → Set W) := (⋃ v, B v).ncard
  have hS : S.Nonempty := ⟨B₀, fun _ => Set.Subset.rfl, hB₀, hd₀⟩
  obtain ⟨B, hB, hmax⟩ := S.exists_max_image size (Set.toFinite _) hS
  refine ⟨B, hB.1, hB.2.1, hB.2.2, ?_⟩
  intro w
  by_contra hw
  have hwU : w ∉ ⋃ v, B v := by simpa only [Set.mem_iUnion] using hw
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨a₀⟩ := (hB.2.1 v₀).nonempty
  obtain ⟨p⟩ := hH a₀.val w
  obtain ⟨a, ha, b, hb, hab⟩ := walk_crosses_boundary H p
    (Set.mem_iUnion.mpr ⟨v₀, a₀.property⟩) hwU
  obtain ⟨v, hv⟩ := Set.mem_iUnion.mp ha
  let B' : V → Set W := fun z => if z = v then insert b (B v) else B z
  have hle : ∀ z, B z ⊆ B' z := by
    intro z x hx
    by_cases hz : z = v
    · subst z; simp only [B', ite_true]; exact Set.mem_insert_of_mem _ hx
    · simpa only [B', hz, ite_false] using hx
  have hB' : B' ∈ S := by
    refine ⟨fun z => (hB.1 z).trans (hle z), ?_, ?_⟩
    · intro z
      by_cases hz : z = v
      · subst z
        have hsingle : (H.induce ({b} : Set W)).Preconnected := by
          intro x y
          have he : x = y := Subsingleton.elim _ _
          subst y
          exact .rfl
        have hh := SimpleGraph.connected_induce_union (hB.2.1 v).preconnected hsingle
          hv (show b ∈ ({b} : Set W) by simp) hab
        rw [show B' v = insert b (B v) by simp [B']]
        rw [Set.union_singleton] at hh
        exact hh
      · rw [show B' z = B z by simp [B', hz]]
        exact hB.2.1 z
    · intro z t hzt
      rw [Set.disjoint_left]
      intro x hxz hxt
      by_cases hz : z = v
      · subst z
        have ht : t ≠ v := Ne.symm hzt
        simp only [B', ite_true, Set.mem_insert_iff] at hxz
        rw [show B' t = B t by simp only [B', ht, ite_false]] at hxt
        rcases hxz with rfl | hxz
        · exact hb (Set.mem_iUnion.mpr ⟨t, hxt⟩)
        · exact Set.disjoint_left.mp (hB.2.2 v t hzt) hxz hxt
      · rw [show B' z = B z by simp only [B', hz, ite_false]] at hxz
        by_cases ht : t = v
        · subst t
          simp only [B', ite_true, Set.mem_insert_iff] at hxt
          rcases hxt with rfl | hxt
          · exact hb (Set.mem_iUnion.mpr ⟨z, hxz⟩)
          · exact Set.disjoint_left.mp (hB.2.2 z v hzt) hxz hxt
        · rw [show B' t = B t by simp only [B', ht, ite_false]] at hxt
          exact Set.disjoint_left.mp (hB.2.2 z t hzt) hxz hxt
  have hstrict : (⋃ z, B z) ⊂ ⋃ z, B' z := by
    refine ⟨Set.iUnion_mono hle, ?_⟩
    intro hh
    apply hb (hh ?_)
    exact Set.mem_iUnion.mpr ⟨v, by simp [B']⟩
  exact (not_lt_of_ge (hmax B' hB')) (Set.ncard_lt_ncard hstrict)

omit [Fintype V] [Fintype W] [Nonempty V] in

theorem quotient (B : V → Set W)
    (hB : ∀ v, (H.induce (B v)).Connected)
    (hd : ∀ v w, v ≠ w → Disjoint (B v) (B w))
    (hcover : ∀ w, ∃ v, w ∈ B v) :
    ∃ q : W → V, Function.Surjective q ∧ (∀ w v, q w = v ↔ w ∈ B v) := by
  choose q hq using hcover
  have he (w : W) (v : V) : q w = v ↔ w ∈ B v := by
    constructor
    · intro hv; exact hv ▸ hq w
    · intro hw
      by_contra hne
      exact Set.disjoint_left.mp (hd (q w) v hne) (hq w) hw
  refine ⟨q, ?_, he⟩
  intro v
  obtain ⟨w⟩ := (hB v).nonempty
  exact ⟨w.val, (he w.val v).mpr w.property⟩

end BranchPartition
end
end Barnette

end OAI

namespace OAI

/-! Rectangular primal and dual networks and finite lattice containment. -/

namespace Barnette.RectangularDual
noncomputable section

abbrev Vertex (n m : ℕ) := Fin (n + 1) × Fin (m + 1)
abbrev Edge (n m : ℕ) := (Fin n × Fin (m + 1)) ⊕ (Fin (n + 1) × Fin m)
abbrev Face (n m : ℕ) := Option (Fin n × Fin m)

def primal (n m : ℕ) : Network (Vertex n m) (Edge n m) where
  tail := Sum.elim (fun e => (e.1.castSucc, e.2)) (fun e => (e.1, e.2.castSucc))
  head := Sum.elim (fun e => (e.1.succ, e.2)) (fun e => (e.1, e.2.succ))

def lower {n : ℕ} : Fin (n + 1) → Option (Fin n) := Fin.cases none some
def upper {n : ℕ} : Fin (n + 1) → Option (Fin n) := Fin.lastCases none some

def dual (n m : ℕ) : Network (Face n m) (Edge n m) where
  tail := Sum.elim
    (fun e => (lower e.2).map (fun j => (e.1, j)))
    (fun e => (upper e.1).map (fun i => (i, e.2)))
  head := Sum.elim
    (fun e => (upper e.2).map (fun j => (e.1, j)))
    (fun e => (lower e.1).map (fun i => (i, e.2)))

def lowerValue {n : ℕ} (f : Fin n → ℝ) : Fin (n + 1) → ℝ := Fin.cases 0 f
def upperValue {n : ℕ} (f : Fin n → ℝ) : Fin (n + 1) → ℝ := Fin.lastCases 0 f

def stepCoeff {n : ℕ} (v : Fin (n + 1)) (e : Fin n) : ℝ :=
  (if e.succ = v then 1 else 0) - (if e.castSucc = v then 1 else 0)

lemma sum_succ {n : ℕ} (f : Fin n → ℝ) (v : Fin (n + 1)) :
    (∑ i, if i.succ = v then f i else 0) = lowerValue f v := by
  induction v using Fin.cases with
  | zero => simp [lowerValue]
  | succ v => simp [lowerValue]

lemma sum_castSucc {n : ℕ} (f : Fin n → ℝ) (v : Fin (n + 1)) :
    (∑ i, if i.castSucc = v then f i else 0) = upperValue f v := by
  induction v using Fin.lastCases with
  | last => simp [upperValue, Fin.castSucc_ne_last]
  | cast v => simp [upperValue]

lemma sum_stepCoeff {n : ℕ} (f : Fin n → ℝ) (v : Fin (n + 1)) :
    (∑ i, stepCoeff v i * f i) = lowerValue f v - upperValue f v := by
  simp only [stepCoeff, sub_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_sub_distrib, sum_succ, sum_castSucc]

lemma lower_eval {n : ℕ} (f : Fin n → ℝ) (v : Fin (n + 1)) :
    (lower v).elim 0 f = lowerValue f v := by
  induction v using Fin.cases <;> simp [lower, lowerValue]

lemma upper_eval {n : ℕ} (f : Fin n → ℝ) (v : Fin (n + 1)) :
    (upper v).elim 0 f = upperValue f v := by
  induction v using Fin.lastCases <;> simp [upper, upperValue]

def potential {n m : ℕ} (f : Fin n × Fin m → ℝ) : Face n m → ℝ :=
  fun z => z.elim 0 f

lemma eval_map {A B : Type*} (g : B → ℝ) (f : A → B) (z : Option A) :
    (z.map f).elim 0 g = z.elim 0 (g ∘ f) := by cases z <;> rfl

lemma dual_horizontal {n m : ℕ} (f : Fin n × Fin m → ℝ)
    (i : Fin n) (j : Fin (m + 1)) :
    (dual n m).gradient (potential f) (.inl (i, j)) =
      -∑ q, stepCoeff j q * f (i, q) := by
  change ((upper j).map _).elim 0 f - ((lower j).map _).elim 0 f = _
  rw [eval_map, eval_map, upper_eval, lower_eval, sum_stepCoeff]
  dsimp only [Function.comp_def]
  ring

lemma dual_vertical {n m : ℕ} (f : Fin n × Fin m → ℝ)
    (i : Fin (n + 1)) (j : Fin m) :
    (dual n m).gradient (potential f) (.inr (i, j)) =
      ∑ p, stepCoeff i p * f (p, j) := by
  change ((lower i).map _).elim 0 f - ((upper i).map _).elim 0 f = _
  rw [eval_map, eval_map, upper_eval, lower_eval, sum_stepCoeff]
  rfl

lemma boundary_formula {n m : ℕ} (x : Edge n m → ℝ) (i : Fin (n + 1))
    (j : Fin (m + 1)) :
    (primal n m).boundary x (i, j) =
      (∑ p, stepCoeff i p * x (.inl (p, j))) +
      (∑ q, stepCoeff j q * x (.inr (i, q))) := by
  classical
  rw [Network.boundary_apply, Fintype.sum_sum_type]
  simp only [primal, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq,
    Fintype.sum_prod_type, stepCoeff, sub_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_sub_distrib, ite_and]
  simp

lemma orthogonal_potential (n m : ℕ) (f : Fin n × Fin m → ℝ) :
    (primal n m).boundary ((dual n m).gradient (potential f)) = 0 := by
  ext ⟨i, j⟩
  rw [boundary_formula]
  simp only [dual_horizontal, dual_vertical, mul_neg, Finset.sum_neg_distrib,
    Finset.mul_sum]
  rw [Finset.sum_comm (f := fun q p => stepCoeff j q * (stepCoeff i p * f (p, q)))]
  have he : (∑ p, ∑ q, stepCoeff j q * (stepCoeff i p * f (p, q))) =
      ∑ p, ∑ q, stepCoeff i p * (stepCoeff j q * f (p, q)) := by
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro q _
    ring
  rw [he]
  exact neg_add_cancel _

lemma orthogonal (n m : ℕ) (f : Face n m → ℝ) :
    (primal n m).boundary ((dual n m).gradient f) = 0 := by
  let g : Fin n × Fin m → ℝ := fun t => f (some t) - f none
  have hf : f = potential g + (fun _ => f none) := by
    ext z
    cases z <;> simp [potential, g]
  rw [hf, map_add, Network.gradient_const, add_zero]
  exact orthogonal_potential n m g

lemma horizontal_adj {n m : ℕ} (i : Fin n) (j : Fin (m + 1)) :
    (primal n m).graph.Adj (i.castSucc, j) (i.succ, j) := by
  refine ⟨?_, .inl (i, j), Or.inl ⟨rfl, rfl⟩⟩
  intro h
  have hh := congrArg (fun z : Vertex n m => z.1.val) h
  simp only [Fin.val_castSucc, Fin.val_succ] at hh
  omega

lemma vertical_adj {n m : ℕ} (i : Fin (n + 1)) (j : Fin m) :
    (primal n m).graph.Adj (i, j.castSucc) (i, j.succ) := by
  refine ⟨?_, .inr (i, j), Or.inl ⟨rfl, rfl⟩⟩
  intro h
  have hh := congrArg (fun z : Vertex n m => z.2.val) h
  simp only [Fin.val_castSucc, Fin.val_succ] at hh
  omega

lemma primal_connected (n m : ℕ) : (primal n m).graph.Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨(0, 0), ?_⟩
  rintro ⟨i, j⟩
  have hv : (primal n m).graph.Reachable (0, 0) (0, j) := by
    induction j using Fin.induction with
    | zero => exact .rfl
    | succ j ih => exact ih.trans (vertical_adj (0 : Fin (n + 1)) j).reachable
  have hh : (primal n m).graph.Reachable (0, j) (i, j) := by
    induction i using Fin.induction with
    | zero => exact .rfl
    | succ i ih => exact ih.trans (horizontal_adj i j).reachable
  exact hv.trans hh

lemma dual_connected (n m : ℕ) : (dual n m).graph.Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨none, ?_⟩
  intro z
  cases z with
  | none => exact .rfl
  | some z =>
    obtain ⟨i, j⟩ := z
    cases n with
    | zero => exact isEmptyElim i
    | succ n =>
      induction i using Fin.induction with
      | zero =>
        have h := ((dual (n + 1) m).edge_reachable (.inr (0, j))).symm
        have hu : upper (0 : Fin (n + 2)) = some (0 : Fin (n + 1)) := by
          change upper (0 : Fin (n + 1)).castSucc = _
          exact Fin.lastCases_castSucc _
        simpa only [dual, Sum.elim_inr, lower, Fin.cases_zero, hu,
          Option.map_none, Option.map_some] using h
      | succ i ih =>
        have h := ((dual (n + 1) m).edge_reachable (.inr (i.succ.castSucc, j))).symm
        have hl : lower i.succ.castSucc = some i.castSucc := by
          have he : i.succ.castSucc = i.castSucc.succ := by ext; rfl
          rw [he]
          simp [lower]
        have hu : upper i.succ.castSucc = some i.succ := Fin.lastCases_castSucc _
        exact ih.trans (by
          simpa only [dual, Sum.elim_inr, hl, hu, Option.map_some] using h)

theorem grid_duality (n m : ℕ) : (primal n m).Duality (dual n m) := by
  apply Network.duality_of_orth_card (primal n m) (dual n m)
    (primal_connected n m) (dual_connected n m)
  · simp only [Vertex, Face, Edge, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_option, Fintype.card_sum]
    ring
  · exact orthogonal n m

end
end Barnette.RectangularDual

namespace Barnette.MinorModel
noncomputable section
open scoped Classical
variable {V W U : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
  {J : SimpleGraph U} [Fintype U]

def pullHost (M : MinorModel G H) (f : J ↪g H)
    (hf : ∀ v, M.branch v ⊆ Set.range f) : MinorModel G J where
  branch v := f ⁻¹' M.branch v
  branch_finite _ := Set.toFinite _
  branch_connected v := by
    let g : {x // f x ∈ M.branch v} → M.branch v := fun x => ⟨f x.val, x.property⟩
    have hg : Function.Bijective g := by
      refine ⟨?_, ?_⟩
      · intro x y hxy
        apply Subtype.ext
        exact f.injective (congrArg Subtype.val hxy)
      · intro y
        obtain ⟨x, hx⟩ := hf v y.property
        refine ⟨⟨x, hx ▸ y.property⟩, ?_⟩
        exact Subtype.ext hx
    let e : J.induce (f ⁻¹' M.branch v) ≃g H.induce (M.branch v) :=
      { toEquiv := Equiv.ofBijective g hg
        map_rel_iff' := by intro x y; exact f.map_rel_iff }
    exact e.connected_iff.mpr (M.branch_connected v)
  branches_disjoint v w hvw := (M.branches_disjoint v w hvw).preimage f
  adjacency v w h := by
    obtain ⟨a, ha, b, hb, hab⟩ := M.adjacency v w h
    obtain ⟨a', rfl⟩ := hf v ha
    obtain ⟨b', rfl⟩ := hf w hb
    exact ⟨a', ha, b', hb, f.map_rel_iff.mp hab⟩
end
end Barnette.MinorModel

namespace Barnette.RectangularDual
noncomputable section
open scoped Classical

lemma primal_adj_iff {n m : ℕ} (p q : Vertex n m) :
    (primal n m).graph.Adj p q ↔
      ((p.1.val + 1 = q.1.val ∨ q.1.val + 1 = p.1.val) ∧ p.2 = q.2) ∨
      ((p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val) ∧ p.1 = q.1) := by
  constructor
  · rintro ⟨_, e, he⟩
    rcases e with ⟨i, j⟩ | ⟨i, j⟩ <;>
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [primal]
  · have hx (a b : Vertex n m) (h : a.1.val + 1 = b.1.val) (hj : a.2 = b.2) :
        (primal n m).graph.Adj a b := by
      have hi : a.1.val < n := by have := b.1.isLt; omega
      refine ⟨?_, .inl (⟨a.1.val, hi⟩, a.2), Or.inl ⟨?_, ?_⟩⟩
      · intro he; have hh := congrArg (fun x : Vertex n m => x.1.val) he; omega
      · apply Prod.ext <;> rfl
      · apply Prod.ext
        · apply Fin.ext; exact h
        · exact hj
    have hy (a b : Vertex n m) (h : a.2.val + 1 = b.2.val) (hi : a.1 = b.1) :
        (primal n m).graph.Adj a b := by
      have hj : a.2.val < m := by have := b.2.isLt; omega
      refine ⟨?_, .inr (a.1, ⟨a.2.val, hj⟩), Or.inl ⟨?_, ?_⟩⟩
      · intro he; have hh := congrArg (fun x : Vertex n m => x.2.val) he; omega
      · apply Prod.ext <;> rfl
      · apply Prod.ext
        · exact hi
        · apply Fin.ext; exact h
    rintro (⟨h | h, hj⟩ | ⟨h | h, hi⟩)
    · exact hx p q h hj
    · exact (hx q p h hj.symm).symm
    · exact hy p q h hi
    · exact (hy q p h hi.symm).symm

def latticePoint (r : ℕ) (p : Vertex (2 * r) (2 * r)) : ℤ × ℤ :=
  ((p.1.val : ℤ) - r, (p.2.val : ℤ) - r)

lemma latticePoint_injective (r : ℕ) : Function.Injective (latticePoint r) := by
  intro p q h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  dsimp [latticePoint] at h₁ h₂
  apply Prod.ext <;> apply Fin.ext <;> omega

def latticeEmbedding (r : ℕ) : (primal (2 * r) (2 * r)).graph ↪g SquareGrid.graph where
  toFun := latticePoint r
  inj' := latticePoint_injective r
  map_rel_iff' := by
    intro p q
    rw [primal_adj_iff]
    change SquareGrid.graph.Adj (latticePoint r p) (latticePoint r q) ↔ _
    simp only [SquareGrid.graph, latticePoint, Fin.ext_iff]
    omega

lemma bounded_mem_range (r : ℕ) (z : ℤ × ℤ)
    (h₁ : z.1.natAbs ≤ r) (h₂ : z.2.natAbs ≤ r) :
    z ∈ Set.range (latticeEmbedding r) := by
  have ha : z.1 ≤ (z.1.natAbs : ℤ) := Int.le_natAbs
  have hb : -z.1 ≤ (z.1.natAbs : ℤ) := by simpa using (Int.le_natAbs (a := -z.1))
  have hc : z.2 ≤ (z.2.natAbs : ℤ) := Int.le_natAbs
  have hd : -z.2 ≤ (z.2.natAbs : ℤ) := by simpa using (Int.le_natAbs (a := -z.2))
  refine ⟨(⟨(z.1 + r).toNat, ?_⟩, ⟨(z.2 + r).toNat, ?_⟩), ?_⟩
  · omega
  · omega
  · apply Prod.ext <;> dsimp [latticeEmbedding, latticePoint] <;> omega

lemma finite_subset_box (s : Set (ℤ × ℤ)) (hs : s.Finite) :
    ∃ r : ℕ, s ⊆ Set.range (latticeEmbedding r) := by
  let r := ∑ z ∈ hs.toFinset, (z.1.natAbs + z.2.natAbs)
  refine ⟨r, ?_⟩
  intro z hz
  have hle : z.1.natAbs + z.2.natAbs ≤ r :=
    Finset.single_le_sum (f := fun z : ℤ × ℤ => z.1.natAbs + z.2.natAbs)
      (fun _ _ => Nat.zero_le _) (hs.mem_toFinset.mpr hz)
  exact bounded_mem_range r z (by omega) (by omega)

theorem lattice_minor_in_rectangle {V : Type*} [Fintype V] {G : SimpleGraph V}
    (M : MinorModel G SquareGrid.graph) :
    ∃ r : ℕ, Nonempty (MinorModel G (primal (2 * r) (2 * r)).graph) := by
  let s := ⋃ v, M.branch v
  have hs : s.Finite := Set.finite_iUnion M.branch_finite
  obtain ⟨r, hr⟩ := finite_subset_box s hs
  refine ⟨r, ⟨M.pullHost (latticeEmbedding r) ?_⟩⟩
  intro v z hz
  exact hr (Set.mem_iUnion.mpr ⟨v, hz⟩)

end
end Barnette.RectangularDual

end OAI

namespace OAI

/-! Graph realization and exact finite duality for topological plane embeddings. -/

namespace Barnette.Network
noncomputable section
open scoped Classical
variable {V W E : Type*} [Fintype V] [Fintype W] [Fintype E]

def Realizes (G : SimpleGraph V) (M : Network V G.edgeSet) : Prop :=
  ∀ e, s(M.tail e, M.head e) = e.val

omit [Fintype V] in
lemma Realizes.graph_eq {G : SimpleGraph V} {M : Network V G.edgeSet}
    (h : M.Realizes G) : M.graph = G := by
  ext v w
  constructor
  · rintro ⟨_, e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact G.mem_edgeSet.mp ((h e).symm ▸ e.property)
    · exact (G.mem_edgeSet.mp ((h e).symm ▸ e.property)).symm
  · intro hvw
    let e : G.edgeSet := ⟨s(v,w), hvw⟩
    refine ⟨hvw.ne, e, ?_⟩
    have he := h e
    change s(M.tail e, M.head e) = s(v,w) at he
    exact Sym2.eq_iff.mp he

omit [Fintype V] in
lemma Realizes.loopless {G : SimpleGraph V} {M : Network V G.edgeSet}
    (h : M.Realizes G) (e : G.edgeSet) : M.tail e ≠ M.head e := by
  have he : G.Adj (M.tail e) (M.head e) := G.mem_edgeSet.mp ((h e).symm ▸ e.property)
  exact he.ne

omit [Fintype V] in
lemma exists_dart_for_edge (G : SimpleGraph V) (e : G.edgeSet) :
    ∃ d : G.Dart, d.edge = e.val := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.inductionOn with
  | hf x y => exact ⟨⟨(x,y), he⟩, rfl⟩

omit [Fintype V] [Fintype W] [Fintype E] in
lemma connectedFibers_of_partition (N : Network W E) (q : W → V)
    (B : V → Set W) (hB : ∀ v, (N.graph.induce (B v)).Connected)
    (hmem : ∀ w v, q w = v ↔ w ∈ B v) : N.ConnectedFibers q := by
  intro x y hxy
  let T := N.restrict (Subtype.val : N.internal q → E)
  let f : N.graph.induce (B (q x)) →g T.graph := {
    toFun := Subtype.val
    map_rel' := by
      intro a b hab
      rcases hab with ⟨hne, e, he⟩
      have ha : q a.val = q x := (hmem _ _).mpr a.property
      have hb : q b.val = q x := (hmem _ _).mpr b.property
      have hei : e ∈ N.internal q := by
        rcases he with ⟨ht, hh⟩ | ⟨ht, hh⟩
        · change q (N.tail e) = q (N.head e)
          rw [ht, hh]; exact ha.trans hb.symm
        · change q (N.tail e) = q (N.head e)
          rw [ht, hh]; exact hb.trans ha.symm
      exact ⟨hne, ⟨e, hei⟩, he⟩ }
  have hx : x ∈ B (q x) := (hmem x (q x)).mp rfl
  have hy : y ∈ B (q x) := (hmem y (q x)).mp hxy.symm
  exact ((hB (q x)) ⟨x,hx⟩ ⟨y,hy⟩).map f

omit [Fintype E] in

theorem minor_quotient {G : SimpleGraph V} (hG : G.Connected)
    (N : Network W E) (hN : N.graph.Connected) (M : MinorModel G N.graph) :
    ∃ (q : W → V) (j : G.edgeSet → E), Function.Surjective q ∧
      N.ConnectedFibers q ∧ Function.Injective j ∧
      ((N.mapVertices q).restrict j).Realizes G := by
  have : Nonempty V := hG.nonempty
  obtain ⟨B, hsub, hconn, hdisj, hcover⟩ := BranchPartition.extend N.graph hN
    M.branch M.branch_connected M.branches_disjoint
  obtain ⟨q, hq, hmem⟩ := BranchPartition.quotient N.graph B hconn hdisj hcover
  choose d hd using exists_dart_for_edge G
  have hex (e : G.edgeSet) : ∃ k : E, s(q (N.tail k), q (N.head k)) = e.val := by
    obtain ⟨a, ha, b, hb, _, k, hk⟩ := M.adjacency (d e).fst (d e).snd (d e).adj
    have ha' : q a = (d e).fst := (hmem _ _).mpr (hsub _ ha)
    have hb' : q b = (d e).snd := (hmem _ _).mpr (hsub _ hb)
    refine ⟨k, ?_⟩
    rcases hk with ⟨ht, hh⟩ | ⟨ht, hh⟩
    · rw [ht, hh, ha', hb']; exact hd e
    · rw [ht, hh, ha', hb', Sym2.eq_swap]; exact hd e
  choose j hj using hex
  refine ⟨q, j, hq, N.connectedFibers_of_partition q B hconn hmem, ?_, hj⟩
  intro e f hef
  apply Subtype.ext
  exact (hj e).symm.trans ((congrArg (fun k => s(q (N.tail k), q (N.head k))) hef).trans (hj f))

universe uF
variable {F : Type uF} [Fintype F]

theorem Duality.graphMinor {G : SimpleGraph V} (hG : G.Connected)
    (N : Network W E) (D : Network F E) (h : N.Duality D)
    (M : MinorModel G N.graph) :
    ∃ (P : Network V G.edgeSet) (L : Type uF) (_ : Fintype L) (Q : Network L G.edgeSet),
      P.Realizes G ∧ P.Duality Q := by
  obtain ⟨q,j,hq,hc,hj,hreal⟩ := minor_quotient hG N h.connected M
  have he (e : G.edgeSet) : q (N.tail (j e)) ≠ q (N.head (j e)) := hreal.loopless e
  have hPc : ((N.mapVertices q).restrict j).graph.Connected := by
    rw [hreal.graph_eq]; exact hG
  obtain ⟨L, hL, Q, hQ⟩ := h.minor N D q hq hc j hj he hPc
  exact ⟨_, L, hL, Q, hreal, hQ⟩

end
end Barnette.Network

namespace Barnette.PlaneEmbedding
noncomputable section
open scoped Classical
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

theorem exists_exact_dual (E : PlaneEmbedding G) (hG : G.Connected) :
    ∃ (P : Network V G.edgeSet) (F : Type) (_ : Fintype F) (D : Network F G.edgeSet),
      P.Realizes G ∧ P.Duality D := by
  obtain ⟨M⟩ := E.exists_lattice_minor_model
  obtain ⟨r, ⟨M'⟩⟩ := RectangularDual.lattice_minor_in_rectangle M
  exact (RectangularDual.grid_duality (2*r) (2*r)).graphMinor hG _ _ M'
end
end Barnette.PlaneEmbedding

end OAI
namespace OAI
namespace Barnette
universe u
noncomputable section
open scoped Classical
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

lemma ThreeVertexConnected.connected (h : ThreeVertexConnected G) : G.Connected := by
  let H := G.induce {v | v ∉ (∅ : Finset V)}
  let f : H →g G := { toFun := Subtype.val, map_rel' := fun h => h }
  exact (h.2 ∅ (by simp)).map f (fun v => ⟨⟨v,by simp⟩,rfl⟩)

end
end Barnette
end OAI
namespace AstraPlanar
open OAI.Barnette OMA.S_opg_decomposing_the_prism_of_a_3_connected_cubic_planar_graphs_in_hamilton_cycles
open scoped unitInterval
theorem bridge {V : Type} {G : SimpleGraph V} (hp : IsPlanar G) : Planar G := by
  classical
  obtain ⟨pos, A, hi, hinj, hend, hav, hdis⟩ := hp
  let e {v w : V} (h : G.Adj v w) : G.edgeSet := ⟨s(v,w), h⟩
  have rev {v w : V} (h : G.Adj v w) : e h.symm = e h := Subtype.ext (Sym2.eq_swap ..)
  have ends {v w : V} (h : G.Adj v w) :
      (pos v = A (e h) 0 ∧ pos w = A (e h) 1) ∨ (pos v = A (e h) 1 ∧ pos w = A (e h) 0) :=
    Sym2.eq_iff.mp (hend (e h))
  let f {v w : V} (h : G.Adj v w) : unitInterval → unitInterval :=
    if pos v = A (e h) 0 then id else unitInterval.symm
  let p {v w : V} (h : G.Adj v w) : Path (pos v) (pos w) := {
    toFun := fun t => A (e h) (f h t)
    continuous_toFun := (A (e h)).continuous.comp (by dsimp [f]; split <;> first | exact continuous_id | exact unitInterval.continuous_symm)
    source' := by
      rcases ends h with ⟨a,b⟩ | ⟨a,b⟩
      · simp [f,a]
      · have hn : pos v ≠ A (e h) 0 := fun he => h.ne (hi (he.trans b.symm))
        simp only [f,if_neg hn,unitInterval.symm_zero]; exact a.symm
    target' := by
      rcases ends h with ⟨a,b⟩ | ⟨a,b⟩
      · simp [f,a,b]
      · have hn : pos v ≠ A (e h) 0 := fun he => h.ne (hi (he.trans b.symm))
        simp [f,hn,b] }
  have interior {v w : V} (h : G.Adj v w) (t : unitInterval) (h0 : t ≠ 0) (h1 : t ≠ 1) : ((f h t : unitInterval) : ℝ) ∈ Set.Ioo 0 1 := by
    have a : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (fun he => h0 (Subtype.ext he.symm))
    have b : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 (fun he => h1 (Subtype.ext he))
    dsimp [f]; split
    · exact ⟨a,b⟩
    · exact ⟨by change 0 < 1 - (t : ℝ); linarith, by change 1 - (t : ℝ) < 1; linarith⟩
  refine ⟨⟨pos,hi,fun _ _ h => p h,?_,?_,?_,?_⟩⟩
  · intro v w h
    apply (hinj (e h)).comp
    dsimp [f]; split <;> first | exact Function.injective_id | exact unitInterval.symm_bijective.injective
  · intro v w h
    apply Path.ext; funext t
    change A (e h.symm) (f h.symm t) = A (e h) (f h (unitInterval.symm t))
    dsimp only [f]; rw [rev h]
    rcases ends h with ⟨a,b⟩ | ⟨a,b⟩
    · have hn : pos w ≠ A (e h) 0 := fun he => h.ne (hi (a.trans he.symm))
      simp [a,hn]
    · have hn : pos v ≠ A (e h) 0 := fun he => h.ne (hi (he.trans b.symm))
      simp [b,hn]
  · intro v w h t z he
    by_cases h0 : t = 0
    · subst t; exact Or.inl ⟨rfl,hi (he.symm.trans (p h).source)⟩
    by_cases h1 : t = 1
    · subst t; exact Or.inr ⟨rfl,hi (he.symm.trans (p h).target)⟩
    exact False.elim (hav _ _ (interior h t h0 h1) z he)
  · intro v w x y h k t s a b c d he
    apply Sym2.eq_iff.mp
    exact congrArg Subtype.val (show e h = e k from by by_contra hn; exact hdis _ _ hn _ _ (interior h t a b) (interior k s c d) he)
end AstraPlanar

/-! Ordered shores of bonds.  A simple dual polygon is represented by its initial
vertex and its remaining vertices, with the return to the initial vertex implicit. -/
namespace Prism
open OAI.Barnette SimpleGraph
open scoped Classical
noncomputable section

structure Plane (V F E : Type) [Fintype V] [Fintype F] [Fintype E] where
  G : Network V E
  D : Network F E
  dual : G.Duality D
  primal : G.Simple
  simple : D.Simple
  cubic : G.graph.IsRegularOfDegree 3
  tri : ∀ v, D.Triangle (G.star v)

namespace Plane
variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E] (M : Plane V F E)

def edge (a b : F) : E :=
  if h : M.D.graph.Adj a b then h.2.choose
  else (M.tri (Classical.choice M.dual.connected.nonempty)).edge 0

theorem ends {a b : F} (h : M.D.graph.Adj a b) :
    s(M.D.tail (M.edge a b), M.D.head (M.edge a b)) = s(a,b) := by
  rw [edge, dif_pos h]
  exact Sym2.eq_iff.mpr h.2.choose_spec

theorem flip {a b : F} (h : M.D.graph.Adj a b) : M.edge b a = M.edge a b := by
  apply M.simple.pair_injective
  exact (M.ends h.symm).trans ((Sym2.eq_swap ..).trans (M.ends h).symm)

theorem pair {e : E} {a b : F} (h : s(M.D.tail e, M.D.head e) = s(a,b)) :
    M.D.graph.Adj a b ∧ M.edge a b = e := by
  have g : M.D.graph.Adj a b := by
    refine ⟨?_, e, Sym2.eq_iff.mp h⟩
    rcases Sym2.eq_iff.mp h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> intro he <;>
      exact M.simple.loopless e (by grind)
  exact ⟨g, M.simple.pair_injective ((M.ends g).trans h.symm)⟩

def ok (a : F) (l : List F) (b : F) : Prop :=
  match l with
  | [] => M.D.graph.Adj a b
  | z :: t => M.D.graph.Adj a z ∧ ok z t b

def line (a : F) (l : List F) (b : F) : List E :=
  match l with
  | [] => [M.edge a b]
  | z :: t => M.edge a z :: line z t b

variable {M} {x a b c z : F} {l r : List F} {e : E} {A : Finset V}

theorem splitOK : M.ok a (l ++ z :: r) b ↔ M.ok a l z ∧ M.ok z r b := by
  induction l generalizing a with
  | nil => simp [ok]
  | cons u l ih => simp [ok, ih, and_assoc]

theorem splitLine :
    M.line a (l ++ z :: r) b = M.line a l z ++ M.line z r b := by
  induction l generalizing a with
  | nil => simp [line]
  | cons u l ih => simp [line, ih]

@[simp] theorem line_length : (M.line a l b).length = l.length + 1 := by
  induction l generalizing a with
  | nil => rfl
  | cons u l ih => simp [line, ih]

theorem lineGet (h : M.ok a l b) (j : ℕ) (hj : j < l.length+1) :
    M.D.graph.Adj (a::l)[j] ((l ++ [b])[j]'(by simpa using hj)) ∧
      (M.line a l b)[j]'(by simpa using hj) = M.edge (a::l)[j] ((l ++ [b])[j]'(by simpa using hj)) := by
  induction l generalizing a j with
  | nil =>
    have : j = 0 := by simp at hj; omega
    subst j
    exact ⟨h, rfl⟩
  | cons u l ih =>
    rw [ok] at h
    cases j with
    | zero => exact ⟨h.1,rfl⟩
    | succ j => simpa [line] using ih h.2 j (by simp at hj; omega)

structure Polygon (M : Plane V F E) (x : F) (l : List F) : Prop where
  ok : M.ok x l x
  nd : (x :: l).Nodup
  size : 2 ≤ l.length

structure Disk (M : Plane V F E) (A : Finset V) (x : F) (l : List F) : Prop
    extends M.Polygon x l where
  cut : M.G.cut A = (M.line x l x).toFinset

theorem Polygon.coords (h : M.Polygon x l) :
    ∃ C : CycleCoordinates M.D.graph, C.n+3 = l.length+1 ∧
      (M.line x l x).toFinset = M.D.cycleEdges C := by
  let n := l.length - 2
  have hs := h.size
  have hn : n + 3 = l.length + 1 := by unfold n; omega
  let f : Fin (n + 3) ↪ F :=
    { toFun := fun i => (x::l)[i.val]'(by simp; omega)
      inj' := by
        intro i j he
        apply Fin.ext
        exact congrArg (@Fin.val (x::l).length) ((List.nodup_iff_injective_get.mp h.nd).eq_iff.mp he) }
  have first (i : Fin (n+3)) : f i = (x::l)[i.val]'(by simp; omega) := rfl
  have next (i : Fin (n+3)) : f (i+1) = (l ++ [x])[i.val]'(by simp; omega) := by
    rw [first]
    by_cases hi : i.val < l.length
    · rw [List.getElem_append_left hi]
      have hf : (i+1).val = i.val+1 := by
        rw [Fin.val_add, Fin.val_one, Nat.mod_eq_of_lt (by omega)]
      simp [hf]
    · have he : i.val = l.length := by omega
      have hf : (i+1).val = 0 := by rw [Fin.val_add,Fin.val_one,he,← hn,Nat.mod_self]
      rw [List.getElem_append_right (le_of_not_gt hi)]
      simp [hf, he]
  let C : CycleCoordinates M.D.graph :=
    ⟨n, f, fun i => by
      rw [first,next]
      exact (lineGet h.ok i.val (by omega)).1⟩
  have ce (i : Fin (n+3)) :
      (M.line x l x)[i.val]'(by simp; omega) = M.D.cycleEdge C i := by
    rw [(lineGet h.ok i.val (by omega)).2, ← first, ← next]
    exact (M.pair (M.D.cycleEdge_ends C i)).2
  refine ⟨C,hn,?_⟩
  ext e
  rw [List.mem_toFinset, M.D.mem_cycleEdges]
  constructor
  · intro he
    obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem he
    exact ⟨⟨j,by change j < n+3; simp at hj; omega⟩, (ce _).symm⟩
  · rintro ⟨i,rfl⟩
    rw [← ce i]
    exact List.getElem_mem ..

theorem Polygon.length (h : M.Polygon x l) :
    (M.line x l x).toFinset.card = l.length+1 := by
  obtain ⟨C,hc,eq⟩ := h.coords
  rw [eq, Network.cycleEdges, Finset.card_image_of_injective _ (M.D.cycleEdge_injective C),
    Finset.card_univ, Fintype.card_fin, hc]

theorem Polygon.nodup (h : M.Polygon x l) : (M.line x l x).Nodup := by
  change (↑(M.line x l x) : Multiset E).Nodup
  apply Multiset.toFinset_card_eq_card_iff_nodup.mp
  change (M.line x l x).toFinset.card = (M.line x l x).length
  rw [h.length, line_length]

theorem Polygon.region (h : M.Polygon x l) (v : V) :
    ∃ A, M.Disk A x l ∧ v ∉ A := by
  obtain ⟨C,_,eq⟩ := h.coords
  obtain ⟨A,_,_,hv,_,_,ha⟩ := M.dual.circuit_cut M.G M.D _ (M.D.cycleFlow_circuit C M.simple) v
  exact ⟨A,⟨h, ha.trans ((M.D.cycleFlow_support C).trans eq.symm)⟩,hv⟩

theorem Disk.bond (h : M.Disk A x l) : M.G.Bond A := by
  obtain ⟨C,_,eq⟩ := h.coords
  apply M.dual.bond_of_circuit M.G M.D _ (M.D.cycleFlow_circuit C M.simple)
  rw [h.cut, eq, M.D.cycleFlow_support]

theorem Disk.compl (h : M.Disk A x l) : M.Disk Aᶜ x l :=
  ⟨h.toPolygon, (M.G.cut_compl A).trans h.cut⟩

theorem Disk.nonempty (h : M.Disk A x l) : A.Nonempty := by
  obtain ⟨e,he⟩ := h.bond.nonempty
  rcases (M.G.mem_cut _ _).mp he with he | he <;> exact ⟨_,he.1⟩

theorem Disk.outside (h : M.Disk A x l) : ∃ v, v ∉ A := by
  obtain ⟨v,hv⟩ := h.compl.nonempty
  exact ⟨v,Finset.mem_compl.mp hv⟩

theorem Disk.connected (h : M.Disk A x l) :
    (M.G.graph.induce {v | v ∈ A}).Connected :=
  h.bond.connected_shore _ M.dual.connected h.nonempty h.outside

theorem Disk.outer (h : M.Disk A x l) :
    (M.G.graph.induce {v | v ∉ A}).Connected := by
  rw [show {v | v ∉ A} = {v | v ∈ Aᶜ} by ext v; simp]
  exact h.compl.connected

theorem Disk.euler (h : M.Disk A x l) :
    A.card + (l.length + 1) + 2 = 2 * (M.G.regionVertices M.D A).card := by
  have e := M.G.disk_euler_count M.D M.dual M.primal M.cubic A h.connected h.outer M.simple M.tri
  rw [h.cut,h.length] at e
  omega

end Plane
end

noncomputable section
namespace Plane
variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E] {M : Plane V F E}
  {x a b c z : F} {l r t : List F} {e : E} {A B C : Finset V} {v : V}

theorem touch (h : M.G.Incident e v) (hv : v ∈ A) : e ∈ M.G.regionEdges A := by
  rw [Network.mem_regionEdges]
  rcases h with h|h <;> grind

theorem touches (h : e ∈ M.G.regionEdges A) : ∃ v ∈ A, M.G.Incident e v := by
  rcases (M.G.mem_regionEdges A e).mp h with g|g
  · exact ⟨_,g,.inl rfl⟩
  · exact ⟨_,g,.inr rfl⟩

theorem cutTouch (M : Plane V F E) (A : Finset V) : M.G.cut A ⊆ M.G.regionEdges A := by
  intro e he
  rw [Network.mem_regionEdges]
  rcases (M.G.mem_cut _ e).mp he with h|h
  · exact .inl h.1
  · exact .inr h.1

theorem touchMono (M : Plane V F E) (h : B ⊆ A) : M.G.regionEdges B ⊆ M.G.regionEdges A := by
  intro e he
  rw [Network.mem_regionEdges] at he ⊢
  exact he.imp (@h _) (@h _)

theorem Disk.inside (h : M.Disk A x l) (hv : v ∉ A) (hvb : v ∉ B)
    (hb : M.G.cut B ⊆ M.G.regionEdges A) : B ⊆ A := by
  intro w hw
  by_contra nw
  let H := M.G.graph.induce {t | t ∉ A}
  have step (u z : {t // t ∉ A}) (g : H.Adj u z) (hu : u.val ∈ B) : z.val ∈ B := by
    by_contra hz
    change M.G.graph.Adj u.val z.val at g
    obtain ⟨_,e,uv⟩ := g
    have he : e ∈ M.G.cut B := by
      rw [Network.mem_cut]; grind
    have hr := hb he
    rw [Network.mem_regionEdges] at hr
    exact (by have := u.property; have := z.property; grind)
  have walk (u z : {t // t ∉ A}) (p : H.Walk u z) : u.val ∈ B → z.val ∈ B := by
    induction p with
    | nil => exact id
    | cons e _ ih => exact fun k => ih (step _ _ e k)
  obtain ⟨p⟩ := h.outer ⟨w,nw⟩ ⟨v,hv⟩
  exact hvb (walk _ _ p hw)

theorem diffCut (M : Plane V F E) (s : B ⊆ A) (e : E) :
    e ∈ M.G.cut (A \ B) ↔
     (e ∈ M.G.cut A ∧ e ∉ M.G.cut B) ∨ (e ∈ M.G.cut B ∧ e ∉ M.G.cut A) := by
  have := @s (M.G.tail e)
  have := @s (M.G.head e)
  simp only [Network.mem_cut, Finset.mem_sdiff]
  grind only

theorem Disk.spliceAt (h : M.Disk A x (l ++ z :: r)) :
    M.Disk A z (r ++ x :: l) := by
  have k := splitOK.mp h.ok
  have pm : (z :: (r ++ x :: l)).Perm (x :: (l ++ z :: r)) :=
    by simpa using (List.perm_append_comm :
      ((z::r) ++ (x::l)).Perm ((x::l) ++ (z::r)))
  refine ⟨⟨splitOK.mpr ⟨k.2,k.1⟩, pm.nodup_iff.mpr h.nd, ?_⟩, ?_⟩
  · have := h.size
    simp at this ⊢
    omega
  · rw [h.cut, splitLine, splitLine]
    ext e
    simp [or_comm]

theorem Disk.divide (h : M.Disk A x (l ++ z :: r)) (hl : l ≠ []) (hr : r ≠ [])
    (hz : M.D.graph.Adj x z)
    (inner : M.edge x z ∈ M.G.regionEdges A) (ch : M.edge x z ∉ M.G.cut A) :
    ∃ B C, Disjoint B C ∧ B ∪ C = A ∧
      M.Disk B x (l ++ [z]) ∧ M.Disk C x (z :: r) := by
  have nd := h.nd
  have ho := splitOK.mp h.ok
  have p : M.Polygon x (l ++ [z]) := by
    refine ⟨splitOK.mpr ⟨ho.1,hz.symm⟩,?_,?_⟩
    · exact nd.sublist (List.Sublist.cons_cons _
        (List.Sublist.append_left (List.Sublist.cons_cons _ (List.nil_sublist _)) _))
    · have := List.length_pos_of_ne_nil hl
      simp; omega
  have q : M.Polygon x (z :: r) :=
    ⟨⟨hz,ho.2⟩,nd.sublist (List.Sublist.cons_cons _ (List.sublist_append_right ..)),
      by have := List.length_pos_of_ne_nil hr; simp; omega⟩
  obtain ⟨v,hv⟩ := h.outside
  obtain ⟨B,hB,hvB⟩ := p.region v
  have eB : M.G.cut B = insert (M.edge x z) (M.line x l z).toFinset := by
    rw [hB.cut, splitLine, line, M.flip hz]
    ext e
    simp
  have eA := h.cut
  rw [splitLine] at eA
  have sub := h.inside hv hvB (by
    rw [eB,Finset.insert_subset_iff]
    refine ⟨inner, Finset.Subset.trans ?_ (M.cutTouch A)⟩
    rw [eA]
    intro e he
    simpa only [List.mem_toFinset,List.mem_append] using
      (Or.inl (List.mem_toFinset.mp he) : e ∈ M.line x l z ∨ e ∈ M.line z r x))
  refine ⟨B,A \ B,Finset.disjoint_sdiff,Finset.union_sdiff_of_subset sub,hB,q,?_⟩
  have na := h.nodup
  rw [splitLine, List.nodup_append] at na
  rw [eA] at ch
  simp only [List.mem_toFinset,List.mem_append] at ch
  ext e
  rw [M.diffCut sub e,eA,eB,line]
  simp only [Finset.mem_insert,List.mem_toFinset,List.mem_append,List.mem_cons]
  have hd : e ∈ M.line x l z → e ∉ M.line z r x := fun u w => na.2.2 e u e w rfl
  grind

end Plane
end

noncomputable section
namespace Plane
variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E] {M : Plane V F E}
  {x a b c z : F} {l r t : List F} {e : E} {A B C : Finset V} {v : V}

def sides (M : Plane V F E) (L : List F) (e : E) : Prop :=
  M.D.tail e ∈ L ∧ M.D.head e ∈ L

def Clean (M : Plane V F E) (A : Finset V) (L : List F) : Prop :=
  ∀ e ∈ M.G.regionEdges A, M.sides L e → e ∈ M.G.cut A

def hub (M : Plane V F E) (x : F) (v : V) : Prop :=
  ∃ e ∈ M.G.star v, M.D.Incident e x

def mark (M : Plane V F E) (x : F) (A : Finset V) : Finset E :=
  (M.G.cut A).filter fun e => ¬ M.D.Incident e x ∧
    ∃ v ∈ A, M.G.Incident e v ∧ M.hub x v

theorem sides_iff (h : M.D.graph.Adj a b) :
    M.sides l (M.edge a b) ↔ a ∈ l ∧ b ∈ l := by
  have := Sym2.eq_iff.mp (M.ends h)
  unfold sides
  grind

theorem edgeIn (h : M.D.graph.Adj a b) :
    M.D.Incident (M.edge a b) z ↔ z = a ∨ z = b := by
  rw [Network.incident_iff_mem_pair, M.ends h]
  exact Sym2.mem_iff

theorem inLine (h : M.ok a l b) (he : e ∈ M.line a l b) :
    M.sides (a :: l ++ [b]) e := by
  induction l generalizing a with
  | nil =>
    rw [line, List.mem_singleton] at he
    subst e
    exact (sides_iff (l := [a,b]) (show M.D.graph.Adj a b from h)).mpr (by simp)
  | cons u l ih =>
    rw [ok] at h
    rw [line,List.mem_cons] at he
    rcases he with rfl|he
    · exact (sides_iff h.1).mpr (by simp)
    have := ih h.2 he
    simp [sides] at this ⊢
    tauto

theorem Disk.sides (h : M.Disk A x l) (he : e ∈ M.G.cut A) :
    M.sides (x::l) e := by
  rw [h.cut,List.mem_toFinset] at he
  have := inLine h.ok he
  simp [Plane.sides] at this ⊢
  tauto

theorem spoke (M : Plane V F E) {e : E} {a b : F}
    (ha : M.D.Incident e a) (hb : M.D.Incident e b) (hne : a ≠ b) :
    M.D.graph.Adj a b ∧ M.edge a b = e :=
  M.pair (M.D.pair_eq_of_incident hne ha hb)

theorem third (M : Plane V F E) (hv : M.G.Incident e v)
    (ha : M.D.Incident e a) (hb : M.D.Incident e b) (hne : a ≠ b) :
    ∃ u, u ≠ a ∧ u ≠ b ∧ M.D.graph.Adj a u ∧ M.D.graph.Adj u b ∧
      M.G.star v = {e,M.edge a u,M.edge u b} := by
  let T := M.tri v
  have hin := (M.G.mem_star e v).mpr hv
  obtain ⟨k,hk⟩ := Finset.mem_image.mp (by rw [T.edge_range]; exact hin :
    e ∈ Finset.univ.image T.edge)
  have he := M.D.pair_eq_of_incident hne ha hb
  have ep : s(T.corner k,T.corner (k+1)) = s(a,b) := by
    rw [← T.edge_ends, hk.2, he]
  have n : ∀ i : Fin 3, i+2 ≠ i ∧ i+2 ≠ i+1 ∧ i+2+1=i ∧ i+1+1=i+2 := by decide
  obtain ⟨n₀,n₁,n₂,n₃⟩ := n k
  let u := T.corner (k+2)
  have u₀ : u ≠ T.corner k := T.corner_injective.ne n₀
  have u₁ : u ≠ T.corner (k+1) := T.corner_injective.ne n₁
  have ka := T.edge_ends (k+1)
  have kb := T.edge_ends (k+2)
  rw [n₃] at ka
  rw [n₂] at kb
  have all : M.G.star v = {e,T.edge (k+1),T.edge (k+2)} := by
    have uu : ∀ i : Fin 3, (Finset.univ : Finset (Fin 3)) = {i,i+1,i+2} := by decide
    refine T.edge_range.symm.trans ?_
    rw [uu k]
    simp [hk.2]
  rcases Sym2.eq_iff.mp ep with ⟨ha',hb'⟩|⟨hb',ha'⟩
  · rw [← ha', ← hb']
    obtain ⟨g₀,e₀⟩ := M.pair (kb.trans (Sym2.eq_swap ..))
    obtain ⟨g₁,e₁⟩ := M.pair (ka.trans (Sym2.eq_swap ..))
    refine ⟨u,u₀,u₁,g₀,g₁,?_⟩
    unfold u
    rw [e₀,e₁]
    refine all.trans ?_
    ext
    simp [or_comm]
  · rw [← ha', ← hb']
    obtain ⟨g₀,e₀⟩ := M.pair ka
    obtain ⟨g₁,e₁⟩ := M.pair kb
    refine ⟨u,u₁,u₀,g₀,g₁,?_⟩
    unfold u
    rw [e₀,e₁]
    exact all

end Plane
end

noncomputable section
namespace Plane
variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E] {M : Plane V F E}
  {x a b c z : F} {l r t : List F} {e : E} {A B C : Finset V} {v : V}

theorem oneCut (M : Plane V F E) (v : V) : M.G.cut {v} = M.G.star v := by
  ext e
  have := M.primal.loopless e
  simp only [Network.mem_cut, Network.mem_star, Finset.mem_singleton, Network.Incident]
  grind only

theorem Disk.alone (h : M.Disk A x l) (hv : v ∈ A)
    (s : M.G.star v ⊆ M.G.cut A) : A = {v} := by
  have hsub := Finset.singleton_subset_iff.mpr hv
  rw [← oneCut] at s
  rcases h.bond.minimal _ s with emp|eq
  · have g : (M.G.star v).card = 3 := (M.G.card_star M.primal v).trans (M.cubic v)
    rw [← oneCut,emp,Finset.card_empty] at g
    contradiction
  exact (M.G.cuts_equal_subset M.dual.connected hsub h.outside eq).symm

theorem boundaryVertex (h : M.ok a l b) (hz : z ∈ a::l) :
    ∃ e ∈ M.line a l b, M.D.Incident e z := by
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hz
  obtain ⟨g,k⟩ := lineGet h j (by simpa using hj)
  refine ⟨_,?_,(edgeIn g).mpr (.inl rfl)⟩
  rw [← k]
  exact List.getElem_mem ..

def interior (M : Plane V F E) (A : Finset V) (L : List F) :=
  M.G.regionVertices M.D A \ L.toFinset

theorem Disk.volume (h : M.Disk A x l) :
    A.card + 2 = (l.length + 1) + 2 * (M.interior A (x::l)).card := by
  have sub : (x::l).toFinset ⊆ M.G.regionVertices M.D A := by
    intro z hz
    obtain ⟨e,he,hi⟩ := boundaryVertex h.ok (List.mem_toFinset.mp hz)
    exact (M.G.mem_regionVertices M.D A z).mpr
      ⟨e, M.cutTouch A (by rw [h.cut]; exact List.mem_toFinset.mpr he), hi⟩
  have := Finset.card_le_card sub
  have hz := h.euler
  have hi := List.toFinset_card_of_nodup h.nd
  unfold interior
  rw [Finset.card_sdiff_of_subset sub]
  simp only [List.length_cons] at hi
  omega

theorem Disk.newCorner (h : M.Disk A x l) (cl : M.Clean A (x::l)) (big : 1 < A.card)
    (hv : v ∈ A) (hs : M.G.star v = {e,M.edge a z,M.edge z b}) (he : e ∈ M.G.cut A)
    (ha : a ∈ x::l) (hb : b ∈ x::l) (ga : M.D.graph.Adj a z) (gb : M.D.graph.Adj z b) :
    z ∈ M.interior A (x::l) := by
  have k (f : E) (hf : f ∈ M.G.star v) : f ∈ M.G.regionEdges A :=
    touch ((M.G.mem_star _ _).mp hf) hv
  have p := k (M.edge a z) (by rw [hs]; simp)
  have q := k (M.edge z b) (by rw [hs]; simp)
  refine Finset.mem_sdiff.mpr ⟨(M.G.mem_regionVertices M.D A z).mpr
    ⟨_,p,(edgeIn ga).mpr (.inr rfl)⟩,?_⟩
  intro hm
  have hz := List.mem_toFinset.mp hm
  have h₁ := cl _ p ((sides_iff ga).mpr ⟨ha,hz⟩)
  have h₂ := cl _ q ((sides_iff gb).mpr ⟨hz,hb⟩)
  have eq := h.alone hv (by rw [hs]; simp only [Finset.insert_subset_iff,
    Finset.singleton_subset_iff]; exact ⟨he,h₁,h₂⟩)
  simp [eq] at big

theorem Disk.cover (h : M.Disk A x l) (cl : M.Clean A (x::l)) (big : 1 < A.card) :
    M.G.cut A ⊆ (M.interior A (x::l)).biUnion (fun z => M.mark z A) := by
  intro e he
  obtain ⟨v,hv,g⟩ := touches (M.cutTouch A he)
  have t : M.D.Incident e (M.D.tail e) := .inl rfl
  have u : M.D.Incident e (M.D.head e) := .inr rfl
  obtain ⟨z,n₁,n₂,p,q,hs⟩ := M.third g t u (M.simple.loopless e)
  have w := h.sides he
  refine Finset.mem_biUnion.mpr
    ⟨z,h.newCorner cl big hv hs he w.1 w.2 p q,Finset.mem_filter.mpr
      ⟨he,?_,v,hv,g,_,?_,(edgeIn p).mpr (.inr rfl)⟩⟩
  · exact fun k => k.elim n₁.symm n₂.symm
  rw [hs]
  simp

end Plane
end

noncomputable section
namespace Plane
variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E] {M : Plane V F E}
  {x a b c z : F} {l r t : List F} {e : E} {A B C : Finset V} {v : V}

theorem marked (h : e ∈ M.mark z A) (he : M.D.Incident e a)
    (hf : M.D.Incident e b) (ne : a ≠ b) :
    ∃ v ∈ A, M.D.graph.Adj a z ∧ M.D.graph.Adj z b ∧
      M.G.star v = {e,M.edge a z,M.edge z b} := by
  obtain ⟨_,hn,v,hv,hg,f,hf',hi⟩ := Finset.mem_filter.mp h
  obtain ⟨w,_,_,p,q,hs⟩ := M.third hg he hf ne
  have na : z ≠ a := by rintro rfl; exact hn he
  have nb : z ≠ b := by rintro rfl; exact hn hf
  have eq : z = w := by
    rw [hs] at hf'
    simp only [Finset.mem_insert,Finset.mem_singleton] at hf'
    rcases hf' with rfl|rfl|rfl
    · contradiction
    · exact ((edgeIn p).mp hi).resolve_left na
    · exact ((edgeIn q).mp hi).resolve_right nb
  subst w
  exact ⟨v,hv,p,q,hs⟩

theorem cross (h : B ⊆ A) (he : e ∈ M.G.cut A) (ht : e ∈ M.G.regionEdges B) :
    e ∈ M.G.cut B := by
  have := @h (M.G.tail e)
  have := @h (M.G.head e)
  rw [Network.mem_cut] at he ⊢
  rw [Network.mem_regionEdges] at ht
  tauto

theorem Clean.restrict (cl : M.Clean A l) (sub : B ⊆ A) (lt : ∀ y ∈ r, y ∈ l) :
    M.Clean B r := by
  rintro e he ⟨t,u⟩
  exact cross sub (cl _ (M.touchMono sub he) ⟨lt _ t,lt _ u⟩) he

theorem Disk.dispose (h : M.Disk A x l) (cl : M.Clean A l)
    (hc : ¬ M.Clean A (x::l)) :
    ∃ l₁ z l₂ B C, l = l₁ ++ z :: l₂ ∧ l₁ ≠ [] ∧ l₂ ≠ [] ∧
      Disjoint B C ∧ B ∪ C = A ∧ M.Disk B x (l₁ ++ [z]) ∧ M.Disk C x (z::l₂) := by
  unfold Clean at hc
  push Not at hc
  obtain ⟨e,he,hs,hne⟩ := hc
  have w : ∃ z ∈ l, M.D.graph.Adj x z ∧ M.edge x z = e := by
    have ha := M.simple.loopless e
    rcases (List.mem_cons.mp hs.1) with hx|ht
    · refine ⟨M.D.head e,(List.mem_cons.mp hs.2).resolve_left (by grind only),?_⟩
      exact M.pair (by rw [← hx])
    · rcases (List.mem_cons.mp hs.2) with hx|hh
      · exact ⟨M.D.tail e,ht,M.pair (by rw [← hx,Sym2.eq_swap])⟩
      exact False.elim (hne (cl _ he ⟨ht,hh⟩))
  obtain ⟨z,hz,g,rfl⟩ := w
  obtain ⟨s,t,rfl⟩ := List.append_of_mem hz
  have hnc := hne
  rw [h.cut,List.mem_toFinset,splitLine,List.mem_append] at hnc
  have ns : s ≠ [] := by
    rintro rfl
    exact hnc (.inl (by simp [line]))
  have nt : t ≠ [] := by
    rintro rfl
    exact hnc (.inr (by simp [line,M.flip g]))
  obtain ⟨B,C,hB⟩ := h.divide ns nt g he hne
  exact ⟨s,z,t,B,C,rfl,ns,nt,hB⟩

end Plane
end

noncomputable section
namespace Plane
variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E] {M : Plane V F E}
  {x a b c z : F} {l r t : List F} {e : E} {A B C : Finset V} {v : V}

theorem Disk.front (h : M.Disk A a (b::l)) (cl : M.Clean A (a::b::l))
    (big : 1 < A.card) :
    ∃ z, M.edge a b ∈ M.mark z A := by
  have he : M.edge a b ∈ M.G.cut A := by rw [h.cut,line]; simp
  obtain ⟨z,_,hm⟩ := Finset.mem_biUnion.mp (h.cover cl big he)
  exact ⟨z,hm⟩

theorem Disk.pop (h : M.Disk A a (b::l)) (cl : M.Clean A (a::b::l))
    (big : 1 < A.card) (hm : M.edge a b ∈ M.mark z A) :
    ∃ v ∈ A, M.G.star v = {M.edge a b,M.edge a z,M.edge z b} ∧
      M.Disk (A.erase v) z (b :: (l ++ [a])) ∧
      M.Clean (A.erase v) (b:: (l ++ [a])) ∧
      (M.mark z A).card ≤ (M.mark z (A.erase v)).card + 1 := by
  have ho := h.ok
  rw [ok] at ho
  have ht := ho.1
  obtain ⟨v,hv,p,q,hs⟩ := marked hm ((edgeIn ht).mpr (.inl rfl))
    ((edgeIn ht).mpr (.inr rfl)) ht.ne
  have he := (Finset.mem_filter.mp hm).1
  have zi := h.newCorner cl big hv hs he (by simp) (by simp) p q
  have nz := (Finset.mem_sdiff.mp zi).2
  rw [List.mem_toFinset] at nz
  refine ⟨v,hv,hs,?_,cl.restrict (Finset.erase_subset ..) ?_,?_⟩
  · refine ⟨⟨⟨q,splitOK.mpr ⟨ho.2,p⟩⟩,?_,by simp⟩,?_⟩
    · have d := h.nd
      have pm : (b :: (l ++ [a])).Perm (a::b::l) := by
        simpa using (List.perm_append_comm : ((b::l) ++ [a]).Perm ([a] ++ (b::l)))
      exact List.nodup_cons.mpr ⟨fun t => nz (pm.mem_iff.mp t),pm.nodup_iff.mpr d⟩
    have ht₁ : M.edge a z ∉ M.G.cut A := fun g => nz ((sides_iff p).mp (h.sides g)).2
    have ht₂ : M.edge z b ∉ M.G.cut A := fun g => nz ((sides_iff q).mp (h.sides g)).1
    have hn := h.nodup
    rw [line,List.nodup_cons] at hn
    have er : A.erase v = A \ {v} := by ext u; simp [and_comm]
    rw [er,line,splitLine,line]
    ext f
    rw [M.diffCut (Finset.singleton_subset_iff.mpr hv),M.oneCut,hs]
    rw [h.cut, line] at ht₁ ht₂ ⊢
    simp only [List.mem_toFinset,List.mem_cons,List.mem_append,List.not_mem_nil,
      Finset.mem_insert, Finset.mem_singleton] at ht₁ ht₂ ⊢
    grind only
  · simp; grind only
  · apply le_trans _ (Finset.card_insert_le (M.edge a b) (M.mark z (A.erase v)))
    apply Finset.card_le_card
    intro f hf
    obtain ⟨fc,fn,u,hu,g,w⟩ := Finset.mem_filter.mp hf
    apply Finset.mem_insert.mpr
    by_cases h' : u = v
    · subst u
      have hfs := (M.G.mem_star f v).mpr g
      rw [hs] at hfs
      simp only [Finset.mem_insert,Finset.mem_singleton] at hfs
      rcases hfs with rfl|rfl|rfl
      · exact .inl rfl
      · exact False.elim (fn ((edgeIn p).mpr (.inr rfl)))
      · exact False.elim (fn ((edgeIn q).mpr (.inl rfl)))
    have ue := Finset.mem_erase.mpr ⟨h',hu⟩
    exact .inr (Finset.mem_filter.mpr
      ⟨cross (Finset.erase_subset ..) fc (touch g ue),fn,u,ue,g,w⟩)

end Plane
end

noncomputable section
namespace Plane
variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E] {M : Plane V F E}
  {x a b c z : F} {l r t : List F} {e : E} {A B C : Finset V} {v : V}

def Chord (M : Plane V F E) (A : Finset V) (x : F) (l : List F) (n : ℕ) : Prop :=
  ∃ s z t, l = s ++ z :: t ∧ s.length = n ∧ s ≠ [] ∧ t ≠ [] ∧
    M.D.graph.Adj x z ∧ M.edge x z ∈ M.G.regionEdges A ∧ M.edge x z ∉ M.G.cut A

theorem Disk.chord (h : M.Disk A x l) (cl : M.Clean A l)
    (hc : ¬ M.Clean A (x::l)) : ∃ n, M.Chord A x l n := by
  obtain ⟨s,z,t,B,C,rfl,hs,ht,dj,eq,hb,hc⟩ := h.dispose cl hc
  have eb : M.edge x z ∈ M.G.cut C := by rw [hc.cut,line]; simp
  have hg := hc.ok
  rw [ok] at hg
  refine ⟨s.length,s,z,t,rfl,rfl,hs,ht,hg.1,M.touchMono
    (eq ▸ Finset.subset_union_right : C ⊆ A) (M.cutTouch C eb),?_⟩
  have hb' : M.edge x z ∈ M.G.cut B := by
    rw [hb.cut,splitLine,line,M.flip hg.1]; simp
  -- Every cut edge shared by the two shores is internal to their union.
  intro he
  subst A
  rw [Network.mem_cut] at he eb hb'
  simp only [Finset.mem_union] at he
  have := (fun u => Finset.disjoint_left.mp dj u : M.G.tail (M.edge x z) ∈ B → M.G.tail (M.edge x z) ∉ C)
  have := (fun u => Finset.disjoint_left.mp dj u : M.G.head (M.edge x z) ∈ B → M.G.head (M.edge x z) ∉ C)
  tauto

theorem Disk.firstChord (h : M.Disk A x l) (cl : M.Clean A l)
    (hc : ¬ M.Clean A (x::l)) :
    ∃ s z t B C, l = s ++ z :: t ∧ s ≠ [] ∧ t ≠ [] ∧
      Disjoint B C ∧ B ∪ C = A ∧ M.Disk B x (s ++ [z]) ∧ M.Disk C x (z::t) ∧
      M.Clean B (x :: (s ++ [z])) ∧ M.Clean C (z::t) := by
  have hch := h.chord cl hc
  obtain ⟨s,z,t,eq,hl,hs,ht,hg,hr,hn⟩ := Nat.find_spec hch
  have small : ∀ {k}, M.Chord A x l k → Nat.find hch ≤ k := fun e => Nat.find_min' hch e
  rw [← hl] at small
  subst l
  obtain ⟨B,C,dj,eq',hb,hc'⟩ := h.divide hs ht hg hr hn
  have sb : B ⊆ A := by rw [← eq']; exact Finset.subset_union_left
  have sc : C ⊆ A := by rw [← eq']; exact Finset.subset_union_right
  refine ⟨s,z,t,B,C,rfl,hs,ht,dj,eq',hb,hc',?_,cl.restrict sc (by simp; grind only)⟩
  by_contra notc
  obtain ⟨n,u,w,v,el,eu,nu,nv,gw,hw,nw⟩ :=
    hb.chord (cl.restrict sb (by simp; grind only)) notc
  have k : M.Chord A x (s ++ z :: t) n := by
    refine ⟨u,w,v ++ t,?_,eu,nu,by simp [nv],gw,M.touchMono sb hw,fun e =>
      nw (cross sb e hw)⟩
    simpa using congrArg (· ++ t) el
  have lt := List.length_pos_of_ne_nil nv
  have n' := congrArg List.length el
  simp at n'
  have := small k
  omega

end Plane
end

noncomputable section

/-! A word of ports is always in cyclic order. Joining identifies the last
port with the first. Capping attaches a trivalent vertex to the two end
ports and places its free port first, before the specified left shift. -/

inductive Kind
| solid (b i : ℕ)
| strip (k i : ℕ)

namespace Plane
variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E] {M : Plane V F E}
  {x a b c z : F} {l r t : List F} {e : E} {A B C : Finset V} {v : V}

structure Rim (M : Plane V F E) (A : Finset V) (L : List E) : Prop where
  cut : M.G.cut A = L.toFinset
  nd : L.Nodup

theorem Disk.rim (h : M.Disk A x l) : M.Rim A (M.line x l x) := ⟨h.cut,h.nodup⟩

end Plane
end

noncomputable section

/-! A flag follows the two chosen edges through each vertex. The interface
records which boundary edges are chosen, and an upper bound on the possible
flag patterns. A nonempty system of flags must reach the boundary. -/

structure Trace where
  use : ℕ
  pass : ℕ → Prop

def bit {E : Type} (X : Set E) (e : E) : ℕ := if e ∈ X then 1 else 0

def flags {E : Type} (X : Set E) : List E → ℕ
| [] => 0
| e :: l => bit X e + 2 * flags X l

section
variable {E : Type} {X Y : Set E} {e : E} {L R : List E}

theorem bit_cases (X : Set E) (e : E) : bit X e = 0 ∨ bit X e = 1 := by
  unfold bit
  split <;> simp

theorem bit_eq : bit X e = bit Y e ↔ (e ∈ X ↔ e ∈ Y) := by
  by_cases h : e ∈ X <;> by_cases g : e ∈ Y <;> simp [bit,h,g]

theorem flags_append (X : Set E) (L R : List E) :
    flags X (L ++ R) = flags X L + 2^L.length * flags X R := by
  induction L with
  | nil => simp [flags]
  | cons e l ih =>
    rw [List.cons_append, flags,flags,ih,List.length_cons,pow_succ]
    ring

theorem flags_lt (X : Set E) (L : List E) : flags X L < 2^L.length := by
  induction L with
  | nil => simp [flags]
  | cons e l ih =>
    rw [List.length_cons,pow_succ,flags]
    have := bit_cases X e
    omega

theorem flags_same (h : ∀ e ∈ L, e ∈ X ↔ e ∈ Y) : flags X L = flags Y L := by
  induction L with
  | nil => rfl
  | cons e l ih =>
    rw [flags,flags,bit_eq.mpr (h _ (by simp)),ih (fun f hf => h f (List.mem_cons_of_mem _ hf))]

theorem flags_iff (h : flags X L = flags Y L) (he : e ∈ L) : e ∈ X ↔ e ∈ Y := by
  induction L with
  | nil => contradiction
  | cons a l ih =>
    rw [flags,flags] at h
    have := bit_cases X a
    have := bit_cases Y a
    rcases List.mem_cons.mp he with rfl | he
    · exact bit_eq.mp (by omega)
    exact ih (by omega) he

@[simp] theorem flags_zero : flags X L = 0 ↔ ∀ e ∈ L, e ∉ X := by
  induction L with
  | nil => simp [flags]
  | cons a l ih => simp [flags,bit,ih]

theorem flags_rotate (X : Set E) (L : List E) {n : ℕ} (h : n < L.length) :
    flags X (L.rotate n) =
      flags X L / 2^n + 2^(L.length-n) * (flags X L % 2^n) := by
  have l := flags_lt X (L.take n)
  rw [List.length_take, min_eq_left h.le] at l
  have eq : flags X L = flags X (L.take n) + 2^n * flags X (L.drop n) := by
    simpa [List.length_take,min_eq_left h.le] using flags_append X (L.take n) (L.drop n)
  rw [List.rotate_eq_drop_append_take h.le,flags_append,List.length_drop,eq,
    Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt l,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt l,zero_add]
end

namespace Plane
variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E] {M : Plane V F E}
  {e : E} {A B : Finset V} {v : V} {X Y K : Set E} {L R : List E} {p q : Trace}

def lit (M : Plane V F E) (X : Set E) (v : V) : Finset E := (M.G.star v).filter (· ∈ X)

def Two (M : Plane V F E) (A : Finset V) (X : Set E) : Prop :=
  ∀ v ∈ A, (M.lit X v).card = 2

def Closed (M : Plane V F E) (A : Finset V) (X K : Set E) : Prop :=
  ∀ v ∈ A, M.lit K v = ∅ ∨ M.lit K v = M.lit X v

def Dark (M : Plane V F E) (A : Finset V) (K : Set E) : Prop :=
  ∀ v ∈ A, M.lit K v = ∅

def Displays (M : Plane V F E) (A : Finset V) (L : List E) (X : Set E) (p : Trace) : Prop :=
  M.Two A X ∧ flags X L = p.use ∧
    ∀ K, M.Closed A X K → p.pass (flags K L) ∧ (flags K L = 0 → M.Dark A K)

def Has (M : Plane V F E) (A : Finset V) (L : List E) (p : Trace) : Prop :=
  ∃ X, M.Displays A L X p

theorem shared (dj : Disjoint A B) (ha : e ∈ M.G.regionEdges A)
    (hb : e ∈ M.G.regionEdges B) : e ∈ M.G.cut A ∧ e ∈ M.G.cut B := by
  have k (v : V) (hv : v ∈ A) := Finset.disjoint_left.mp dj hv
  have := k (M.G.tail e)
  have := k (M.G.head e)
  rw [Network.mem_regionEdges] at ha hb
  rw [Network.mem_cut,Network.mem_cut]
  tauto

theorem merge (M : Plane V F E) (dj : Disjoint A B)
    (same : ∀ e ∈ M.G.cut A, e ∈ M.G.cut B → (e ∈ X ↔ e ∈ Y)) :
    ∃ Z : Set E, (∀ e ∈ M.G.regionEdges A, e ∈ Z ↔ e ∈ X) ∧
      (∀ e ∈ M.G.regionEdges B, e ∈ Z ↔ e ∈ Y) := by
  refine ⟨{e | if e ∈ M.G.regionEdges A then e ∈ X else e ∈ Y},?_,?_⟩
  · intro e he; rw [Set.mem_ofPred_eq,if_pos he]
  intro e he
  by_cases ha : e ∈ M.G.regionEdges A
  · have sh := shared dj ha he
    simpa only [Set.mem_ofPred_eq,if_pos ha] using same e sh.1 sh.2
  rw [Set.mem_ofPred_eq,if_neg ha]

theorem lit_eq (hv : v ∈ A)
    (g : ∀ e ∈ M.G.regionEdges A, e ∈ X ↔ e ∈ Y) : M.lit X v = M.lit Y v := by
  ext e
  simp only [lit,Finset.mem_filter,Network.mem_star]
  exact and_congr_right fun h => g _ (touch h hv)

theorem Displays.congr (h : M.Displays A L X p) (r : M.Rim A L)
    (g : ∀ e ∈ M.G.regionEdges A, e ∈ Y ↔ e ∈ X) : M.Displays A L Y p := by
  refine ⟨fun v hv => (congrArg Finset.card (lit_eq hv g)).trans (h.1 v hv),
    Eq.trans (flags_same ?_) h.2.1, ?_⟩
  · intro e he
    exact g e (M.cutTouch A (by rw [r.cut]; exact List.mem_toFinset.mpr he))
  intro K c
  exact h.2.2 K fun v hv => by rw [← lit_eq hv g]; exact c v hv

theorem combine (dj : Disjoint A B) (ra : M.Rim A L) (rb : M.Rim B R)
    (g : M.Displays A L X p) (h : M.Displays B R Y q)
    (same : ∀ e ∈ L, e ∈ R → (e ∈ X ↔ e ∈ Y)) :
    ∃ Z, M.Displays A L Z p ∧ M.Displays B R Z q := by
  obtain ⟨Z,za,zb⟩ := M.merge dj (X := X) (Y := Y) (by
    rw [ra.cut,rb.cut]; simpa only [List.mem_toFinset])
  exact ⟨Z,g.congr ra za,h.congr rb zb⟩

end Plane
end

noncomputable section

def Spin (n s : ℕ) (p q : Trace) : Prop :=
  s < n ∧ p.use / 2^s + 2^(n-s) * (p.use % 2^s) = q.use ∧
    ∀ y < 2^n, p.pass y → q.pass (y / 2^s + 2^(n-s) * (y % 2^s))

def Tip (p : Trace) : Prop :=
  (p.use = 3 ∨ p.use = 5 ∨ p.use = 6) ∧ p.pass 0 ∧ p.pass p.use

structure Link (n k m : ℕ) (p q r : Trace) : Prop where
  select : ∀ a < 2^n, ∀ b < 2^m, ∀ t < 2^k, ∀ u < 2^k,
    a + 2^n*t = p.use → u + 2^k*b = q.use → t = u ∧ a + 2^n*b = r.use
  follow : ∀ a < 2^n, ∀ b < 2^m, ∀ t < 2^k,
    p.pass (a+2^n*t) → q.pass (t+2^k*b) →
      r.pass (a+2^n*b) ∧ (a+2^n*b = 0 → t = 0)

namespace Plane
variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E] {M : Plane V F E}
  {e f g : E} {A B : Finset V} {v : V} {X Y K : Set E} {L R S : List E} {p q r : Trace}

theorem Has.spin {s : ℕ} (h : M.Has A L p) (t : Spin L.length s p q) :
    M.Has A (L.rotate s) q := by
  obtain ⟨X,ht,hx,hg⟩ := h
  refine ⟨X,ht,?_,?_⟩
  · rw [flags_rotate _ _ t.1,hx]
    exact t.2.1
  intro K c
  obtain ⟨hy,h0⟩ := hg K c
  refine ⟨by rw [flags_rotate _ _ t.1]; exact t.2.2 _ (flags_lt ..) hy,fun eq => h0 ?_⟩
  simp only [flags_zero,List.mem_rotate] at eq
  exact flags_zero.mpr eq

theorem litFlags (g : M.G.star v = L.toFinset) (eq : M.lit X v = M.lit Y v) :
    flags X L = flags Y L := by
  apply flags_same
  intro e he
  have w := Finset.ext_iff.mp eq e
  simpa only [lit,g,Finset.mem_filter,List.mem_toFinset,he,true_and] using w

theorem Rim.unit (h : M.Rim {v} L) (t : Tip p) : M.Has {v} L p := by
  have s := h.cut
  rw [oneCut] at s
  have sz : L.length = 3 := by
    rw [← List.toFinset_card_of_nodup h.nd,← s,M.G.card_star M.primal,M.cubic]
  have showHas (X : Set E) (hx : flags X L = p.use) (hv : (M.lit X v).card = 2) :
      M.Has {v} L p := by
    refine ⟨X,?_,hx,?_⟩
    · intro w hw; rwa [Finset.mem_singleton.mp hw]
    intro K ck
    have c := ck v (Finset.mem_singleton_self _)
    constructor
    · rcases c with c|c
      · have h0 : flags K L = 0 := by
          apply flags_zero.mpr
          intro e he ke
          have hg : e ∈ M.lit K v :=
            Finset.mem_filter.mpr ⟨by rw [s]; exact List.mem_toFinset.mpr he,ke⟩
          rw [c] at hg
          contradiction
        rw [h0]; exact t.2.1
      rw [litFlags s c,hx]
      exact t.2.2
    intro z w hw
    rw [Finset.mem_singleton.mp hw]
    rcases c with c|c
    · exact c
    have := (litFlags s c).trans hx
    have := t.1
    omega
  obtain ⟨e,f,g,rfl⟩ := List.length_eq_three.mp sz
  have ne := h.nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil] at ne
  have ef : e ≠ f := by tauto
  have eg : e ≠ g := by tauto
  have fg : f ≠ g := by tauto
  rcases t.1 with t|t|t
  · apply showHas {e,f}
    · simp [flags,bit,t,eg.symm,fg.symm]
    have r : M.lit ({e,f} : Set E) v = {e,f} := by
      rw [lit,s]
      ext; simp; tauto
    rw [r]; simp [ef]
  · apply showHas {e,g}
    · simp [flags,bit,t,ef.symm,fg]
    have r : M.lit ({e,g} : Set E) v = {e,g} := by
      rw [lit,s]
      ext; simp; tauto
    rw [r]; simp [eg]
  apply showHas {f,g}
  · simp [flags,bit,t,ef,eg]
  have r : M.lit ({f,g} : Set E) v = {f,g} := by
    rw [lit,s]
    ext; simp; tauto
  rw [r]; simp [fg]

theorem starRim (ht : M.G.star v = {e,g,f}) : M.Rim {v} [e,g,f] := by
  have cut : M.G.cut {v} = [e,g,f].toFinset := by rw [M.oneCut,ht]; simp
  refine ⟨cut,?_⟩
  change (↑[e,g,f] : Multiset E).Nodup
  apply Multiset.toFinset_card_eq_card_iff_nodup.mp
  change [e,g,f].toFinset.card = 3
  rw [← cut,oneCut,M.G.card_star M.primal,M.cubic]

theorem Has.link (h : M.Has A (L ++ S) p) (g : M.Has B (S ++ R) q)
    (dj : Disjoint A B) (ra : M.Rim A (L ++ S)) (rb : M.Rim B (S ++ R))
    (dn : (L ++ R).Nodup) (l : Link L.length S.length R.length p q r) :
    M.Has (A ∪ B) (L ++ R) r := by
  obtain ⟨X,hx⟩ := h
  obtain ⟨Y,hy⟩ := g
  have f := l.select _ (flags_lt X L) _ (flags_lt Y R) _ (flags_lt X S) _ (flags_lt Y S)
    ((flags_append ..).symm.trans hx.2.1) ((flags_append ..).symm.trans hy.2.1)
  obtain ⟨Z,hz,kz⟩ := combine dj ra rb hx hy (by
    intro e he ht
    apply flags_iff f.1
    rcases List.mem_append.mp he with a|a
    · exact (List.mem_append.mp ht).resolve_right
        (fun u => (List.nodup_append.mp dn).2.2 e a e u rfl)
    exact a)
  refine ⟨Z,?_,?_,?_⟩
  · intro v hv
    exact (Finset.mem_union.mp hv).elim (hz.1 v) (kz.1 v)
  · rw [flags_append]
    exact (l.select _ (flags_lt Z L) _ (flags_lt Z R) _ (flags_lt Z S) _ (flags_lt Z S)
      ((flags_append ..).symm.trans hz.2.1) ((flags_append ..).symm.trans kz.2.1)).2
  intro K ck
  have h₁ := hz.2.2 K fun v hv => ck v (Finset.mem_union.mpr (.inl hv))
  have h₂ := kz.2.2 K fun v hv => ck v (Finset.mem_union.mpr (.inr hv))
  rw [flags_append] at h₁ h₂ ⊢
  have u := l.follow _ (flags_lt K L) _ (flags_lt K R) _ (flags_lt K S) h₁.1 h₂.1
  refine ⟨u.1,fun eq v hv => ?_⟩
  have zs := u.2 eq
  have le := Nat.add_eq_zero_iff.mp eq
  have zr := (mul_eq_zero.mp le.2).resolve_left (by positivity)
  exact (Finset.mem_union.mp hv).elim (h₁.2 (by simp [zs,le.1]) v)
    (h₂.2 (by simp [zs,zr]) v)

end Plane
end

noncomputable section

def Fit (p q : Trace) : Prop :=
  p.use = q.use ∧ ∀ a, p.pass a → q.pass a → a = 0 ∨ a = p.use

namespace Plane
variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E] {M : Plane V F E}
  {e f g : E} {A B : Finset V} {v : V} {X Y K : Set E} {L R S : List E} {p q r : Trace}

def Wins (M : Plane V F E) := ∃ v, ∃ w : M.G.graph.Walk v v, w.IsHamiltonianCycle

theorem lit_diff (M : Plane V F E) (v : V) (X K : Set E) :
    M.lit (X \ K) v = M.lit X v \ M.lit K v := by
  ext e
  simp only [lit,Finset.mem_filter,Set.mem_sdiff,Finset.mem_sdiff]
  tauto

theorem Closed.diff (c : M.Closed A X K) : M.Closed A X (X \ K) := by
  intro v hv
  rw [lit_diff]
  rcases c v hv with g|g <;> simp [g]

theorem Wins.ofTwo (two : M.Two Finset.univ X)
    (whole : ∀ K, M.Closed Finset.univ X K →
      M.Dark Finset.univ K ∨ M.Dark Finset.univ (X \ K)) : M.Wins := by
  let N := M.G.restrict (Subtype.val : X → E)
  have sn : N.Simple := ⟨fun e => M.primal.loopless e,fun _ _ h =>
    Subtype.ext (M.primal.pair_injective h)⟩
  have ht : N.graph.IsRegularOfDegree 2 := by
    intro v
    rw [← N.card_star sn,← two v (Finset.mem_univ _)]
    have him : (N.star v).image Subtype.val = M.lit X v := by
      ext e
      simp only [Finset.mem_image,Network.mem_star,lit,Finset.mem_filter]
      constructor
      · rintro ⟨e,he,rfl⟩; exact ⟨he,e.property⟩
      rintro ⟨g,h⟩; exact ⟨⟨e,h⟩,g,rfl⟩
    rw [← him,Finset.card_image_of_injective _ Subtype.val_injective]
  have conn : N.graph.Connected := by
    rw [SimpleGraph.connected_iff]
    refine ⟨?_,M.dual.connected.nonempty⟩
    intro v w
    let K := {e | e ∈ X ∧ N.graph.Reachable v (M.G.tail e)}
    have edge (e : E) (he : e ∈ X) (z : V) (hi : M.G.Incident e z) :
        N.graph.Reachable (M.G.tail e) z := by
      rcases hi with rfl | rfl
      · exact SimpleGraph.Reachable.rfl
      have a : N.graph.Adj (M.G.tail e) (M.G.head e) :=
        ⟨M.primal.loopless e,⟨e,he⟩,.inl ⟨rfl,rfl⟩⟩
      exact a.reachable
    have eq (z : V) (h : N.graph.Reachable v z) : M.lit K z = M.lit X z := by
      ext e
      simp only [lit, Finset.mem_filter, Network.mem_star, K,Set.mem_ofPred_eq]
      exact and_congr_right fun hi => ⟨fun t => t.1,fun t => ⟨t,h.trans (edge e t z hi).symm⟩⟩
    have emp (z : V) (h : ¬ N.graph.Reachable v z) : M.lit K z = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro e he
      simp only [lit,Finset.mem_filter] at he
      obtain ⟨hi,k,g⟩ := he
      exact h (g.trans (edge _ k z ((M.G.mem_star e z).mp hi)))
    have c : M.Closed Finset.univ X K := by
      intro z _
      by_cases hz : N.graph.Reachable v z
      · exact .inr (eq z hz)
      · exact .inl (emp z hz)
    by_contra hw
    rcases whole K c with g|g
    · have k := two v (Finset.mem_univ _)
      rw [← eq v .rfl,g _ (Finset.mem_univ _),Finset.card_empty] at k
      contradiction
    have k := g w (Finset.mem_univ _)
    rw [lit_diff,emp w hw,Finset.sdiff_empty] at k
    have := two w (Finset.mem_univ _)
    simp [k] at this
  obtain ⟨v⟩ := M.dual.connected.nonempty
  obtain ⟨w,hw⟩ := OAI.Barnette.SimpleCycle.cycle_at_of_connected_two N.graph conn ht v
  let g : N.graph →g M.G.graph := {
    toFun := id
    map_rel' := by
      rintro a b ⟨ne,e,he⟩
      exact ⟨ne,e.val,he⟩ }
  exact ⟨v,w.map g,hw.map Function.bijective_id⟩

theorem Has.fit (h : M.Has A L p) (g : M.Has Aᶜ L q) (r : M.Rim A L)
    (f : Fit p q) : M.Wins := by
  have r' : M.Rim Aᶜ L := ⟨(M.G.cut_compl A).trans r.cut,r.nd⟩
  obtain ⟨X,hX⟩ := h
  obtain ⟨Y,hY⟩ := g
  obtain ⟨Z,z,w⟩ := combine disjoint_compl_right r r' hX hY
    (fun _ he _ => flags_iff (hX.2.1.trans (f.1.trans hY.2.1.symm)) he)
  have empty (K : Set E) (c : M.Closed Finset.univ Z K) (hk : flags K L = 0) :
      M.Dark Finset.univ K := by
    intro v _
    by_cases hv : v ∈ A
    · exact (z.2.2 K (fun a _ => c a (Finset.mem_univ _))).2 hk v hv
    exact (w.2.2 K (fun a _ => c a (Finset.mem_univ _))).2 hk v (Finset.mem_compl.mpr hv)
  apply Wins.ofTwo (M := M) (X := Z)
  · intro v _
    by_cases hv : v ∈ A
    · exact z.1 v hv
    exact w.1 v (Finset.mem_compl.mpr hv)
  intro K c
  rcases f.2 _ (z.2.2 K fun v _ => c v (Finset.mem_univ _)).1
     (w.2.2 K fun v _ => c v (Finset.mem_univ _)).1 with hz|hz
  · exact .inl (empty K c hz)
  refine .inr (empty _ c.diff (flags_zero.mpr ?_))
  intro e he ke
  exact ke.2 ((flags_iff (z.2.1.trans hz.symm) he).mp ke.1)

end Plane
end

noncomputable section

theorem reflect_step (n x : ℕ) : reflect (n+1) x =
    reflect n (x/2) + 2^n*(x%2) := by
  change reflect n (x >>> 1) + ((x &&& 1) <<< n) = _
  rw [Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,pow_one]
  have z : x &&& 1 = x%2 := Nat.and_two_pow_sub_one_eq_mod x 1
  rw [z,mul_comm]

theorem flags_reflect {E : Type} (X : Set E) (L : List E) :
    flags X L.reverse = reflect L.length (flags X L) := by
  induction L with
  | nil => rfl
  | cons e l ih =>
    rw [List.reverse_cons,flags_append,List.length_reverse,ih,List.length_cons,
      reflect_step,flags,flags,flags]
    have k : bit X e < 2 := by rcases bit_cases X e with h|h <;> omega
    rw [Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt k,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt k]
    simp

def Mirror (n : ℕ) (p q : Trace) : Prop :=
  reflect n p.use = q.use ∧ ∀ y < 2^n, p.pass y → q.pass (reflect n y)

def Aim (n j : ℕ) (o : Bool) (p q : Trace) : Prop :=
  ∃ z, Spin n j p z ∧ (if o then Mirror n z q else z = q)

abbrev Stock := Trace → Prop

def Combining (n m : ℕ) (a b c : Stock) : Prop :=
  ∀ {p q r}, a p → b q → Link n 1 m p q r → c r

def Attaching (n s j : ℕ) (o : Bool) (a b : Stock) : Prop :=
  ∀ {p p' q r t w}, a p → Spin (n+2) (n+1) p p' → Tip q →
    Link 1 2 n q p' r → Spin (n+1) s r t → Aim (n+1) j o t w → b w

/-! Given an upper bound J on the number of interior dual vertices,
choose more than J ports.  For each pair, R prescribes an allowed
orientation, with the first port and the size of the intervening gap. -/
def Picks (k J : ℕ) (R : ℕ → ℕ → Prop) :=
  ∃ D : Finset ℕ, J < D.card ∧ (∀ a ∈ D, a < k+2) ∧
    ∀ a ∈ D, ∀ c ∈ D, a < c →
      (c-a-1 < k ∧ R a (c-a-1)) ∨ (k+2+a-c-1 < k ∧ R c (k+2+a-c-1))

def turnBy (k a : ℕ) := (k+2-a) % (k+2)

abbrev Judge := Kind → Stock → Prop

def Fork (P : Judge) (p q i : ℕ) (c : Stock) : Prop :=
  ∃ m n u v w, m+n=i ∧ (∀ t, Tip t → u t) ∧ P (.strip q n) v ∧
    Combining 2 (q+1) u v w ∧
      ((p=0 ∧ m=0 ∧ w=c) ∨ (0<p ∧ ∃ a, P (.strip p m) a ∧ Combining (p+1) (q+2) a w c))

def Branch (P : Judge) (k i : ℕ) (a : Stock) : Prop :=
  ∀ J, i+1 ≤ J → ∀ j < k+2, ∀ o : Bool,
    (k+2 ≤ J → ∃ u, P (.strip (k+1) i) u ∧ Attaching (k+1) 0 j o u a) ∧
      (J < k+2 → ∀ R, Picks k J R → ∃ t p u, t < k+2 ∧ p < k ∧ R t p ∧
        Fork P p (k-p) i u ∧ Attaching (k+1) (turnBy k t) j o u a)

structure Rules (P : Judge) : Prop where
  tip : ∀ {a}, (∀ p, Tip p → a p) → P (.solid 3 0) a
  cap : ∀ {k i a}, 0 < k → Branch P k i a → P (.solid (k+2) (i+1)) a
  lone : ∀ {k i a}, 0 < k → P (.solid (k+2) i) a → P (.strip k i) a
  join : ∀ {k j i n a b c}, 0 < k → 0 < j → P (.solid (k+2) i) a →
    P (.strip j n) b → Combining (k+1) (j+1) a b c →
      P (.strip (k+j) (i+n)) c
def Valid (z : Kind) (u : Stock) := ∀ P, Rules P → P z u

namespace Plane
variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E] {M : Plane V F E}
  {x a b c z : F} {l r t : List F} {e : E} {A B C : Finset V} {v : V}

theorem Has.mirror {p q : Trace} {L : List E} (h : M.Has A L p) (g : Mirror L.length p q) :
    M.Has A L.reverse q := by
  obtain ⟨X,ht,hx,hc⟩ := h
  refine ⟨X,ht,by rw [flags_reflect,hx,g.1],?_⟩
  intro K c
  obtain ⟨hv,hk⟩ := hc K c
  refine ⟨by rw [flags_reflect]; exact g.2 _ (flags_lt ..) hv,fun z => hk ?_⟩
  simpa only [flags_zero,List.mem_reverse] using z

theorem Has.aim {p q : Trace} {L : List E} {j : ℕ} {o : Bool}
    (h : M.Has A L p) (g : Aim L.length j o p q) :
    M.Has A (if o then (L.rotate j).reverse else L.rotate j) q := by
  obtain ⟨z,g,zq⟩ := g
  have hz := h.spin g
  cases o
  · exact (show z = q from zq) ▸ hz
  exact hz.mirror (by rw [List.length_rotate]; exact zq)

theorem reverseOK (h : M.ok a l b) :
    M.ok b l.reverse a ∧ M.line b l.reverse a = (M.line a l b).reverse := by
  induction l generalizing a with
  | nil =>
    have d : M.D.graph.Adj a b := h
    exact ⟨d.symm,by simp [line,M.flip d]⟩
  | cons u l ih =>
    rw [ok] at h
    obtain ⟨r,z⟩ := ih h.2
    rw [List.reverse_cons]
    exact ⟨splitOK.mpr ⟨r,h.1.symm⟩,by rw [splitLine,line,line,z,List.reverse_cons,M.flip h.1]⟩

theorem Disk.backwards (h : M.Disk A x l) : M.Disk A x l.reverse := by
  obtain ⟨a,z⟩ := reverseOK h.ok
  refine ⟨⟨a,?_,by simpa using h.size⟩,?_⟩
  · simpa using h.nd
  rw [z,h.cut]; ext; simp

omit [Fintype F] in
theorem cutAt (l : List F) (j : ℕ) (hp : 0 < j) (hj : j ≤ l.length) :
    ∃ r z t, l = r ++ z :: t ∧ t.length+1 = j := by
  induction l with
  | nil => simp at hj; omega
  | cons x l ih =>
    by_cases eq : l.length+1 = j
    · exact ⟨[],x,l,rfl,eq⟩
    obtain ⟨r,z,t,w,e⟩ := ih (by simp at hj; omega)
    exact ⟨x::r,z,t,by rw [w]; rfl,e⟩

theorem Disk.rebase (h : M.Disk A x l) (cl : M.Clean A (x::l))
    {j : ℕ} (hj : j < l.length+1) :
    ∃ y r, M.Disk A y r ∧ M.Clean A (y::r) ∧ r.length = l.length ∧
      (M.line y r y).rotate j = M.line x l x := by
  by_cases j0 : j=0
  · exact ⟨x,l,h,cl,rfl,by rw [j0,List.rotate_zero]⟩
  obtain ⟨r,z,t,rfl,w⟩ := cutAt l j (by omega) (by omega)
  refine ⟨z,t ++ x :: r,h.spliceAt,cl.restrict (Finset.Subset.refl A) (by simp; grind only),
    by simp; omega,?_⟩
  rw [splitLine,splitLine,← w,← line_length (M := M) (a := z) (b := x)]
  exact List.rotate_append_length_eq ..

theorem Disk.orient (h : M.Disk A x l) (cl : M.Clean A (x::l))
    {j : ℕ} (hj : j < l.length+1) (o : Bool) :
    ∃ y r, M.Disk A y r ∧ M.Clean A (y::r) ∧ r.length = l.length ∧
      (if o then ((M.line y r y).rotate j).reverse else (M.line y r y).rotate j) = M.line x l x := by
  cases o
  · exact h.rebase cl hj
  obtain ⟨y,r,d,c,w,g⟩ := h.backwards.rebase
    (cl.restrict (Finset.Subset.refl A) (by simp)) (by simpa using hj : j < l.reverse.length+1)
  exact ⟨y,r,d,c,by simpa using w,by simp [g,(reverseOK h.ok).2]⟩

end Plane
end

noncomputable section
namespace Plane
variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E] {M : Plane V F E}
  {x a b c z : F} {l r t : List F} {e : E} {A B C : Finset V} {v : V}

theorem joinAvailable {L R : List E} (dj : Disjoint A B)
    (ha : M.Rim A (L ++ [e])) (hb : M.Rim B (e::R)) (hr : M.Rim (A ∪ B) (L ++ R)) :
    Combining L.length R.length (M.Has A (L ++ [e])) (M.Has B (e::R))
      (M.Has (A ∪ B) (L ++ R)) :=
  fun x y z => Has.link (S := [e]) x y dj ha hb hr.nd z

theorem capAvailable {L : List E} {f g : E} {s j : ℕ} {o : Bool}
    (h : M.Rim A (f::L ++ [g])) (hv : v ∉ A) (ht : M.G.star v = {e,g,f})
    (port : M.Rim (insert v A) (e::L)) :
    Attaching L.length s j o (M.Has A (f::L ++ [g]))
      (M.Has (insert v A) (if o then (((e::L).rotate s).rotate j).reverse
        else ((e::L).rotate s).rotate j)) := by
  intro p p' q r u w hx ri y link ro aim
  have spin : Spin (f :: L ++ [g]).length (f :: L).length p p' := by
    simp; exact ri
  have p0 : M.Has A ([g,f] ++ L) p' := by
    have z := hx.spin spin
    rw [show f :: L ++ [g] = (f :: L) ++ [g] from rfl,
      List.rotate_append_length_eq] at z
    exact z
  have p1 : M.Rim A ([g,f] ++ L) := by
    refine ⟨?_,?_⟩
    · rw [h.cut]; ext a; simp [or_left_comm]
    have pm : ([g] ++ (f::L)).Perm ((f::L) ++ [g]) := List.perm_append_comm
    exact pm.nodup_iff.mpr h.nd
  have both := Has.link (L := [e]) (S := [g,f]) (R := L)
    ((starRim ht).unit y) p0 (by simpa using hv : Disjoint {v} A) (starRim ht) p1 port.nd link
  rw [Finset.singleton_union] at both
  have z : M.Has (insert v A) ((e::L).rotate s) u := both.spin ro
  exact z.aim (by rw [List.length_rotate]; exact aim)

end Plane
end

noncomputable section
namespace Plane
variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E] {M : Plane V F E}
  {x a b c z : F} {l r t : List F} {e : E} {A B C : Finset V} {v : V}

theorem missEnd (h : M.ok a l b) (na : a ∉ l) (nb : b ∉ l)
    (hl : l ≠ []) (g : M.D.graph.Adj a b) : M.edge a b ∉ M.line a l b := by
  obtain _|⟨c,l⟩ := l
  · contradiction
  rw [ok] at h
  intro he
  rw [line,List.mem_cons] at he
  rcases he with he|he
  · have w := (edgeIn g).mpr (.inr rfl)
    rw [he,edgeIn h.1] at w
    have := g.ne
    simp at nb
    grind
  have w := ((sides_iff g).mp (inLine h.2 he)).1
  simp at na w
  have := g.ne
  tauto

theorem Disk.diag (h : M.Disk A x (l ++ z::r))
    (hl : l ≠ []) (hr : r ≠ []) (g : M.D.graph.Adj x z) :
    M.edge x z ∉ M.G.cut A := by
  have a := h.nd
  simp only [List.nodup_cons,List.nodup_append,List.mem_append,List.mem_cons] at a
  have f : z ∉ l := fun w => a.2.2.2 z w z (by simp) rfl
  obtain ⟨p,q⟩ := splitOK.mp h.ok
  rw [h.cut,List.mem_toFinset,splitLine,List.mem_append,not_or]
  exact ⟨missEnd p (by tauto) f hl g,by
    rw [← M.flip g]; exact missEnd q a.2.2.1.1 (by tauto) hr g.symm⟩

theorem subMark (sub : B ⊆ A) (h : e ∈ M.mark z A) (g : e ∈ M.G.cut B) :
    e ∈ M.mark z B := by
  obtain ⟨u,n,v,hv,o,w⟩ := Finset.mem_filter.mp h
  refine Finset.mem_filter.mpr ⟨g,n,v,?_,o,w⟩
  have := @sub (M.G.tail e)
  have := @sub (M.G.head e)
  rw [Network.mem_cut] at u g
  rcases o with o|o <;> grind only

theorem Disk.trim (h : M.Disk A z (a::b::l)) (hl : l ≠ [])
    (he : M.edge a b ∈ M.mark z A) :
    ∃ v ∈ A, M.G.star v = {M.edge z a,M.edge a b,M.edge z b} ∧
      M.Disk (A.erase v) z (b::l) := by
  have g := h.ok
  rw [ok,ok] at g
  have ab := g.2.1
  obtain ⟨v,u,p,q,w⟩ := marked he ((edgeIn ab).mpr (.inl rfl))
    ((edgeIn ab).mpr (.inr rfl)) ab.ne
  rw [← M.flip p] at w
  refine ⟨v,u,by rw [w,Finset.insert_comm],⟨⟨q,g.2.2⟩,?_,?_⟩,?_⟩
  · exact h.nd.sublist (List.Sublist.cons_cons _ (List.sublist_cons_self ..))
  · have := List.length_pos_of_ne_nil hl; simp; omega
  have n := h.diag (l := [a]) (by simp) hl q
  rw [h.cut,List.mem_toFinset,line,line] at n
  have d := h.nodup
  rw [line,line,List.nodup_cons,List.nodup_cons] at d
  have eq : A.erase v = A \ {v} := by ext; simp [and_comm]
  rw [eq]
  ext e
  rw [M.diffCut (Finset.singleton_subset_iff.mpr u),M.oneCut,w,h.cut,line,line,line]
  simp only [List.mem_toFinset,List.mem_cons,Finset.mem_insert,Finset.mem_singleton] at n d ⊢
  grind only

theorem middleEdge {α : Type} (l : List α) (p : ℕ) (hp : p+1 < l.length) :
    ∃ s a b r, l = s ++ a :: b :: r ∧ s.length = p := by
  induction p generalizing l with
  | zero =>
    match l with
    | [] => simp at hp
    | [_] => simp at hp
    | a::b::r => exact ⟨[],a,b,r,rfl,rfl⟩
  | succ p ih =>
    match l with
    | [] => simp at hp
    | a::l =>
      obtain ⟨s,x,y,r,rfl,hs⟩ := ih l (by simp at hp; omega)
      exact ⟨a::s,x,y,r,rfl,by simp [hs]⟩

end Plane
end

noncomputable section
namespace Plane
variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E] {M : Plane V F E}
  {x a b c z : F} {l r t : List F} {e : E} {A B C : Finset V} {v : V}

omit [Fintype F] in
theorem reverseTurn {α : Type} {L : List α} {k i : ℕ} (h : L.length = k+2)
    (hi : i < k+2) : (L.rotate i).rotate (turnBy k i) = L := by
  have w : turnBy k i = (k+2-i) % (L.rotate i).length := by rw [turnBy,List.length_rotate,h]
  rw [w,List.rotate_mod,List.rotate_rotate,Nat.add_sub_of_le (by omega),← h,List.rotate_length]

omit [Fintype F] in
theorem pick2 {Z : Type} [DecidableEq Z] {k J : ℕ} {R : ℕ → ℕ → Prop}
    (h : Picks k J R) {I : Finset Z} (u : I.card ≤ J)
    (f : ℕ → Z) (g : ∀ i < k+2, f i ∈ I) :
    ∃ i p, i < k+2 ∧ p < k ∧ R i p ∧ f i = f ((p+1+i)%(k+2)) := by
  obtain ⟨D,s,d,r⟩ := h
  obtain ⟨a,ha,c,hc,ne,e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (u.trans_lt s) (f := f) (fun i hi => g i (d i hi))
  wlog ac : a < c generalizing a c
  · exact this c hc a ha ne.symm e.symm (by omega)
  have := d a ha
  have := d c hc
  rcases r a ha c hc ac with h|h
  · refine ⟨a,c-a-1,by omega,h.1,h.2,?_⟩
    rwa [show c-a-1+1+a=c by omega,Nat.mod_eq_of_lt (by omega : c < k+2)]
  refine ⟨c,k+2+a-c-1,by omega,h.1,h.2,?_⟩
  rw [show k+2+a-c-1+1+c=a+(k+2) by omega,Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega : a < k+2),e]

/-! Assign a port to the third corner of the dual triangle on its
edge.  Two of the selected ports have the same interior corner, so one
of the allowed cuts starts and ends at triangles incident to that corner. -/
theorem Disk.chooseTwo {k J : ℕ} {R : ℕ → ℕ → Prop} (h : M.Disk A x l)
    (cl : M.Clean A (x::l)) (big : 1 < A.card)
    (len : l.length+1 = k+2) (le : (M.interior A (x::l)).card ≤ J) (hR : Picks k J R) :
    ∃ i p a b t z e, i < k+2 ∧ p < k ∧ R i p ∧
      M.Disk A a (b::t) ∧ M.Clean A (a::b::t) ∧
      M.edge a b ∈ M.mark z A ∧ e ∈ M.mark z A ∧
      (M.line b t a)[p]? = some e ∧
      (M.line a (b::t) a).rotate (turnBy k i) = M.line x l x := by
  let L := M.line x l x
  have ln : L.length = k+2 := by rw [show L = M.line x l x from rfl,line_length,len]
  have all (i : ℕ) : ∃ z, i < k+2 → z ∈ M.interior A (x::l) ∧
      ∃ e ∈ M.mark z A, L[i]? = some e := by
    by_cases hi : i < k+2
    · have il : i < L.length := by omega
      have he : L[i] ∈ M.G.cut A := by
        rw [h.cut,List.mem_toFinset]
        exact List.getElem_mem il
      obtain ⟨z,u,w⟩ := Finset.mem_biUnion.mp (h.cover cl big he)
      exact ⟨z,fun _ => ⟨u,_,w,List.getElem?_eq_getElem il⟩⟩
    exact ⟨x,fun hi' => (hi hi').elim⟩
  choose f hf using all
  obtain ⟨i,p,hi,hp,r,eq⟩ := pick2 hR le f (fun i hi => (hf i hi).1)
  obtain ⟨e₁,m₁,e₁'⟩ := (hf i hi).2
  obtain ⟨e,m,e'⟩ := (hf _ (Nat.mod_lt (p+1+i) (by omega : 0 < k+2))).2
  rw [← eq] at m
  obtain ⟨a,s,d,g,ls,ep⟩ := h.rebase cl (by rw [len]; exact Nat.mod_lt (k+2-i) (by omega) :
    turnBy k i < l.length+1)
  obtain _|⟨b,t⟩ := s
  · have := d.size; contradiction
  have re : M.line a (b::t) a = L.rotate i := by
    apply (List.rotate_eq_rotate (n := turnBy k i)).mp
    rw [ep,reverseTurn ln hi]
  have front : (M.line a (b::t) a)[0]? = some e₁ := by
    rw [re,List.getElem?_rotate (by omega),Nat.zero_add,Nat.mod_eq_of_lt (by omega)]
    exact e₁'
  rw [line,List.getElem?_cons_zero,Option.some.injEq] at front
  refine ⟨i,p,a,b,t,f i,e,hi,hp,r,d,g,front.symm ▸ m₁,m,?_,ep⟩
  have q : (M.line a (b::t) a)[p+1]? = some e := by
    rw [re,List.getElem?_rotate (by omega),ln,e']
  rwa [line,List.getElem?_cons_succ] at q

end Plane
end

noncomputable section
namespace Plane
variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E] {M : Plane V F E}
  {x a b c z : F} {l r t : List F} {e : E} {A B C : Finset V} {v : V}

def Solid (M : Plane V F E) (A : Finset V) (L : List E) : Prop :=
  ∃ i, A.card + 2 = L.length + 2*i ∧ Valid (.solid L.length i) (M.Has A L) ∧ M.Rim A L

def Strip (M : Plane V F E) (A : Finset V) (L : List E) : Prop :=
  ∃ k i, 0 < k ∧ L.length = k+2 ∧ A.card = k+2*i ∧
    Valid (.strip k i) (M.Has A L) ∧ M.Rim A L

def Reduce (M : Plane V F E) (N : ℕ) :=
  ∀ (B : Finset V) z r, B.card < N → M.Disk B z r → M.Clean B r → M.Strip B (M.line z r z)

theorem Disk.side {N : ℕ} (ih : M.Reduce N)
    (h : M.Disk A z (a::b::l)) (cl : M.Clean A (a::b::l)) (le : A.card ≤ N)
    (hl : l ≠ []) (he : M.edge a b ∈ M.mark z A) :
    ∃ i u v, A.card = l.length+1+2*i ∧ (∀ t, Tip t → u t) ∧
      Valid (.strip l.length i) v ∧ Combining 2 (l.length+1) u v (M.Has A (M.line z (a::b::l) z)) := by
  obtain ⟨w,hw,g,d⟩ := h.trim hl he
  have e := Finset.card_erase_of_mem hw
  have pos := Finset.card_pos.mpr h.nonempty
  obtain ⟨k,i,_,f,p,v,r⟩ := ih _ _ _ (by omega) d
    (cl.restrict (Finset.erase_subset ..) (by simp; grind only))
  simp only [line_length,List.length_cons] at f
  have ek : k = l.length := by omega
  subst k
  have ha : M.Rim {w} [M.edge z a,M.edge a b,M.edge z b] := starRim g
  rw [line] at r v
  have hA := h.rim
  rw [line,line] at hA ⊢
  refine ⟨i,_,_,by omega,fun _ h => ha.unit h,v,?_⟩
  have d' : Disjoint {w} (A.erase w) := by simp
  have u : {w} ∪ A.erase w = A := by rw [Finset.singleton_union,Finset.insert_erase hw]
  have op : Combining _ _ _ _ _ := joinAvailable (L := [M.edge z a,M.edge a b]) d' ha r (by rw [u]; exact hA)
  rw [u,line_length] at op
  exact @op

theorem Disk.fork {k i p N : ℕ} (ih : M.Reduce N)
    (h : M.Disk A z l) (cl : M.Clean A l) (le : A.card ≤ N)
    (sz : A.card = k+1+2*i) (hl : l.length = k+2) (hp : p < k)
    (he : e ∈ M.mark z A) (po : (M.line z l z)[p+1]? = some e) :
    ∀ P, Rules P → Fork P p (k-p) i (M.Has A (M.line z l z)) := by
  intro P rules
  obtain ⟨s,a,b,r,rfl,rfl⟩ := middleEdge l p (by omega)
  simp only [List.length_append,List.length_cons] at hl
  have eq : k-s.length = r.length := by omega
  rw [eq]
  have hr : r ≠ [] := by intro u; simp [u] at *; omega
  rw [splitLine,line,List.getElem?_append_right (by simp),line_length,
    Nat.sub_self,List.getElem?_cons_zero,Option.some.injEq] at po
  subst e
  by_cases hs : s = []
  · subst s
    obtain ⟨j,u,v,g,t,f,c⟩ := h.side ih cl le hr he
    simp only [List.length_nil] at hl
    have ej : j=i := by omega
    subst j
    exact ⟨0,i,u,v,_,by omega,t,f P rules,c,.inl ⟨rfl,rfl,rfl⟩⟩
  have g := (splitOK.mp h.ok).2
  rw [ok] at g
  obtain ⟨w,hw,az,_,star⟩ := marked he ((edgeIn g.1).mpr (.inl rfl))
    ((edgeIn g.1).mpr (.inr rfl)) g.1.ne
  have t : M.edge z a ∈ M.G.regionEdges A := by
    apply touch _ hw
    rw [← Network.mem_star,star,M.flip az]
    simp
  obtain ⟨B,C,dj,u,hb,hc⟩ := h.divide hs (by simp) az.symm t (h.diag hs (by simp) az.symm)
  have vol : B.card + C.card = A.card := by rw [← u,Finset.card_union_of_disjoint dj]
  have pc := Finset.card_pos.mpr hc.nonempty
  have bA : B ⊆ A := by rw [← u]; exact Finset.subset_union_left
  have cA : C ⊆ A := by rw [← u]; exact Finset.subset_union_right
  obtain ⟨j,m,_,len,bc,bv,br⟩ := ih _ _ _ (by omega) hb (cl.restrict bA (by simp; grind only))
  simp only [line_length,List.length_append,List.length_singleton] at len
  have ej : j = s.length := by omega
  subst j
  obtain ⟨n,T,v,cc,tip,cv,cr⟩ := hc.side ih (cl.restrict cA (fun _ u => List.mem_append_right s u)) (by omega) hr
    (subMark cA he (by rw [hc.cut,line,line]; simp))
  have rc := hc.rim
  have ra := h.rim
  rw [splitLine,line,M.flip az.symm] at bv br
  rw [line] at rc cr
  rw [splitLine] at ra ⊢
  rw [← u] at ra
  have link : Combining _ _ _ _ _ := joinAvailable dj br rc ra
  simp only [u,line_length,List.length_cons] at link
  exact ⟨m,n,T,v,_,by omega,tip,cv P rules,cr,
    .inr ⟨List.length_pos_of_ne_nil hs,_,bv P rules,link⟩⟩

end Plane
end

noncomputable section
namespace Plane
variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E] {M : Plane V F E}
  {x a b c z : F} {l r t : List F} {e : E} {A B C : Finset V} {v : V}

theorem Disk.glue {s j k : ℕ} {o : Bool} {L U : List E}
    (h : M.Disk A a (b::t)) (hv : v ∈ A)
    (ht : M.G.star v = {M.edge a b,M.edge a z,M.edge z b})
    (hc : M.Disk (A.erase v) z (b::(t++[a])))
    (len : t.length = k) (rot : (M.line a (b::t) a).rotate s = L)
    (aim : (if o then (L.rotate j).reverse else L.rotate j) = U) :
    Attaching (k+1) s j o (M.Has (A.erase v) (M.line z (b::(t++[a])) z)) (M.Has A U) := by
  have hr := hc.rim
  rw [line,splitLine,line] at hr ⊢
  have hp := h.rim
  rw [line] at hp rot
  have eA := Finset.insert_erase hv
  rw [← eA] at hp
  have step : Attaching _ _ _ _ _ _ :=
    capAvailable (s := s) (j := j) (o := o) hr (Finset.notMem_erase _ _) ht hp
  rw [eA,rot,aim,line_length,len] at step
  exact @step

theorem Disk.toStrip (h : M.Disk A x l)
    (g : M.Solid A (M.line x l x)) : M.Strip A (M.line x l x) := by
  obtain ⟨i,hv,hg,hr⟩ := g
  rw [line_length] at hv hg
  have := h.size
  let k := l.length - 1
  have eq : l.length + 1 = k+2 := by unfold k; omega
  rw [eq] at hg
  have pos : 0 < k := by omega
  exact ⟨k,i,pos,by rwa [line_length],by omega,fun P r => r.lone pos (hg P r),hr⟩

set_option maxHeartbeats 700000 in
theorem Disk.makeSolid (h : M.Disk A x l) (cl : M.Clean A (x::l))
    (ih : M.Reduce A.card) : M.Solid A (M.line x l x) := by
  have hv := h.volume
  have sz := h.size
  by_cases big : 1 < A.card
  · have notzero : 0 < (M.interior A (x::l)).card := by
      obtain ⟨e,he⟩ := h.bond.nonempty
      obtain ⟨z,g,_⟩ := Finset.mem_biUnion.mp (h.cover cl big he)
      exact Finset.card_pos.mpr ⟨_,g⟩
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero notzero.ne'
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l.length ≠ 0)
    rw [hn] at hv
    refine ⟨n+1,by rw [line_length,hv],?_,h.rim⟩
    rw [line_length,hk]
    intro P rules
    apply rules.cap (by omega : 0 < k)
    intro J hJ j hj o
    obtain ⟨y,r,d,c,len,base⟩ := h.orient cl (by omega : j < l.length+1) o
    constructor
    · intro _
      obtain _|⟨b,t⟩ := r
      · have := d.size; contradiction
      obtain ⟨z,hm⟩ := d.front c big
      obtain ⟨v,hv',hs,f,cl',_⟩ := d.pop c big hm
      have er := Finset.card_erase_of_mem hv'
      obtain ⟨kk,i,_,hl,vol,hu,_⟩ := ih _ _ _ (by omega) f cl'
      simp only [line_length,List.length_cons,List.length_append,List.length_nil] at hl len
      have ek : kk = k+1 := by omega
      have ei : i = n := by omega
      subst kk i
      exact ⟨_,hu P rules,d.glue hv' hs f (by omega) (List.rotate_zero _) base⟩
    intro _ R hR
    have le : (M.interior A (y::r)).card ≤ J := by have := d.volume; omega
    obtain ⟨s,p,a,b,t,z,e,hs,hp,w,g,c',hm,he,po,eq⟩ := d.chooseTwo c big (by omega) le hR
    obtain ⟨v,hv',ht,f,cl',_⟩ := g.pop c' big hm
    have er := Finset.card_erase_of_mem hv'
    have lt := congrArg List.length eq
    simp only [List.length_rotate,line_length,List.length_cons] at lt
    have u : (M.line z (b::(t++[a])) z)[p+1]? = some e := by
      rw [line,List.getElem?_cons_succ,splitLine,List.getElem?_append_left
        (by rw [line_length]; omega),po]
    have me := subMark (Finset.erase_subset v A) he (by
      rw [f.cut,List.mem_toFinset]; exact List.mem_of_getElem? u)
    exact ⟨s,p,_,hs,hp,w,f.fork (k:=k) (i:=n) ih cl' (by omega) (by omega)
      (by simp; omega) hp me u P rules,g.glue hv' ht f (by omega) eq base⟩
  have hp := Finset.card_pos.mpr h.nonempty
  obtain ⟨v,hv'⟩ := Finset.card_eq_one.mp (by omega : A.card = 1)
  have hl : (M.line x l x).length = 3 := by rw [line_length]; omega
  refine ⟨0,by omega,?_,h.rim⟩
  rw [hl]
  subst A
  intro P rules
  exact rules.tip (fun _ g => h.rim.unit g)

/-! A solid has no internal chord of its boundary polygon.  A strip
allows chords through its first boundary vertex.  Both conclusions
are proved at once by induction on the primal vertex count. -/
theorem Disk.assemble (h : M.Disk A x l) :
    (M.Clean A (x::l) → M.Solid A (M.line x l x)) ∧
    (M.Clean A l → M.Strip A (M.line x l x)) := by
  induction hA : A.card using Nat.strong_induction_on generalizing A x l with
  | h n ih =>
    subst n
    have isol : M.Clean A (x::l) → M.Solid A (M.line x l x) := by
      intro cl
      apply h.makeSolid cl
      intro B z r bl g k
      exact (ih _ bl g rfl).2 k
    refine ⟨isol,fun c => ?_⟩
    by_cases cl : M.Clean A (x::l)
    · exact h.toStrip (isol cl)
    obtain ⟨s,z,t,B,C,rfl,hs,ht,dj,eq,hb,hc,cb,cc⟩ := h.firstChord c cl
    have vol : B.card + C.card = A.card := by rw [← eq,Finset.card_union_of_disjoint dj]
    have pb := Finset.card_pos.mpr hb.nonempty
    have pc := Finset.card_pos.mpr hc.nonempty
    obtain ⟨i,hu,hg,hr⟩ := (ih B.card (by omega) hb rfl).1 cb
    obtain ⟨j,n,hj,hL,sC,hY,hR⟩ := (ih C.card (by omega) hc rfl).2 cc
    have g := hc.ok
    rw [ok] at g
    rw [splitLine,line,M.flip g.1] at hr hg
    rw [line] at hR hY
    have k := List.length_pos_of_ne_nil hs
    simp only [line_length,List.length_append,List.length_singleton] at hu hg
    simp only [line_length,List.length_cons] at hL
    have rp := h.rim
    rw [splitLine] at rp ⊢
    rw [← eq] at rp
    have re : Combining _ _ _ _ _ := joinAvailable dj hr hR rp
    simp only [line_length] at re
    rw [eq] at re rp
    refine ⟨s.length+j,i+n,by omega,by simp; omega,by omega,?_,rp⟩
    intro P r
    have ej : t.length = j := by omega
    rw [ej] at re
    exact r.join k hj (hg P r) (hY P r) re

end Plane
end

noncomputable section
namespace Plane
variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E] {M : Plane V F E}
  {x a b c z : F} {l r t : List F} {e : E} {A B C : Finset V} {v : V}

theorem nextEdge (M : Plane V F E) {f : E} (hf : f ∈ M.G.cut A)
    (hi : M.D.Incident f x) : ∃ e ∈ M.G.cut A, e ≠ f ∧ M.D.Incident e x := by
  let z := fun v => if v ∈ A then (1:ℝ) else 0
  have sup : M.D.flowSupport (M.G.gradient z) = M.G.cut A := M.G.support_cut M.D A
  rw [← sup] at hf ⊢
  obtain ⟨e,nz,hg,hw⟩ := M.D.flow_no_leaf M.simple _ (M.dual.dual_conserved_gradient M.G M.D z)
    ((M.D.mem_flowSupport _ _).mp hf) hi
  exact ⟨e,(M.D.mem_flowSupport _ _).mpr hg,nz,hw⟩

theorem Disk.ofFour (M : Plane V F E) (card : (M.G.cut A).card = 4) :
    ∃ a b c d, M.Disk A a [b,c,d] := by
  obtain ⟨e,he⟩ := Finset.card_pos.mp (by omega : 0 < (M.G.cut A).card)
  let a := M.D.tail e
  let b := M.D.head e
  have ne : a ≠ b := M.simple.loopless e
  have e₁ : M.D.Incident e a := .inl rfl
  have e₂ : M.D.Incident e b := .inr rfl
  obtain ⟨f,hf,fe,fb⟩ := M.nextEdge he e₂
  obtain ⟨g,hg,ge,ga⟩ := M.nextEdge he e₁
  obtain ⟨c,bc,pf⟩ := M.simple.incident_other M.D fb
  obtain ⟨d,ad,pg⟩ := M.simple.incident_other M.D ga
  have pe := M.D.pair_eq_of_incident ne e₁ e₂
  have ac : a ≠ c := by
    rintro rfl
    exact fe (M.simple.pair_injective (pf.trans ((Sym2.eq_swap ..).trans pe.symm)))
  have bd : b ≠ d := by
    rintro rfl
    exact ge (M.simple.pair_injective (pg.trans pe.symm))
  have gf : g ≠ f := by
    rintro rfl
    exact ge (M.simple.pair_injective ((M.D.pair_eq_of_incident ne ga fb).trans pe.symm))
  have rest : ∃ k, k ∈ M.G.cut A ∧ k ≠ e ∧ k ≠ f ∧ k ≠ g ∧ M.G.cut A = {e,f,g,k} := by
    let s := M.G.cut A
    have f' := Finset.mem_erase.mpr ⟨fe,hf⟩
    have g' := Finset.mem_erase.mpr ⟨gf,Finset.mem_erase.mpr ⟨ge,hg⟩⟩
    have sz : (((s.erase e).erase f).erase g).card = 1 := by
      unfold s
      rw [Finset.card_erase_of_mem g',Finset.card_erase_of_mem f',Finset.card_erase_of_mem he,card]
    obtain ⟨k,hk⟩ := Finset.card_eq_one.mp sz
    have kp : k ∈ ((s.erase e).erase f).erase g := by rw [hk]; simp
    simp only [Finset.mem_erase] at kp
    refine ⟨k,kp.2.2.2,kp.2.2.1,kp.2.1,kp.1,?_⟩
    change s = _
    rw [← hk]
    exact (by unfold s; rw [Finset.insert_erase g', Finset.insert_erase f', Finset.insert_erase he])
  obtain ⟨k,hk,ke,kf,kg,eq⟩ := rest
  have ends (z : F) (hz : M.D.Incident k z) : z = a ∨ z = b ∨ z = c ∨ z = d := by
    obtain ⟨j,hj,n,hz⟩ := M.nextEdge hk hz
    rw [eq] at hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rw [Network.incident_iff_mem_pair] at hz
    rcases hj with rfl|rfl|rfl|rfl
    · rw [pe,Sym2.mem_iff] at hz; tauto
    · rw [pf,Sym2.mem_iff] at hz; tauto
    · rw [pg,Sym2.mem_iff] at hz; tauto
    contradiction
  have cd : c ≠ d := by
    rintro rfl
    have z₀ := ends _ (.inl rfl)
    have z₁ := ends _ (.inr rfl)
    have nl := M.simple.loopless k
    have x₁ := mt (fun h => M.simple.pair_injective h : s(M.D.tail k,M.D.head k) = s(M.D.tail e,M.D.head e) → k=e) ke
    have x₂ := mt (fun h => M.simple.pair_injective h : s(M.D.tail k,M.D.head k) = s(M.D.tail f,M.D.head f) → k=f) kf
    have x₃ := mt (fun h => M.simple.pair_injective h : s(M.D.tail k,M.D.head k) = s(M.D.tail g,M.D.head g) → k=g) kg
    rw [pe,Sym2.eq_iff] at x₁
    rw [pf,Sym2.eq_iff] at x₂
    rw [pg,Sym2.eq_iff] at x₃
    grind only
  have kc : M.D.Incident k c := by
    obtain ⟨j,hj,n,hz⟩ := M.nextEdge hf
      ((M.D.incident_iff_mem_pair f c).mpr (by rw [pf]; simp))
    rw [eq] at hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl|rfl|rfl|rfl
    · rw [Network.incident_iff_mem_pair,pe,Sym2.mem_iff] at hz; grind only
    · contradiction
    · rw [Network.incident_iff_mem_pair,pg,Sym2.mem_iff] at hz; grind only
    exact hz
  have kd : M.D.Incident k d := by
    obtain ⟨j,hj,n,hz⟩ := M.nextEdge hg
      ((M.D.incident_iff_mem_pair g d).mpr (by rw [pg]; simp))
    rw [eq] at hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl|rfl|rfl|rfl
    · rw [Network.incident_iff_mem_pair,pe,Sym2.mem_iff] at hz; grind only
    · rw [Network.incident_iff_mem_pair,pf,Sym2.mem_iff] at hz; grind only
    · contradiction
    exact hz
  obtain ⟨l₁,r₁⟩ := M.pair pe
  obtain ⟨l₂,r₂⟩ := M.pair pf
  obtain ⟨l₃,r₃⟩ := M.spoke kc kd cd
  obtain ⟨l₄,r₄⟩ := M.pair (pg.trans (Sym2.eq_swap ..))
  refine ⟨a,b,c,d,⟨⟨l₁,l₂,l₃,l₄⟩,by simp [ne,ac,ad,bc,bd,cd],by simp⟩,?_⟩
  ext j
  rw [eq]
  simp only [List.mem_toFinset,line,r₁,r₂,r₃,r₄,Finset.mem_insert,Finset.mem_singleton,
    List.mem_cons,List.not_mem_nil]
  tauto

end Plane
end

noncomputable section
namespace Plane
variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E] {M : Plane V F E}
  {x a b c z : F} {l r t : List F} {e : E} {A B C : Finset V} {v : V}

theorem Disk.triClean (h : M.Disk A x [a,b]) : M.Clean A [x,a,b] := by
  intro e _ f
  rw [h.cut]
  have nl := M.simple.loopless e
  simp only [Plane.sides,List.mem_cons,List.not_mem_nil] at f
  simp only [List.mem_toFinset,line,List.mem_cons,List.not_mem_nil]
  suffices k : s(M.D.tail e,M.D.head e) = s(x,a) ∨ s(M.D.tail e,M.D.head e) = s(a,b) ∨
      s(M.D.tail e,M.D.head e) = s(b,x) by
    rcases k with k|k|k
    · exact .inl (M.pair k).2.symm
    · exact .inr (.inl (M.pair k).2.symm)
    exact .inr (.inr (.inl (M.pair k).2.symm))
  simp only [Sym2.eq_iff]
  grind only

def Bisect (M : Plane V F E) (A : Finset V) (ports : List E) : Prop :=
  ∃ B C L R e, Disjoint B C ∧ B ∪ C = A ∧ L.length = 2 ∧ R.length = 2 ∧
    ports = L ++ R ∧ M.Solid B (L ++ [e]) ∧ M.Solid C (e::R)

theorem Disk.halve {d : F} (h : M.Disk A x [b,c,d])
    (g : M.D.graph.Adj x c) (hr : M.edge x c ∈ M.G.regionEdges A)
    (hn : M.edge x c ∉ M.G.cut A) : M.Bisect A (M.line x [b,c,d] x) := by
  obtain ⟨B,C,dj,eq,hb,hc⟩ := Disk.divide (l := [b]) (r := [d]) h
    (by simp) (by simp) g hr hn
  refine ⟨B,C,M.line x [b] c,M.line c [d] x,M.edge x c,dj,eq,rfl,rfl,rfl,?_,?_⟩
  · have u := hb.assemble.1 hb.triClean
    rw [splitLine,line,M.flip g] at u
    exact u
  exact hc.assemble.1 hc.triClean

theorem Disk.either {d : F} (h : M.Disk A x [b,c,d]) :
    M.Solid A (M.line x [b,c,d] x) ∨
      ∃ L R, M.line x [b,c,d] x = L ++ R ∧ M.Bisect A (R ++ L) := by
  by_cases cl : M.Clean A [x,b,c,d]
  · exact .inl (h.assemble.1 cl)
  right
  unfold Clean at cl
  push Not at cl
  obtain ⟨e,he,ends',hn⟩ := cl
  have nl := M.simple.loopless e
  have k : s(M.D.tail e,M.D.head e) = s(x,c) ∨ s(M.D.tail e,M.D.head e) = s(b,d) := by
    have hb := h.ok
    simp only [ok] at hb
    have ne (a z : F) (_g : M.D.graph.Adj a z) (u : M.edge a z ∈ M.G.cut A) :
        s(M.D.tail e,M.D.head e) ≠ s(a,z) := by
      intro p
      exact hn (by rw [← (M.pair p).2]; exact u)
    have k₀ := ne _ _ hb.1 (by rw [h.cut]; simp [line])
    have k₁ := ne _ _ hb.2.1 (by rw [h.cut]; simp [line])
    have k₂ := ne _ _ hb.2.2.1 (by rw [h.cut]; simp [line])
    have k₃ := ne _ _ hb.2.2.2 (by rw [h.cut]; simp [line])
    simp only [Plane.sides,List.mem_cons,List.not_mem_nil] at ends'
    simp only [ne_eq,Sym2.eq_iff] at k₀ k₁ k₂ k₃ ⊢
    grind only
  rcases k with k|k
  · obtain ⟨g,rfl⟩ := M.pair k
    exact ⟨[],M.line x [b,c,d] x,rfl,by rw [List.append_nil]; exact h.halve g he hn⟩
  obtain ⟨g,rfl⟩ := M.pair k
  have hr : M.Disk A b [c,d,x] := Disk.spliceAt (l := []) (r := [c,d]) h
  exact ⟨[M.edge x b],M.line b [c,d] x,rfl,hr.halve g he hn⟩

def Thick (M : Plane V F E) (A : Finset V) : Prop :=
  ∀ v ∈ A, ∃ e ∈ M.G.star v, ∃ f ∈ M.G.star v,
    e ≠ f ∧ e ∉ M.G.cut A ∧ f ∉ M.G.cut A

theorem Thick.size (g : M.Thick A) (sub : B ⊆ A) {L : List E}
    (h : M.Solid B L) (len : L.length = 3)
    (few : ∀ f ∈ M.G.cut B, f ∉ M.G.cut A → f = e) : 3 ≤ B.card := by
  obtain ⟨i,vol,_,_⟩ := h
  by_contra! lt
  obtain ⟨v,hv⟩ := Finset.card_eq_one.mp (by omega : B.card = 1)
  obtain ⟨f,hf,k,hk,ne,nf,nk⟩ := g v (sub (by simp [hv]))
  rw [hv,oneCut] at few
  exact ne ((few _ hf nf).trans (few _ hk nk).symm)

theorem Thick.solid (g : M.Thick A) (vol : A.card = 4) {d : F}
    (h : M.Disk A x [b,c,d]) : M.Solid A (M.line x [b,c,d] x) := by
  rcases h.either with hs|⟨L,R,eq,B,C,P,Q,e,dj,u,lP,lQ,hp,gp,gq⟩
  · exact hs
  have cut : M.G.cut A = (P ++ Q).toFinset := by
    rw [h.cut,eq,← hp]
    ext
    simp [or_comm]
  have sB : B ⊆ A := by rw [← u]; exact Finset.subset_union_left
  have sC : C ⊆ A := by rw [← u]; exact Finset.subset_union_right
  have hp' := g.size (e := e) sB gp (by simp [lP]) (by
    obtain ⟨_,_,_,re⟩ := gp
    intro f hf hn
    rw [re.cut] at hf
    rw [cut] at hn
    simp at hf hn
    tauto)
  have hq' := g.size (e := e) sC gq (by simp [lQ]) (by
    obtain ⟨_,_,_,re⟩ := gq
    intro f hf hn
    rw [re.cut] at hf
    rw [cut] at hn
    simp at hf hn
    tauto)
  rw [← u,Finset.card_union_of_disjoint dj] at vol
  omega

end Plane
end

noncomputable section
namespace Plane
variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E] {M : Plane V F E}
  {x a b c z : F} {l r t : List F} {e : E} {A B C : Finset V} {v : V}

theorem Thick.bound (g : M.Thick A) : (M.G.cut A).card ≤ A.card := by
  let B := fun v => M.G.star v ∩ M.G.cut A
  have sub : M.G.cut A ⊆ A.biUnion B := by
    intro e he
    obtain ⟨v,hv,hg⟩ := touches (M.cutTouch A he)
    exact Finset.mem_biUnion.mpr ⟨v,hv,Finset.mem_inter.mpr ⟨(M.G.mem_star _ _).mpr hg,he⟩⟩
  have card (v : V) (hv : v ∈ A) : (B v).card ≤ 1 := by
    obtain ⟨e,he,f,hf,ne,ke,kf⟩ := g v hv
    have s : insert e (insert f (B v)) ⊆ M.G.star v :=
      Finset.insert_subset_iff.mpr ⟨he,Finset.insert_subset_iff.mpr
        ⟨hf,Finset.inter_subset_left⟩⟩
    have u := Finset.card_le_card s
    rw [M.G.card_star M.primal, M.cubic, Finset.card_insert_of_notMem (by simp [B,ne,ke]),
      Finset.card_insert_of_notMem (by simp [B,kf])] at u
    omega
  calc
    _ ≤ _ := Finset.card_le_card sub
    _ ≤ _ := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ A, 1 := Finset.sum_le_sum card
    _ = _ := by simp

theorem square (M : Plane V F E) {p q r s : V} (ne : p ≠ r) (nq : q ≠ s)
    (u : M.G.graph.Adj p q) (w : M.G.graph.Adj q r)
    (y : M.G.graph.Adj r s) (z : M.G.graph.Adj s p) :
    M.Thick {p,q,r,s} ∧ ({p,q,r,s} : Finset V).card = 4 := by
  let A : Finset V := {p,q,r,s}
  have arm {a b : V} (ha : a ∈ A) (hb : b ∈ A) (g : M.G.graph.Adj a b) :
      ∃ e ∈ M.G.star a, M.G.Incident e b ∧ e ∉ M.G.cut A := by
    obtain ⟨_,e,t⟩ := g
    refine ⟨e,?_,?_,?_⟩
    · rw [Network.mem_star,Network.Incident]; grind only
    · unfold Network.Incident; grind only
    rw [Network.mem_cut]
    grind only
  have both {a b c : V} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
      (g : M.G.graph.Adj a b) (t : M.G.graph.Adj a c) (h : b ≠ c) :
      ∃ e ∈ M.G.star a, ∃ f ∈ M.G.star a, e ≠ f ∧ e ∉ M.G.cut A ∧ f ∉ M.G.cut A := by
    obtain ⟨e,he,eb,k⟩ := arm ha hb g
    obtain ⟨f,hf,fc,n⟩ := arm ha hc t
    refine ⟨e,he,f,hf,?_,k,n⟩
    rintro rfl
    have ep := M.G.pair_eq_of_incident g.ne ((M.G.mem_star _ _).mp he) eb
    rw [Network.incident_iff_mem_pair,ep,Sym2.mem_iff] at fc
    exact fc.elim t.ne.symm h.symm
  constructor
  · intro v hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl|rfl|rfl|rfl
    · exact both (by simp [A]) (by simp [A]) (by simp [A]) u z.symm nq
    · exact both (by simp [A]) (by simp [A]) (by simp [A]) w u.symm ne.symm
    · exact both (by simp [A]) (by simp [A]) (by simp [A]) y w.symm nq.symm
    exact both (by simp [A]) (by simp [A]) (by simp [A]) z y.symm ne
  simp [u.ne,ne,z.ne.symm,w.ne,nq,y.ne]

theorem init (M : Plane V F E) (tri : ThreeVertexConnected M.G.graph)
    (vol : 10 ≤ Fintype.card V)
    (sq : ∃ p q r s, p ≠ r ∧ q ≠ s ∧ M.G.graph.Adj p q ∧ M.G.graph.Adj q r ∧
      M.G.graph.Adj r s ∧ M.G.graph.Adj s p) :
    ∃ (A : Finset V) (a b c d : F), A.card = 4 ∧ M.Disk A a [b,c,d] ∧ M.Solid A (M.line a [b,c,d] a) := by
  obtain ⟨p,q,r,s,ne,nq,h,g,t,f⟩ := sq
  obtain ⟨k,sz⟩ := M.square ne nq h g t f
  let A : Finset V := {p,q,r,s}
  have out : ∃ v, v ∉ A := by
    by_contra! ht
    have hv : A = Finset.univ := Finset.eq_univ_of_forall ht
    change A.card = 4 at sz
    rw [hv,Finset.card_univ] at sz
    omega
  have lower := M.G.cut_card_three tri (by omega) A ⟨p,by simp [A]⟩ out
  have upper := k.bound
  have vc := M.G.cubic_region_count M.primal M.cubic A
  have eq : (M.G.cut A).card = 4 := by unfold A at *; omega
  obtain ⟨a,b,c,d,hD⟩ := Disk.ofFour M eq
  exact ⟨A,a,b,c,d,sz,hD,k.solid sz hD⟩

end Plane
end

noncomputable section

/-! Only the following two combinatorial assertions are needed. The square
has one interior dual vertex. Its exterior contains at most fifteen, or
consists of two triangular regions with at most fifteen between them. -/
structure Book : Prop where
  whole : ∀ {u v i}, Valid (.solid 4 1) u → Valid (.solid 4 i) v → i ≤ 15 →
    ∃ p q, u p ∧ v q ∧ Fit p q
  parts : ∀ {u v w i j s}, Valid (.solid 4 1) u → Valid (.solid 3 i) v →
    Valid (.solid 3 j) w → i + j ≤ 15 → s < 4 →
    ∃ p a b q r, u p ∧ v a ∧ w b ∧ Link 2 1 2 a b q ∧ Spin 4 s q r ∧ Fit p r

theorem Plane.win (cert : Book) {V F E : Type} [Fintype V] [Fintype F] [Fintype E]
    (M : Plane V F E) (tri : ThreeVertexConnected M.G.graph) (lo : 10 ≤ Fintype.card V)
    (hi : Fintype.card V ≤ 36)
    (sq : ∃ p q r s, p ≠ r ∧ q ≠ s ∧ M.G.graph.Adj p q ∧ M.G.graph.Adj q r ∧
      M.G.graph.Adj r s ∧ M.G.graph.Adj s p) : M.Wins := by
  obtain ⟨A,a,b,c,d,va,h,i,vol,gv,ru⟩ := M.init tri lo sq
  have hl : (M.line a [b,c,d] a).length = 4 := by simp
  rw [hl] at vol gv
  have ei : i = 1 := by omega
  subst i
  have outside : (Aᶜ).card ≤ 32 := by rw [Finset.card_compl]; omega
  rcases h.compl.either with ⟨j,w,gy,ry⟩ | ⟨L,R,eq,B,C,P,Q,e,dj,hbc,pl,ql,hk,sp,sq⟩
  · rw [hl] at w gy
    obtain ⟨p,q,tp,tq,k⟩ := cert.whole gv gy (by omega)
    exact (Plane.Has.fit tp tq) h.rim k
  obtain ⟨i,vi,hv,rv⟩ := sp
  obtain ⟨j,vj,hw,rw'⟩ := sq
  have lp : (P ++ [e]).length = 3 := by simp [pl]
  have lq : (e::Q).length = 3 := by simp [ql]
  rw [lp] at vi hv
  rw [lq] at vj hw
  rw [← hbc,Finset.card_union_of_disjoint dj] at outside
  have lr : (P ++ Q).length = 4 := by simp [pl,ql]
  have rim : M.Rim (B ∪ C) (P ++ Q) := by
    rw [hbc,← hk]
    refine ⟨?_,?_⟩
    · rw [h.compl.cut,eq]; ext; simp [or_comm]
    have nd := h.nodup
    rw [eq] at nd
    exact (List.perm_append_comm : (R ++ L).Perm (L ++ R)).nodup_iff.mpr nd
  obtain ⟨p,a1,b1,q,r,tp,ta,tb,link,rot,win⟩ := cert.parts gv hv hw (by omega) (Nat.mod_lt R.length (by decide))
  have step := joinAvailable dj rv rw' rim ta tb (r := q) (by rw [pl,ql]; exact link)
  rw [← lr] at rot
  have full := step.spin rot
  rw [hbc,List.rotate_mod,← hk,List.rotate_append_length_eq,← eq] at full
  exact Plane.Has.fit tp full h.rim win

open OMA.S_opg_decomposing_the_prism_of_a_3_connected_cubic_planar_graphs_in_hamilton_cycles

theorem solveGraph (cert : Book) {V : Type} [Fintype V] [dV : DecidableEq V] (G : SimpleGraph V) [dg : DecidableRel G.Adj]
    (h3 : IsKVertexConnected G 3) (hc : G.IsRegularOfDegree 3) (hp : IsPlanar G)
    (lo : 10 ≤ Fintype.card V) (hi : Fintype.card V ≤ 36)
    (sq : ∃ p q r s, p ≠ r ∧ q ≠ s ∧ G.Adj p q ∧ G.Adj q r ∧ G.Adj r s ∧ G.Adj s p) :
    ∃ v, ∃ w : G.Walk v v, w.IsHamiltonianCycle := by
  have hdeq : dV = Classical.decEq V := Subsingleton.elim _ _
  subst dV
  have hdrel : dg = fun a b => Classical.propDecidable (G.Adj a b) := Subsingleton.elim _ _
  subst dg
  have k : ThreeVertexConnected G := ⟨by omega,fun S hs => h3.2 S (by omega)⟩
  obtain ⟨emb⟩ := AstraPlanar.bridge hp
  let : Nonempty V := k.connected.nonempty
  obtain ⟨N,F,f,D,hr,hd⟩ := emb.exists_exact_dual k.connected
  let : Fintype F := f
  have sn : N.Simple := by
    refine ⟨hr.loopless,?_⟩
    intro e f hef
    apply Subtype.ext
    rw [← hr e,← hr f]
    exact hef
  have nc : N.graph.IsRegularOfDegree 3 := by rw [hr.graph_eq]; exact hc
  have nk : ThreeVertexConnected N.graph := hr.graph_eq.symm ▸ k
  let M : Plane V F G.edgeSet := ⟨N,D,hd,sn,hd.simple_dual N D nk (by omega),nc,
    fun v => Classical.choice (hd.cubic_face_triangles N D sn nk (by omega) nc v)⟩
  rw [← hr.graph_eq] at sq ⊢
  exact M.win cert nk lo hi sq

theorem conclusion (cert : Book) : OMA.R_opg_decomposing_the_prism_of_a_3_connected_cubic_planar_graphs_in_hamilton_cycles_R2_H1_R1.H1 := by
  intro m lo hi G _ h3 hc hp _ sq
  exact solveGraph cert G h3 hc hp (by simp; omega) (by simp; omega) sq

end
end Prism

/-! Packed finite relations. All operations on the tables below are reduced
by the kernel on natural numbers. The lemmas in this section describe the
entry at an arbitrary index without assuming a fixed machine-word size. -/
namespace Prism
namespace Bits
noncomputable section

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 150000 in
theorem cutsChecked : allCuts := by
  unfold allCuts
  refine (more ?_ (more ?_ (more ?_ (more ?_ ?_)))) <;> decide +kernel

theorem pow_eq (n : ℕ) : pow n = 2^n := by
  change 1 <<< n = _
  rw [Nat.shiftLeft_eq,one_mul]

theorem mask_eq (n : ℕ) : mask n = 2^n-1 := by
  unfold mask
  rw [pow_eq]; rfl

theorem low_eq (n x : ℕ) : low n x = x % 2^n := by
  unfold low
  rw [mask_eq]
  exact Nat.and_two_pow_sub_one_eq_mod x n

theorem mask_add (d n : ℕ) : mask (d+n) = 2^d * mask n + mask d := by
  simp only [mask_eq,pow_add,Nat.mul_sub, mul_one]
  have := Nat.le_mul_of_pos_right (2^d) (pow_pos (by decide : 0 < (2:ℕ)) n)
  have := pow_pos (by decide : 0 < (2:ℕ)) d
  omega

theorem geom (d n : ℕ) : mask (d*n) / mask d * mask d = mask (d*n) := by
  rw [Nat.div_mul_cancel]
  · induction n with
    | zero => simp [mask_eq]
    | succ n ih =>
      rw [Nat.mul_succ,add_comm,mask_add]
      exact dvd_add (dvd_mul_of_dvd_right ih _) (dvd_refl _)

theorem many_succ {d : ℕ} (hd : 0 < d) (n x : ℕ) :
    many d (n+1) x = 2^d * many d n x + low d x := by
  have big : 0 < mask d := by
    rw [mask_eq]
    exact Nat.sub_pos_of_lt (one_lt_pow₀ (by decide : 1 < (2:ℕ)) hd.ne')
  change low d x * (mask (d*(n+1)) / mask d) =
    2^d * (low d x * (mask (d*n) / mask d)) + low d x
  apply Nat.eq_of_mul_eq_mul_right big
  rw [mul_assoc,geom _ _,add_mul,mul_assoc,mul_assoc,geom _ _]
  rw [Nat.mul_succ,add_comm,mask_add]; ring

theorem many_bit {d n j : ℕ} (x : ℕ) {i : ℕ} (hi : i < n) (hj : j < d) :
    (many d n x).testBit (d*i+j) = x.testBit j := by
  have hd : 0 < d := by omega
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [many_succ hd,low_eq,Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (by positivity))]
    cases i with
    | zero => simp [hj]
    | succ i =>
      rw [if_neg (by rw [Nat.mul_succ]; omega),Nat.mul_succ,
        show d*i+d+j-d=d*i+j by omega]
      exact ih (by omega)

theorem stripe {d n : ℕ} {i j : ℕ} (h : i < n) (k : j < d) (s : ℕ) :
    (many d n (mask s)).testBit (d*i+j) = decide (j < s) := by
  rw [many_bit _ h k,mask_eq,Nat.testBit_two_pow_sub_one]

end

noncomputable section

theorem spread_rec (h a b x : ℕ) : spread (h+1) a b x =
    (spread h (2*a) (2*b) x &&& many (2*b) (pow h) (mask a)) |||
    ((spread h (2*a) (2*b) x <<< (b-a)) &&& (many (2*b) (pow h) (mask a) <<< b)) := rfl

theorem spread_bit {a b : ℕ} (x : ℕ) (ab : a ≤ b) {h i j : ℕ}
    (hi : i < 2^h) (hj : j < b) :
    (spread h a b x).testBit (b*i+j) =
      (decide (j < a) && x.testBit (a*i+j)) := by
  induction h generalizing a b i j with
  | zero =>
    have : i = 0 := by simpa using hi
    subst i
    change (low _ _).testBit _ = _
    rw [low_eq]
    simp
  | succ h ih =>
    rw [spread_rec,pow_eq,Nat.testBit_or,Nat.testBit_and,Nat.testBit_and,
      Nat.testBit_shiftLeft,Nat.testBit_shiftLeft]
    rw [pow_succ] at hi
    obtain ⟨u,rfl|rfl⟩ : ∃ u, i = 2*u ∨ i = 2*u+1 := by use i/2; omega
    · have hu : u < 2^h := by omega
      have ha : a*(2*u)+j = 2*a*u+j := by ring
      rw [show b*(2*u)+j=2*b*u+j by ring,ha,stripe hu (by omega : j < 2*b),
        ih (by omega) hu (by omega : j < 2*b)]
      have lo : (decide (2*b*u+j ≥ b) &&
          (many (2*b) (2^h) (mask a)).testBit (2*b*u+j-b)) = false := by
        cases u with
        | zero => simp [hj]
        | succ u =>
          rw [show 2*b*(u+1)+j-b = 2*b*u+(b+j) by rw [Nat.mul_succ]; omega,
            stripe (by omega : u < 2^h) (by omega : b+j < 2*b)]
          simp [show ¬ b+j < a by omega]
      rw [lo]
      by_cases h : j < a
      · simp [h, show j < 2*a by omega]
      simp [h]
    · have hu : u < 2^h := by omega
      rw [show b*(2*u+1)+j=2*b*u+(b+j) by ring,
        show 2*b*u+(b+j)-b=2*b*u+j by omega,
        stripe hu (by omega : b+j < 2*b),stripe hu (by omega : j < 2*b)]
      by_cases h : j < a
      · rw [show 2*b*u+(b+j)-(b-a)=2*b*u+(a+j) by omega,ih (j := a+j) (by omega) hu (by omega)]
        simp [h,show a+j < 2*a by omega,show ¬ b+j < a by omega,
          show 2*b*u+(b+j) ≥ b by omega,show 2*b*u+(b+j) ≥ b-a by omega,
          show a*(2*u+1)+j=2*a*u+(a+j) by ring]
      simp [h,show ¬ b+j < a by omega]

end

noncomputable section

theorem bit_one (i : ℕ) : Nat.testBit 1 i = decide (i=0) := by
  rw [Bool.eq_iff_iff,Nat.testBit_one_eq_true_iff_self_eq_zero,decide_eq_true_iff]

theorem fill_bit {b n : ℕ} {A X : ℕ}
    (h : ∀ i < n, ∀ j < b, Nat.testBit A (b*i+j) = (decide (j=0) && X.testBit i))
    {i j : ℕ} (hi : i < n) (hj : j < b) :
    (A * mask b).testBit (b*i+j) = X.testBit i := by
  induction i generalizing A X n
  all_goals
    have base : A % 2^b = if X.testBit 0 then 1 else 0 := by
      apply Nat.eq_of_testBit_eq
      intro p
      rw [Nat.testBit_mod_two_pow]
      by_cases hn : p < b
      · have z := h 0 (by omega) p hn
        simp only [Nat.mul_zero,zero_add] at z
        rw [z]
        cases X.testBit 0 <;> simp [hn,bit_one]
      have : p ≠ 0 := by omega
      cases X.testBit 0 <;> simp [hn,this,bit_one]
    have h0 : A % 2^b * mask b < 2^b := by
      rw [mask_eq,base]
      have : 0 < 2^b := by positivity
      split <;> simp
    conv_lhs =>
      arg 1
      rw [show A = 2^b * (A/2^b) + A%2^b from (Nat.div_add_mod A (2^b)).symm,add_mul,mul_assoc]
    rw [Nat.testBit_two_pow_mul_add _ h0]
  case zero =>
      rw [Nat.mul_zero,zero_add,if_pos hj,base,mask_eq]
      cases X.testBit 0 <;> simp [hj]
  case succ i ih =>
      rw [Nat.mul_succ,if_neg (by omega), show b*i+b+j-b=b*i+j by omega]
      rw [← Nat.testBit_div_two]
      apply ih (n := n-1) _ (by omega)
      intro a ha c hc
      rw [Nat.testBit_div_two_pow,Nat.testBit_div_two,
        show b*a+c+b = b*(a+1)+c by ring]
      exact h _ (by omega) c hc

theorem blow_bit {h b i j : ℕ} (x : ℕ) (hi : i < 2^h) (hj : j < b) :
    (blow h b x).testBit (b*i+j) = x.testBit i := by
  apply fill_bit _ hi hj
  intro i hi j hj
  rw [spread_bit x (by omega) hi hj]
  by_cases h : j = 0
  · simp [h]
  simp [h,show ¬j < 1 by omega]

theorem grid_bit {h n m i j : ℕ} {x y : ℕ} (hn : n ≤ 2^h) (hi : i < n) (hj : j < m) :
    (grid h n m x y).testBit (m*i+j) = (x.testBit i && y.testBit j) := by
  change ((blow h m x) &&& _).testBit _ = _
  rw [Nat.testBit_and,blow_bit x (lt_of_lt_of_le hi hn) hj,many_bit y hi hj]

end

noncomputable section

def tr (p : ℕ) : Trace := ⟨use p,fun i => (marks p).testBit i = true⟩

theorem entails_bit {a b i : ℕ} (h : entails a b) (g : a.testBit i) : b.testBit i := by
  have h' : a &&& b = a := Nat.eq_of_beq_eq_true h
  have := congrArg (fun n : ℕ => n.testBit i) h'
  simpa [g] using this

theorem atom_ok {p : ℕ} (h : atomic p) : Tip (tr p) := by
  simp only [atomic,Bool.and_eq_true,Bool.or_eq_true,Nat.beq_eq] at h
  refine ⟨by simpa only [tr,or_assoc] using h.1,?_,?_⟩
  · change (marks p).testBit 0 = true
    rw [h.2]; simp [singleton]
  change (marks p).testBit (use p) = true
  rw [h.2]; change (1 ||| pow (use p)).testBit _ = true
  simp [pow_eq,Nat.testBit_two_pow_self]

theorem final_ok {p q : ℕ} (h : finalOK p q) : Fit (tr p) (tr q) := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨Nat.eq_of_beq_eq_true a,?_⟩
  intro i f g
  change (marks p).testBit i = true at f
  change (marks q).testBit i = true at g
  have k := entails_bit (i := i) b (by
    change ((marks p) &&& marks q).testBit i = true
    simp [f,g])
  change (1 ||| pow (use p)).testBit i = true at k
  simp only [Nat.testBit_or,bit_one,pow_eq,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_iff] at k
  exact k.imp id Eq.symm

theorem insertBit (m r x : ℕ) {a b t : ℕ} (ha : a < r) (hb : b < 2^m) (ht : t < 2) :
    (insertFlag m r x).testBit ((r+r)*b+(a+r*t)) = x.testBit (r*b+a) := by
  let z := spread m r (r+r) x
  have eq : z.testBit ((r+r)*b+a) = x.testBit (r*b+a) := by
    unfold z; rw [spread_bit x (by omega) hb (by omega),decide_eq_true ha,Bool.true_and]
  have no {c : ℕ} (hc : c < 2^m) : z.testBit ((r+r)*c+(a+r)) = false := by
    unfold z; rw [spread_bit x (by omega) hc (by omega)]
    simp
  change (z ||| (z <<< r)).testBit _ = _
  rw [Nat.testBit_or,Nat.testBit_shiftLeft]
  rcases (by omega : t = 0 ∨ t = 1) with rfl|rfl
  · rw [Nat.mul_zero,add_zero,eq]
    cases b with
    | zero => simp [ha]
    | succ c =>
      rw [show (r+r)*(c+1)+a-r=(r+r)*c+(a+r) by rw [Nat.mul_succ]; omega,no (by omega)]
      simp
  rw [Nat.mul_one,no hb,show (r+r)*b+(a+r)-r=(r+r)*b+a by omega,eq]
  simp [show (r+r)*b+(a+r) ≥ r by omega]

def cart (n m p q t : ℕ) :=
  grid m (pow m) (pow n) (Nat.shiftRight (marks q) (Nat.shiftLeft t m))
    (Nat.shiftRight (marks p) (Nat.shiftLeft t n))

def compatible (n m p q r t : ℕ) :=
  let x := use p
  let y := use q
  Nat.beq (Nat.shiftRight x n) (low 1 y) &&
    Nat.beq (use r) (Nat.add (low n x) (Nat.shiftLeft (Nat.shiftRight y 1) n)) &&
    entails (Nat.lor (cart n m p t 0) (cart n m p t 1)) (marks r) &&
    Nat.beq (Nat.land (cart n m p t 1) 1) 0

end

noncomputable section

theorem both_ok {m p q r : ℕ} (h : both m p q r) :
    Link 1 2 m (tr p) (tr q) (tr r) := by
  simp only [both,Bool.and_eq_true,Nat.beq_eq,and_assoc,pow_eq] at h
  obtain ⟨g,hc,sub,dark⟩ := h
  constructor
  · intro a ha b _ t _ u hu l y
    change _ = use p at l
    change _ = use q at y
    change (use p) >>> 1 = low 2 (use q) at g
    change use r = low 1 (use p) + ((use q >>> 2) <<< 1) at hc
    rw [Nat.shiftRight_eq_div_pow,low_eq,← l,← y,Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt ha,zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hu] at g
    refine ⟨g,?_⟩
    change _ = use r
    rw [hc,low_eq,← l,← y,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha,
      Nat.shiftRight_eq_div_pow,Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt hu,zero_add,Nat.shiftLeft_eq,mul_comm b]
  intro a ha b hb t ht x y
  change a < 2 at ha
  let z := many 8 (2^m) (marks p) &&& blow (m+2) 2 (marks q)
  change (marks p).testBit (a+2*t) = true at x
  change (marks q).testBit (t+4*b) = true at y
  have hz : z.testBit (8*b+(a+2*t)) := by
    unfold z
    rw [Nat.testBit_and,many_bit _ hb (by omega),show 8*b+(a+2*t)=2*(t+4*b)+a by omega,
      blow_bit _ (by rw [pow_add]; omega : t+4*b < 2^(m+2)) ha,x,y]; rfl
  constructor
  · have hh := entails_bit sub hz
    rw [show 8*b+(a+2*t)=(2+2)*(2*b+t/2)+(a+2*(t%2)) by omega,
      insertBit (m+1) 2 _ (b := 2*b+t/2) (t := t%2) ha (by rw [pow_succ]; omega) (by omega),
      show 2*(2*b+t/2)+a=(2+2)*b+(a+2*(t/2)) by omega,
      insertBit m 2 _ (t := t/2) ha hb (by omega),add_comm (2*b)] at hh
    exact hh
  intro hw
  rcases (by omega : a = 0 ∧ b = 0) with ⟨rfl,rfl⟩
  by_contra bad
  have hit : (84:ℕ).testBit (8*0+(0+2*t)) := by
    rcases (by omega : t = 1 ∨ t = 2 ∨ t = 3) with rfl|rfl|rfl <;> decide
  change z &&& 84 = 0 at dark
  have f := congrArg (fun v : ℕ => v.testBit (8*0+(0+2*t))) dark
  simp only [Nat.testBit_and,hz,hit,Bool.true_and,Nat.zero_testBit] at f
  contradiction

end

noncomputable section

theorem stagger_bit (m x y : ℕ) {a t : ℕ} (ha : a < 2^m) (ht : t < 2) :
    (stagger m x y).testBit (2*a+t) =
      if t=0 then x.testBit a else y.testBit a := by
  change ((spread m 1 2 x) ||| (spread m 1 2 y <<< 1)).testBit _ = _
  rw [Nat.testBit_or,Nat.testBit_shiftLeft,spread_bit _ (by decide) ha ht]
  rcases (by omega : t = 0 ∨ t = 1) with rfl|rfl
  · cases a with
    | zero => simp
    | succ a =>
      rw [show 2*(a+1)+0-1=2*a+1 by omega,
        spread_bit _ (by decide) (by omega : a < 2^m) (by decide)]
      simp
  rw [show 2*a+1-1=2*a+0 by omega,spread_bit _ (by decide) ha (by decide)]
  simp

theorem front_eq (m p : ℕ) :
    front m p = p / 2^m + 2 * (p % 2^m) := by
  change (p >>> m) + (low m p <<< 1) = _
  rw [Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,low_eq,pow_one,mul_comm _ 2]

theorem turn_eq {m p q : ℕ} (h : turning m p q) :
    use p < 2^(m+1) ∧ use q = front m (use p) ∧
    ∀ a < 2^m, ∀ t < 2, (marks q).testBit (2*a+t) = (marks p).testBit (a+2^m*t) := by
  simp only [turning,Bool.and_eq_true,and_assoc,Nat.ble_eq,Nat.beq_eq,pow_eq] at h
  refine ⟨h.1,h.2.1,?_⟩
  intro a ha t ht
  rw [h.2.2,stagger_bit m _ _ ha ht]
  rcases (by omega : t = 0 ∨ t = 1) with rfl|rfl
  · simp
  change (if (1:ℕ) = 0 then _ else (marks p >>> 2^m).testBit a) = _
  simp [add_comm]

theorem turn_front {m p q : ℕ} (h : turning m p q) :
    Spin (m+1) m (tr p) (tr q) := by
  obtain ⟨_,u,k⟩ := turn_eq h
  refine ⟨by omega,?_,?_⟩
  · simp only [tr,u,front_eq,Nat.add_sub_cancel_left,pow_one]
  intro y hy
  change (marks p).testBit y = true → (marks q).testBit _ = true
  have ht : y/2^m < 2 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), mul_comm]
    simpa [pow_succ] using hy
  rw [Nat.add_sub_cancel_left,pow_one,add_comm,
    k _ (Nat.mod_lt y (by positivity)) _ ht,Nat.mod_add_div]
  exact id

theorem turn_back {m p q : ℕ} (h : turning m p q) (hm : 0 < m) :
    Spin (m+1) 1 (tr q) (tr p) := by
  obtain ⟨hu,u,k⟩ := turn_eq h
  refine ⟨by omega,?_,?_⟩
  · have ht : use p / 2^m < 2 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), mul_comm]
      simpa [pow_succ] using hu
    simp only [tr,u,front_eq,pow_one,Nat.add_sub_cancel,Nat.add_mul_mod_self_left,
      Nat.add_mul_div_left _ _ (by decide : 0 < 2),Nat.div_eq_of_lt ht,zero_add,
      Nat.mod_eq_of_lt ht,Nat.mod_add_div]
  intro y hy
  have ha : y/2 < 2^m := by
    rw [Nat.div_lt_iff_lt_mul (by decide)]
    simpa [pow_succ] using hy
  change (marks q).testBit y = true → (marks p).testBit _ = true
  rw [pow_one,Nat.add_sub_cancel]
  have g := k _ ha _ (Nat.mod_lt y (by decide))
  rw [Nat.div_add_mod] at g
  exact fun z => g.symm.trans z

end

noncomputable section

theorem compat_ok {n m p q r v : ℕ} (t0 : turning m v q) (h : compatible n m p q r v) :
    Link n 1 m (tr p) (tr q) (tr r) := by
  simp only [compatible,Bool.and_eq_true,Nat.beq_eq,and_assoc] at h
  obtain ⟨g,hc,sub,dark⟩ := h
  constructor
  · intro a ha b _ t _ u hu l y
    change _ = use p at l
    change _ = use q at y
    change (use p) >>> n = low 1 (use q) at g
    change use r = low n (use p) + ((use q >>> 1) <<< n) at hc
    rw [Nat.shiftRight_eq_div_pow,low_eq,← l,← y,Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt ha,zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hu] at g
    refine ⟨g,?_⟩
    change _ = use r
    rw [hc,low_eq,← l,← y,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha,
      Nat.shiftRight_eq_div_pow,Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt hu,zero_add,Nat.shiftLeft_eq,mul_comm b]
  intro a ha b hb t ht x y
  change (marks p).testBit (a+2^n*t) = true at x
  change (marks q).testBit (t+2^1*b) = true at y
  rw [add_comm,pow_one,(turn_eq t0).2.2 b hb t ht] at y
  have z : (cart n m p v t).testBit (2^n*b+a) := by
    change (grid m (pow m) (pow n) (marks v >>> (t <<< m)) (marks p >>> (t <<< n))).testBit _ = true
    rw [pow_eq,pow_eq,grid_bit le_rfl hb ha,Nat.testBit_shiftRight,Nat.testBit_shiftRight,
      Nat.shiftLeft_eq,Nat.shiftLeft_eq,add_comm (_ * _) b,add_comm (_ * _) a,mul_comm t,mul_comm t,y,x]
    rfl
  constructor
  · change (marks r).testBit (a+2^n*b) = true
    rw [add_comm]
    apply entails_bit sub
    change (cart n m p v 0 ||| cart n m p v 1).testBit _ = true
    rw [Nat.testBit_or,Bool.or_eq_true]
    rcases (by omega : t=0 ∨ t=1) with rfl|rfl
    · exact .inl z
    exact .inr z
  intro hw
  by_contra bad
  rw [add_comm,hw,show t=1 by omega] at z
  change cart n m p v 1 &&& 1 = 0 at dark
  have f := congrArg (fun u : ℕ => u.testBit 0) dark
  change (cart n m p v 1 &&& 1).testBit 0 = Nat.testBit 0 0 at f
  rw [Nat.testBit_and,z,Nat.zero_testBit] at f
  cases f

end

noncomputable section

theorem rot_lt {n s y : ℕ} (hs : s < n) (hy : y < 2^n) : rot n s y < 2^n := by
  have he : 2^n = 2^(n-s) * 2^s := by rw [← pow_add,Nat.sub_add_cancel hs.le]
  have ha : y / 2^s < 2^(n-s) := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rwa [← he])
  have hb := Nat.mod_lt y (by positivity : 0 < 2^s)
  unfold rot
  rw [he]
  apply lt_of_lt_of_le _ (Nat.mul_le_mul_left (2^(n-s)) hb : 2^(n-s)*(y%2^s+1) ≤ 2^(n-s)*2^s)
  rw [Nat.mul_succ,add_comm]
  omega

theorem rot_step {n s : ℕ} (h : s+1 < n) (y : ℕ) : rot n 1 (rot n s y) = rot n (s+1) y := by
  have e : 2^(n-s) = 2 * 2^(n-(s+1)) := by
    rw [← pow_succ',show n-(s+1)+1=n-s by omega]
  have f : 2^(n-1) = 2^(n-(s+1)) * 2^s := by rw [← pow_add,show n-(s+1)+s=n-1 by omega]
  unfold rot
  rw [pow_one,e,f,mul_assoc 2,Nat.add_mul_div_left _ _ (by decide),
    Nat.add_mul_mod_self_left,Nat.div_div_eq_div_mul,pow_succ,Nat.mod_mul]
  ring

theorem stay (n : ℕ) (hn : 0 < n) (p : Trace) : Spin n 0 p p := by
  exact ⟨hn,by simp [Nat.mod_one],by simp [Nat.mod_one]⟩

theorem next {n s : ℕ} {p q r : Trace} (h : s+1 < n)
    (f : Spin n s p q) (g : Spin n 1 q r) : Spin n (s+1) p r := by
  refine ⟨h,?_,?_⟩
  · change rot n (s+1) p.use = _
    rw [← rot_step h]
    have hp : rot n s p.use = q.use := f.2.1
    rw [hp]; exact g.2.1
  intro y hy hz
  change r.pass (rot n (s+1) y)
  rw [← rot_step h]
  exact g.2.2 _ (rot_lt f.1 hy) (f.2.2 _ hy hz)

end

noncomputable section
/- The names of states are the noncrossing partial matchings ordered
by their ternary words (idle, opening, closing). These compact lookup
tables are used only for suggesting transitions. The proofs of soundness
check the traces themselves. -/

end

noncomputable section

@[simp] theorem ap {α : Type} (f : ℕ → α) (x : ℕ) : app f x = f x := by cases x <;> rfl

theorem allOK {n i : ℕ} {f : ℕ → Bool} (h : every n f) (hi : i < n) : f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (bif f n then every n f else false) = true at h
    by_cases g : f n
    · rw [g] at h
      rcases Nat.eq_or_lt_of_le (by omega : i ≤ n) with rfl|lt
      · exact g
      exact ih h lt
    simp [g] at h

theorem redOK {n j : ℕ} {f : ℕ → ℕ} :
    (red n f).testBit j ↔ ∃ i < n, (f i).testBit j := by
  induction n with
  | zero => change Nat.testBit 0 j = true ↔ _; simp
  | succ n ih =>
    change (red n f ||| f n).testBit j = true ↔ _
    rw [Nat.testBit_or,Bool.or_eq_true,ih]
    exact ⟨fun h => h.elim (fun ⟨i,z,t⟩ => ⟨i,by omega,t⟩) (fun f => ⟨n,by omega,f⟩),
      fun ⟨i,u,v⟩ => by
        rcases Nat.eq_or_lt_of_le (by omega : i ≤ n) with rfl|lt
        · exact .inr v
        exact .inl ⟨i,lt,v⟩⟩

theorem getbit (x i : ℕ) {j b : ℕ} (h : j < b) :
    (get b x i).testBit j = x.testBit (b*i+j) := by
  change (low b (x >>> (b*i))).testBit j = _
  simp [low_eq,h,add_comm]

theorem lowbit (x : ℕ) {j b : ℕ} (h : j < b) :
    (low b x).testBit j = x.testBit j := by simp [low_eq,h]

theorem ltbit {x n : ℕ} (h : ∀ i ≥ n, x.testBit i = false) : x < 2^n := by
  by_contra! k
  obtain ⟨i,u,v⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow k
  simp [h i u] at v

theorem upperzero {x n i : ℕ} (h : x < 2^n) (w : n ≤ i) : x.testBit i = false :=
  Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by decide) w))

end

noncomputable section

theorem bit_add_one {x a : ℕ} (h : x.testBit a = false) (j : ℕ) :
    (x+2^a).testBit j = (x.testBit j || decide (a=j)) := by
  induction a generalizing x j with
  | zero =>
    have m := Nat.mod_two_eq_zero_iff_testBit_zero.mpr h
    cases j with
    | zero => simp [h,show (x+1)%2=1 by omega]
    | succ j =>
      rw [pow_zero,Nat.testBit_succ,Nat.testBit_succ,show (x+1)/2=x/2 by omega]
      simp
  | succ a ih =>
    rw [Nat.testBit_succ] at h
    cases j with
    | zero =>
      rw [pow_succ',Nat.testBit_zero,Nat.testBit_zero,Nat.add_mul_mod_self_left]
      simp
    | succ j =>
      rw [Nat.testBit_succ,Nat.testBit_succ,pow_succ',Nat.add_mul_div_left _ _ (by decide),ih h]
      simp

theorem set_bit_lt {x a n : ℕ} (h : x.testBit a = false) (hx : x < 2^n) (ha : a < n) :
    x + 2^a < 2^n := by
  apply ltbit
  intro i hi
  rw [bit_add_one h,upperzero hx hi,decide_eq_false (by omega)]; rfl

theorem tile_bit (d x h j : ℕ) :
    (tile d x h).testBit j = (decide (j < d*2^h) && x.testBit (j%d)) := by
  induction h generalizing j with
  | zero =>
    change (low d x).testBit j = _
    by_cases a : j < d
    · simp [low_eq,a,Nat.mod_eq_of_lt a]
    simp [low_eq,a]
  | succ h ih =>
    change (tile d x h ||| tile d x h <<< (d <<< h)).testBit j = _
    rw [Nat.testBit_or,Nat.shiftLeft_eq d h,Nat.testBit_shiftLeft,ih,ih,pow_succ,← mul_assoc]
    by_cases a : j < d*2^h
    · simp [a,show ¬ j ≥ d*2^h by omega,show j < d*2^h*2 by omega]
    have e : (j-d*2^h)%d=j%d := by
      conv => rhs; rw [← Nat.sub_add_cancel (le_of_not_gt a)]
      rw [Nat.add_mul_mod_self_left]
    simp [a,show j ≥ d*2^h by omega,e,show j-d*2^h < d*2^h ↔ j < d*2^h*2 by omega]

theorem rail_bit {n h i : ℕ} (hh : h < n) (hi : i < 2^n) :
    (rail n h).testBit i = !i.testBit h := by
  unfold rail
  simp only [pow_eq,show n.sub h.succ = n-(h+1) from rfl]
  have lo := Nat.mod_lt i (by positivity : 0 < 2^(h+1))
  have sum : 2^(h+1) * 2^(n-(h+1)) = 2^n := by
    rw [← pow_add,Nat.add_sub_of_le hh]
  rw [tile_bit,sum,decide_eq_true hi,Bool.true_and,mask_eq,Nat.testBit_two_pow_sub_one]
  have b := Nat.testBit_two_pow_mul_add (i/2^(h+1)) lo h
  rw [Nat.div_add_mod,if_pos (by omega)] at b
  rw [b,Nat.testBit_eq_decide_div_mod_eq]
  have lo' := lo
  rw [pow_succ] at lo'
  have hlt : i%2^(h+1)/2^h < 2 :=
    (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rw [mul_comm]; exact lo')
  rw [Nat.mod_eq_of_lt hlt]
  by_cases good : i%2^(h+1)<2^h
  · simp [good,Nat.div_eq_of_lt good]
  have hm : 1 ≤ i%2^(h+1)/2^h := (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa using le_of_not_gt good)
  simp [good,show i%2^(h+1)/2^h = 1 by omega]

theorem cm_bit {n a b i : ℕ} (ha : a < b) (hb : b < n) (hi : i < 2^n) :
    (crossMask n a b).testBit i = (i.testBit a && !i.testBit b) := by
  unfold crossMask stripeAt
  simp only [ap]
  change (rail n b &&& (rail n a ^^^ mask (pow n))).testBit i = _
  rw [Nat.testBit_and,Nat.testBit_xor,rail_bit hb hi,rail_bit (ha.trans hb) hi,mask_eq,pow_eq,
    Nat.testBit_two_pow_sub_one,decide_eq_true hi]
  cases i.testBit a <;> cases i.testBit b <;> rfl

theorem exchange {n a b i : ℕ} (ha : a ≠ b) (hb : b < n) (hi : i < 2^n)
    (h : i.testBit a = true) (g : i.testBit b = false) :
    let j := i + 2^b - 2^a
    j < 2^n ∧ j.testBit a = false ∧ j.testBit b = true ∧
      ∀ l, l ≠ a → l ≠ b → j.testBit l = i.testBit l := by
  have k := Nat.ge_two_pow_of_testBit h
  let u := i-2^a
  have eq : i = u + 2^a := by unfold u; omega
  have f : u.testBit a = false := by
    rw [eq,add_comm,Nat.testBit_two_pow_add_eq] at h
    simpa using h
  have nb : u.testBit b = false := by
    rw [eq,bit_add_one f] at g
    simpa [ha] using g
  have step : i + 2^b - 2^a = u + 2^b := by rw [add_comm,Nat.add_sub_assoc k,add_comm]
  dsimp only
  rw [step]
  refine ⟨set_bit_lt nb ((Nat.sub_le ..).trans_lt hi) hb,by simp [bit_add_one nb,f,Ne.symm ha],by simp [bit_add_one nb],?_⟩
  intro x xa xb
  rw [bit_add_one nb,eq,bit_add_one f]
  simp [Ne.symm xa,Ne.symm xb]

end

noncomputable section

theorem debt {n a b i : ℕ} (ha : a < b) (hb : b < n) (hi : i < 2^n) :
    let g := 2^b-2^a
    (decide (i ≥ g) && (crossMask n a b).testBit (i-g)) =
      (!i.testBit a && i.testBit b) := by
  dsimp only
  rw [Bool.eq_iff_iff,Bool.and_eq_true,decide_eq_true_iff,
    cm_bit ha hb (lt_of_le_of_lt (Nat.sub_le ..) hi),Bool.and_eq_true,
    Bool.and_eq_true]
  have not_b (x : Bool) : (!x) = true ↔ x = false := by cases x <;> simp
  rw [not_b,not_b]
  constructor
  · rintro ⟨l,p,q⟩
    obtain ⟨_,u,v,_⟩ := exchange ha.ne hb (lt_of_le_of_lt (Nat.sub_le ..) hi) p q
    have w := Nat.pow_le_pow_right (by decide : 0 < 2) ha.le
    rw [show i-(2^b-2^a)+2^b-2^a=i by omega] at u v
    exact ⟨u,v⟩
  rintro ⟨p,q⟩
  have w := Nat.pow_le_pow_right (by decide : 0 < 2) ha.le
  have z := Nat.ge_two_pow_of_testBit q
  obtain ⟨_,u,v,_⟩ := exchange ha.ne' (ha.trans hb) hi q p
  rw [show i+2^a-2^b = i-(2^b-2^a) by omega] at u v
  exact ⟨(Nat.sub_le (2^b) (2^a)).trans z,v,u⟩

theorem swap_bit {n a b i : ℕ} (ha : a < b) (hb : b < n) (hi : i < 2^n) (x : ℕ) :
    ∃ j < 2^n, (swapper n a b x).testBit i = x.testBit j ∧
      ∀ l, j.testBit l = i.testBit (if l=a then b else if l=b then a else l) := by
  let g := 2^b-2^a
  let d := crossMask n a b &&& (x ^^^ (x >>> g))
  have e : (swapper n a b x).testBit i =
      (x.testBit i ^^ (((i.testBit a && !i.testBit b) &&
        (x.testBit i ^^ x.testBit (i+g))) || ((!i.testBit a && i.testBit b) &&
        (x.testBit (i-g) ^^ x.testBit (i-g+g))))) := by
    unfold swapper
    rw [pow_eq,pow_eq]
    change (x ^^^ (d ||| (d <<< g))).testBit i = _
    simp only [d,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftLeft,
      Nat.testBit_shiftRight,cm_bit ha hb hi]
    rw [← Bool.and_assoc (decide (i ≥ g)),debt ha hb hi,add_comm g i,add_comm g (i-g)]
  rw [e]
  have hh := Nat.pow_le_pow_right (by decide : 0 < 2) ha.le
  by_cases he : i.testBit a = i.testBit b
  · refine ⟨i,hi,?_,fun l => ?_⟩
    · rw [he]; cases i.testBit b <;> simp
    split_ifs <;> grind
  have alt : (i.testBit a ∧ i.testBit b = false) ∨
      (i.testBit b ∧ i.testBit a = false) := by
    revert he
    cases i.testBit a <;> cases i.testBit b <;> simp
  rcases alt with ⟨p,q⟩|⟨p,q⟩
  · obtain ⟨w,u,v,t⟩ := exchange ha.ne hb hi p q
    rw [show i+2^b-2^a=i+g by unfold g; omega] at w u v t
    refine ⟨_,w,?_,fun l => ?_⟩
    · simp [p,q]
    split_ifs <;> grind
  obtain ⟨w,u,v,t⟩ := exchange ha.ne' (ha.trans hb) hi p q
  have z := Nat.ge_two_pow_of_testBit p
  rw [show i+2^a-2^b=i-g by unfold g; omega] at w u v t
  refine ⟨_,w,?_,fun l => ?_⟩
  · rw [Nat.sub_add_cancel (show g ≤ i from (Nat.sub_le ..).trans z)]
    simp [p,q]
    cases x.testBit i <;> cases x.testBit (i-g) <;> rfl
  split_ifs <;> grind

end

noncomputable section

theorem reverse_bit {n k h i : ℕ} (bound : k+h ≤ n) (hi : i < 2^n) (x : ℕ) :
    ∃ j < 2^n, (reverser n k h x).testBit i = x.testBit j ∧
      ∀ l, j.testBit l = i.testBit (if k ≤ l ∧ l < k+h then k+(h-1-(l-k)) else l) := by
  let g := Nat.rec (motive := fun _ => ℕ) x
    (fun t y => swapper n (Nat.add k t) (Nat.add k (Nat.sub h (Nat.succ t))) y)
  have aux (m : ℕ) (hm : 2*m ≤ h) (i : ℕ) (w : i < 2^n) :
      ∃ j < 2^n, (g m).testBit i = x.testBit j ∧
        ∀ l, j.testBit l = i.testBit
          (if (k ≤ l ∧ l < k+m) ∨ (k+h-m ≤ l ∧ l < k+h) then k+(h-1-(l-k)) else l) := by
    induction m generalizing i with
    | zero =>
      refine ⟨i,w,rfl,fun l => ?_⟩
      split_ifs <;> first | rfl | omega
    | succ m ih =>
      have ab : k+m < k+(h-(m+1)) := by omega
      obtain ⟨t,ht,pt,st⟩ := swap_bit ab (by omega : k+(h-(m+1)) < n) w (g m)
      obtain ⟨j,hj,pj,sj⟩ := ih (by omega) _ ht
      refine ⟨j,hj,pt.trans pj,fun l => ?_⟩
      rw [sj,st]
      congr 1
      split_ifs <;> omega
  unfold reverser
  rw [show Nat.shiftRight h 1 = h/2 by change (h >>> 1) = _; rw [Nat.shiftRight_eq_div_pow,pow_one]]
  obtain ⟨j,hj,pj,sj⟩ := aux (h/2) (by omega) _ hi
  refine ⟨j,hj,pj,fun l => ?_⟩
  rw [sj]
  congr 1
  split_ifs <;> omega

theorem trans_bit {a b i j : ℕ} (hi : i < 2^a) (hj : j < 2^b) (x : ℕ) :
    Nat.testBit (trans a b x) (2^b*i+j) = x.testBit (2^a*j+i) := by
  have hb : 2^b*i+j < 2^(a+b) := by
    rw [add_comm a b,pow_add]
    exact lt_of_lt_of_le (by rw [Nat.mul_succ]; omega) (Nat.mul_le_mul_left (2^b) hi)
  obtain ⟨p,hp,h₁,f⟩ := reverse_bit (k := 0) (h := a+b) (by omega) hb
    (reverser (a+b) a b (reverser (a+b) 0 a x))
  obtain ⟨q,hq,h₂,g⟩ := reverse_bit (k := a) (h := b) (by omega) hp (reverser (a+b) 0 a x)
  obtain ⟨r,hr,h₃,v⟩ := reverse_bit (k := 0) (h := a) (by omega) hq x
  have eq : r = 2^a*j+i := by
    apply Nat.eq_of_testBit_eq
    intro l
    by_cases bd : a+b ≤ l
    · rw [upperzero hr bd,Nat.testBit_two_pow_mul_add _ hi,if_neg (by omega),upperzero hj (by omega)]
    rw [v,g,f,Nat.testBit_two_pow_mul_add _ hi,Nat.testBit_two_pow_mul_add _ hj]
    split_ifs <;> first | omega | (congr 1; omega)
  exact h₁.trans (h₂.trans (h₃.trans (by rw [eq])))

end

noncomputable section

theorem reflect_lt (n x : ℕ) : reflect n x < 2^n := by
  induction n generalizing x with
  | zero => exact Nat.zero_lt_succ _
  | succ n ih =>
    rw [reflect_step,pow_succ]
    have := ih (x/2)
    rcases Nat.mod_two_eq_zero_or_one x with h|h <;> rw [h] <;> simp only [mul_one,mul_zero] <;> omega

theorem reflect_bit {j n : ℕ} (hj : j < n) (x : ℕ) :
    (reflect n x).testBit j = x.testBit (n-1-j) := by
  induction n generalizing x with
  | zero => omega
  | succ n ih =>
    rw [reflect_step,add_comm,Nat.testBit_two_pow_mul_add _ (reflect_lt ..)]
    by_cases h : j < n
    · rw [if_pos h,ih h,Nat.testBit_div_two,show n-1-j+1 = n+1-1-j by omega]
    rw [if_neg h,show n+1-1-j = 0 by omega,show j-n = 0 by omega]
    simp

theorem reverse_all {n i : ℕ} (hi : i < 2^n) (x : ℕ) :
    (reverser n 0 n x).testBit i = x.testBit (reflect n i) := by
  obtain ⟨j,hj,g,t⟩ := reverse_bit (n := n) (k := 0) (h := n) (by omega) hi x
  rw [g]
  congr 1
  apply Nat.eq_of_testBit_eq
  intro a
  by_cases h : a < n
  · simp [t,h,reflect_bit h]
  rw [upperzero hj (by omega),upperzero (reflect_lt ..) (by omega)]

theorem reflect_inv {n i : ℕ} (hi : i < 2^n) : reflect n (reflect n i) = i := by
  apply Nat.eq_of_testBit_eq
  intro a
  by_cases h : a < n
  · rw [reflect_bit h,reflect_bit (by omega : n-1-a < n)]
    congr 1
    omega
  rw [upperzero (reflect_lt ..) (by omega),upperzero hi (by omega)]

theorem mirror_ok {n p q : ℕ} (h : mirrors n p q) : Mirror n (tr p) (tr q) := by
  simp only [mirrors,Bool.and_eq_true,Nat.beq_eq] at h
  refine ⟨h.1,?_⟩
  intro y hy k
  change (marks q).testBit (reflect n y) = true
  rw [← h.2,reverse_all (reflect_lt ..),reflect_inv hy]
  exact k

end

noncomputable section

theorem box_step (f : ℕ → ℕ) (n m h j : ℕ) :
    box f n m (h+1) j =
      2^(m*2^h)*box f n m h (j+2^h) + box f n m h j := by
  change box f n m h j + (box f n m h (j+pow h) <<< (m <<< h)) = _
  rw [pow_eq,Nat.shiftLeft_eq,Nat.shiftLeft_eq,mul_comm (box ..),add_comm]

theorem box_lt (f : ℕ → ℕ) (n m h j : ℕ) : box f n m h j < 2^(m*2^h) := by
  induction h generalizing j with
  | zero =>
    change (bif Nat.ble n j then 0 else low m (app f j)) < _
    cases Nat.ble n j <;> simp [low_eq,Nat.mod_lt _ (by positivity : 0 < 2^m)]
  | succ h ih =>
    rw [box_step,pow_succ,mul_two,mul_add,pow_add]
    exact lt_of_lt_of_le (by rw [Nat.mul_succ]; have := ih j; omega)
      (Nat.mul_le_mul_left _ (ih (j+2^h)))

theorem box_bit {n m h i j k : ℕ} (f : ℕ → ℕ) (hi : i < 2^h) (hj : j < m) (hk : k+i < n) :
    (box f n m h k).testBit (m*i+j) = (f (k+i)).testBit j := by
  induction h generalizing i k with
  | zero =>
    have : i = 0 := by simpa using hi
    subst i
    change (bif Nat.ble n k then 0 else low m (app f k)).testBit _ = _
    rw [show Nat.ble n k = false from Bool.eq_false_iff.mpr (fun g => by rw [Nat.ble_eq] at g; omega),cond_false,ap]
    simpa using lowbit (f k) hj
  | succ h ih =>
    rw [box_step,Nat.testBit_two_pow_mul_add _ (box_lt ..)]
    rw [pow_succ] at hi
    by_cases g : i < 2^h
    · have u := Nat.mul_le_mul_left m g
      rw [Nat.mul_succ] at u
      rw [if_pos (by omega),ih g hk]
    have u := Nat.mul_le_mul_left m (le_of_not_gt g)
    rw [if_neg (by omega),show m*i+j-m*2^h=m*(i-2^h)+j by rw [Nat.mul_sub]; omega,
      ih (by omega) (by omega),show k+2^h+(i-2^h) = k+i by omega]

theorem halve_bit {h w l i j : ℕ} (x : ℕ) (hl : l ≤ h) (hi : i < 2^l) (hj : j < w*2^(h-l)) :
    (halve h w x l i).testBit j = x.testBit (w*2^(h-l)*i+j) := by
  induction l generalizing i j with
  | zero =>
    have : i = 0 := by simpa using hi
    subst i
    rw [Nat.mul_zero,zero_add]
    rfl
  | succ l ih =>
    let t := w*2^(h-(l+1))
    have ht : w*2^(h-l) = 2*t := by
      rw [show h-l=h-(l+1)+1 by omega,pow_succ,← mul_assoc,mul_comm _ 2]
    have hi' : i/2 < 2^l := by rw [pow_succ] at hi; omega
    let g := halve h w x l
    let k := w <<< (h-(l+1))
    change (bif Nat.beq (i%2) 0 then low k (app g (i >>> 1)) else
      app g (i >>> 1) >>> k).testBit j = x.testBit (t*i+j)
    rw [ap,Nat.shiftRight_eq_div_pow,pow_one,show k = t from Nat.shiftLeft_eq ..]
    change j < t at hj
    rcases Nat.mod_two_eq_zero_or_one i with a|a
    · rw [a,show Nat.beq 0 0 = true by rfl,cond_true,lowbit _ hj,
        ih (by omega) hi' (by omega : j < w*2^(h-l)),ht,mul_comm 2,mul_assoc,show 2*(i/2)=i by omega]
    rw [a,show Nat.beq 1 0 = false by rfl,cond_false,Nat.testBit_shiftRight,
      ih (by omega) hi' (by omega : t+j < w*2^(h-l)),ht]
    congr 1
    conv => rhs; rw [show i = 2*(i/2)+1 by omega]
    ring

theorem enough_bound {n : ℕ} (g : enough n) : n ≤ 2^(logb n) := by
  simpa [enough,pow_eq] using g

theorem rows_bit {n w i : ℕ} {v : Vec} (g : enough n) (h : enough v.n)
    (hi : i < v.n) (hw : w < n) :
    (rows n v i).testBit w = (v.f w).testBit i := by
  have u := hi.trans_le (enough_bound h)
  have t := hw.trans_le (enough_bound g)
  unfold rows
  simp only [pow_eq]
  rw [halve_bit _ le_rfl u (by simpa using t),Nat.sub_self,pow_zero,mul_one,
    trans_bit u t,box_bit _ t u (by simpa using hw),zero_add]

end

noncomputable section

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 150000 in
theorem pinsChecked : pinTest := by
  decide +kernel

theorem ht (n : ℕ) : n ≤ 2^(height n) := by
  unfold height
  by_cases g : enough n
  · rw [g,cond_true]; exact enough_bound g
  rw [Bool.eq_false_iff.mpr g,cond_false]
  exact (Nat.lt_two_pow_self).le

abbrev Row := ℕ → Bool
def row (v : Vec) (i : ℕ) : Row := fun w => (v.f w).testBit i
def HasRow (v : Vec) (p : Row) := ∃ i < v.n, row v i = p

theorem empty_refute {v : Vec} {p : Row} (g : HasRow v p) : v.n ≠ 0 :=
  fun e => by obtain ⟨i,h,_⟩ := g; omega

@[simp] theorem no_row {p : Row} : ¬ HasRow empty p := fun g => empty_refute g rfl

theorem in_add {a b : Vec} {p : Row} :
    HasRow (addVec a b) p ↔ HasRow a p ∨ HasRow b p := by
  unfold addVec
  by_cases ha : a.n = 0
  · simp [ha,show ¬ HasRow a p from fun h => empty_refute h ha]
  have na : Nat.beq a.n 0 = false := Bool.eq_false_iff.mpr (fun g => ha (Nat.eq_of_beq_eq_true g))
  by_cases hb : b.n = 0
  · simp [na,hb,show ¬ HasRow b p from fun h => empty_refute h hb]
  rw [na,show Nat.beq b.n 0 = false from Bool.eq_false_iff.mpr (fun g => hb (Nat.eq_of_beq_eq_true g)),
    cond_false,cond_false]
  let c : Vec := ⟨a.n+b.n,fun w => low a.n (a.f w) ||| (b.f w <<< a.n)⟩
  change HasRow c p ↔ _
  have u (i : ℕ) (h : i < a.n) : row c i = row a i := by
    funext w
    simp [row,c,lowbit _ h,show ¬ i ≥ a.n by omega]
  have v (j : ℕ) : row c (a.n+j) = row b j := by
    funext w
    simp [row,c,low_eq]
  constructor
  · rintro ⟨i,hi,rfl⟩
    change i < a.n+b.n at hi
    by_cases h : i < a.n
    · exact .inl ⟨i,h,(u i h).symm⟩
    exact .inr ⟨i-a.n,by omega,by rw [← v,Nat.add_sub_of_le (by omega)]⟩
  rintro (⟨i,h,rfl⟩|⟨j,h,rfl⟩)
  · exact ⟨i,show i < a.n+b.n by omega,u i h⟩
  exact ⟨a.n+j,show a.n+j < a.n+b.n by omega,v j⟩

theorem in_sum {n : ℕ} {g : ℕ → Vec} {p : Row} :
    HasRow (vsum n g) p ↔ ∃ i < n, HasRow (g i) p := by
  induction n with
  | zero => change HasRow empty p ↔ _; simp
  | succ n ih =>
    change HasRow (addVec (vsum n g) (g n)) p ↔ _
    rw [in_add,ih]
    exact ⟨fun h => h.elim (fun ⟨i,z,t⟩ => ⟨i,by omega,t⟩) (fun f => ⟨n,by omega,f⟩),
      fun ⟨i,u,v⟩ => by
        rcases Nat.eq_or_lt_of_le (by omega : i ≤ n) with rfl|lt
        · exact .inr v
        exact .inl ⟨i,lt,v⟩⟩

def incl (n : ℕ) (p q : Row) := ∀ w < n, p w → q w = true
def Contains (n : ℕ) (v : Vec) (q : Row) := ∃ p, HasRow v p ∧ incl n p q
def covers (n : ℕ) (v u : Vec) := ∀ q, HasRow u q → Contains n v q

theorem dom_ok {n c : ℕ} {y x : Vec} (g : dom n y x c) : covers n y x := by
  simp only [dom,Bool.and_eq_true] at g
  obtain ⟨⟨⟨a,b⟩,d⟩,e⟩ := g
  rintro _ ⟨j,hj,rfl⟩
  let i := get (logb y.n) c j
  have ok := allOK e hj
  simp only [ap,Bool.and_eq_true,Nat.ble_eq] at ok
  have hi : i < y.n := ok.1
  refine ⟨row y i,⟨i,hi,rfl⟩,fun w hw h => ?_⟩
  rw [row,← rows_bit a b hj hw]
  exact entails_bit ok.2 (by rw [rows_bit a d hi hw]; exact h)

end

noncomputable section

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 150000 in
theorem stocksChecked : allStock := by
  unfold allStock
  refine (more ?_ (more ?_ (more ?_ (more ?_ (more ?_ (more ?_ (more ?_ (more ?_ rfl)))))))) <;> decide +kernel

theorem val_bit {f : ℕ → ℕ} {h j p i : ℕ} (hp : p < 2^(2^h))
    (g : (val f h j p).testBit i) :
    ∃ w, p.testBit w ∧ (f (j+w)).testBit i := by
  induction h generalizing j p with
  | zero =>
    change (bif Nat.beq p 0 then 0 else app f j).testBit i = true at g
    simp only [pow_zero,pow_one] at hp
    rcases show p = 0 ∨ p = 1 by omega with rfl|rfl
    · change Nat.testBit 0 i = true at g; simp at g
    exact ⟨0,rfl,by simpa using (show (app f j).testBit i = true from g)⟩
  | succ h ih =>
    change (bif Nat.beq p 0 then 0 else app (val f h j) (low (pow h) p) |||
        app (val f h (j+pow h)) (p >>> pow h)).testBit i = true at g
    by_cases hp0 : p = 0
    · subst p; change Nat.testBit 0 i = true at g; simp at g
    rw [show Nat.beq p 0 = false from Bool.eq_false_iff.mpr (fun u => hp0 (Nat.eq_of_beq_eq_true u)),
      cond_false,ap,ap,pow_eq,Nat.testBit_or,Bool.or_eq_true] at g
    rcases g with u|u
    · rw [low_eq] at u
      obtain ⟨w,a,b⟩ := ih (Nat.mod_lt _ (by positivity)) u
      rw [Nat.testBit_mod_two_pow] at a
      exact ⟨w,(Bool.and_eq_true_iff.mp a).2,b⟩
    have z : p >>> 2^h < 2^(2^h) := by
      rw [Nat.shiftRight_eq_div_pow,Nat.div_lt_iff_lt_mul (by positivity),← pow_add,← mul_two,← pow_succ]
      exact hp
    obtain ⟨w,a,b⟩ := ih z u
    rw [Nat.testBit_shiftRight] at a
    exact ⟨2^h+w,a,by simpa only [add_assoc] using b⟩

def meet (n : ℕ) (p q : Row) := ∃ w < n, p w ∧ q w

theorem compare_ok {n : ℕ} {y x : Vec} {p q : Row}
    (g : compareCols n y x) (a : HasRow y p) (b : HasRow x q) : meet n p q := by
  obtain ⟨i,hi,rfl⟩ := a
  obtain ⟨j,hj,rfl⟩ := b
  simp only [compareCols,Bool.and_eq_true] at g
  have test := allOK g.2 hj
  rw [ap,low_eq] at test
  have bound := lt_of_lt_of_le (Nat.mod_lt (rows n x j) (by positivity : 0 < 2^n))
    (Nat.pow_le_pow_right (by decide) (enough_bound g.1.1))
  obtain ⟨w,v,u⟩ := val_bit bound (entails_bit (i := i) test
    (by rw [mask_eq,Nat.testBit_two_pow_sub_one]; exact decide_eq_true hi))
  rw [Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_iff] at v
  rw [zero_add] at u
  exact ⟨w,v.1,u,by rw [row,← rows_bit g.1.1 g.1.2 hj v.1]; exact v.2⟩

end

noncomputable section

def state (w : ℕ) := tr (word w)
structure Bounds (n m : ℕ) : Prop where
  l : 2 ≤ n
  r : 2 ≤ m
  tot : n + m ≤ 11
  small : n + m ≤ 10 ∨ n ≤ 5

theorem Bounds.limit {n m : ℕ} (a : Bounds n m) : n + m ≤ extent n := by
  obtain ⟨_,_,h,g⟩ := a
  unfold extent
  cases e : Nat.ble n 5
  · have := not_le.mpr (show 5 < n by
      by_contra! f
      rw [Nat.ble_eq.mpr f] at e
      cases e)
    exact g.resolve_right this
  exact h

theorem Bounds.checked {n m : ℕ} (a : Bounds n m) (hc : allCuts) :
    scan n ∧ testCuts n m := by
  have z := a.limit
  obtain ⟨l,r,u,v⟩ := a
  have h := allOK (f := fun i => cuts (Nat.add i 2)) hc (by omega : n-2 < 7)
  change cuts (n-2+2) = true at h
  rw [Nat.sub_add_cancel l,cuts,Bool.and_eq_true] at h
  have g := allOK h.2 (by change m-2 < extent n-1-n; omega : m-2 < Nat.sub (Nat.sub (extent n) 1) n)
  change testCuts n (m-2+2) = true at g
  rw [Nat.sub_add_cancel r] at g
  exact ⟨h.1,g⟩

theorem passage {n m i j : ℕ} (hc : allCuts) (a : Bounds n m)
    (hj : j < cnt (m+1)) (hi : i < span n j) :
    skip n j + i < cnt (n+1) ∧ place n j + i < cnt (n+m) ∧
    Link n 1 m (state (skip n j+i)) (state j) (state (place n j+i)) := by
  obtain ⟨h,g⟩ := a.checked hc
  simp only [testCuts,Bool.and_eq_true,Nat.ble_eq] at g
  obtain ⟨⟨⟨x,y⟩,z⟩,_⟩ := g
  have u := allOK z hj
  rw [Nat.ble_eq] at u
  change place n j + span n j ≤ cnt (n+m) at u
  refine ⟨?_,by omega,?_⟩
  · unfold skip
    unfold span at hi
    change cnt n ≤ cnt (n+1) at x
    cases t : Nat.beq (sig j) 0 <;> rw [t] at hi
    · change i < cnt (n+1)-cnt n at hi
      change cnt n+i < _
      omega
    change i < cnt n at hi
    change 0+i < _
    omega
  unfold scan at h
  have h₁ := allOK h (hj.trans_le y)
  rw [Bool.and_eq_true] at h₁
  have w := allOK h₁.2 hi
  have t := h₁.1
  simp only [ap,quick,ca,cb] at w t
  have k := compat_ok (n := n) (m := extent n-n) (p := word (skip n j+i))
    (q := word j) (r := word (place n j+i)) (v := word (left (extent n-n) j)) t w
  have le := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show m ≤ extent n-n by have := a.limit; omega)
  exact ⟨fun u hu v hv => k.select u hu v (hv.trans_le le),
    fun u hu v hv => k.follow u hu v (hv.trans_le le)⟩

theorem split_ok {n m w : ℕ} (hc : allCuts) (a : Bounds n m) (hw : w < cnt (n+m))
    (hl : low 13 (lower n w) ≠ 0) (hr : Nat.shiftRight (lower n w) 13 ≠ 0) :
    let i := low 13 (lower n w)
    let j := Nat.shiftRight (lower n w) 13
    i < cnt (n+1) ∧ j < cnt (m+1) ∧ Link n 1 m (state i) (state j) (state w) := by
  have g := (a.checked hc).2
  simp only [testCuts,Bool.and_eq_true] at g
  have z := allOK g.2 hw
  simp only [Bool.or_eq_true,Nat.beq_eq,Bool.and_eq_true,Nat.ble_eq,hl,hr,false_or] at z
  obtain ⟨⟨⟨u,b⟩,v⟩,c⟩ := z
  let i := low 13 (lower n w)
  let j := Nat.shiftRight (lower n w) 13
  change j < cnt (m+1) at u
  change skip n j ≤ i at b
  change i-skip n j < span n j at v
  change place n j + (i-skip n j) = w at c
  obtain ⟨s,_,t⟩ := passage hc a u v
  rw [c,Nat.add_sub_of_le b] at t
  rw [Nat.add_sub_of_le b] at s
  exact ⟨s,u,t⟩

end

noncomputable section

def Live (b : ℕ) (u : Stock) (p : Row) := ∀ w < cnt b, p w → u (state w)
def Hit (b : ℕ) (u : Stock) (p : Row) := ∃ w < cnt b, p w ∧ u (state w)

/-! A positive table guarantees all states in some row.  A table of
requirements asks for some state in every row.  This quantifier order
lets us replace rows by subsets in either kind of certificate. -/
def Gives (b : ℕ) (u : Stock) (x : Vec) := ∃ p, HasRow x p ∧ Live b u p
def Gets (b : ℕ) (u : Stock) (y : Vec) := ∀ p, HasRow y p → Hit b u p

theorem Gives.enlarge {b : ℕ} {u : Stock} {x y : Vec} (g : Gives b u x)
    (h : ∀ p, HasRow x p → HasRow y p) : Gives b u y := by
  obtain ⟨p,hp,t⟩ := g
  exact ⟨p,h p hp,t⟩

theorem Gives.narrow {b : ℕ} {u : Stock} {x y : Vec} (g : Gives b u x)
    (h : covers (cnt b) y x) : Gives b u y := by
  obtain ⟨p,hp,t⟩ := g
  obtain ⟨q,hq,d⟩ := h p hp
  exact ⟨q,hq,fun w hw v => t w hw (d w hw v)⟩

theorem Gets.smaller {b : ℕ} {u : Stock} {x y : Vec} (g : Gets b u x)
    (h : ∀ p, HasRow y p → HasRow x p) : Gets b u y :=
  fun p a => g p (h p a)

theorem Gets.weaken {b : ℕ} {u : Stock} {x y : Vec} (g : Gets b u x)
    (h : covers (cnt b) x y) : Gets b u y := by
  intro p hp
  obtain ⟨q,hq,d⟩ := h p hp
  obtain ⟨w,hw,qw,k⟩ := g q hq
  exact ⟨w,hw,d w hw qw,k⟩

theorem Gives.gets {b : ℕ} {u : Stock} {x y : Vec} (g : Gives b u x)
    (h : compareCols (cnt b) y x) : Gets b u y := by
  obtain ⟨q,hq,t⟩ := g
  intro p hp
  obtain ⟨w,hw,z,v⟩ := compare_ok h hp hq
  exact ⟨w,hw,z,t w hw v⟩

theorem index_lt {m n i j : ℕ} (hi : i < n) (hj : j < m) : m*i+j < n*m := by
  rw [mul_comm n]
  exact lt_of_lt_of_le (by rw [Nat.mul_succ]; omega) (Nat.mul_le_mul_left m hi)

theorem prod_ok {n m w i j : ℕ} {a b : Vec} (hc : allCuts) (d : Bounds n m)
    (hi : i < a.n) (hj : j < b.n) (hw : w < cnt (n+m))
    (h : (prodCol a b (lower n w)).testBit (b.n*i+j)) :
    ∃ l < cnt (n+1), ∃ r < cnt (m+1),
      row a i l ∧ row b j r ∧ Link n 1 m (state l) (state r) (state w) := by
  let p := lower n w
  let l := low 13 p
  let r := Nat.shiftRight p 13
  have t : (Nat.beq l 0 || Nat.beq r 0) = false := by
    apply Bool.eq_false_iff.mpr
    intro z
    unfold prodCol at h
    dsimp only at h
    unfold l r p at z
    rw [z,cond_true,Nat.zero_testBit] at h
    cases h
  have hl : l ≠ 0 := fun e => by rw [e] at t; simp at t
  have hr : r ≠ 0 := fun e => by rw [e] at t; simp at t
  obtain ⟨u,v,z⟩ := split_ok hc d hw hl hr
  unfold l r p at t
  simp only [prodCol,t,cond_false,ap] at h
  change (grid (height a.n) a.n b.n (a.f l) (b.f r)).testBit (b.n*i+j) = true at h
  rw [grid_bit (ht a.n) hi hj,Bool.and_eq_true] at h
  exact ⟨l,u,r,v,h.1,h.2,z⟩

theorem cross_ok {n m : ℕ} {a b : Vec} {u v w : Stock} (hc : allCuts) (d : Bounds n m)
    (ha : Gives (n+1) u a) (hb : Gives (m+1) v b) (g : Combining n m u v w) :
    Gives (n+m) w (crossVec n a b) := by
  obtain ⟨_,⟨i,hi,rfl⟩,s⟩ := ha
  obtain ⟨_,⟨j,hj,rfl⟩,t⟩ := hb
  have h : (Nat.beq a.n 0 || Nat.beq b.n 0) = false :=
    Bool.eq_false_iff.mpr (fun e => by rw [Bool.or_eq_true,Nat.beq_eq,Nat.beq_eq] at e; omega)
  rw [crossVec,h,cond_false]
  refine ⟨_,⟨b.n*i+j,index_lt hi hj,rfl⟩,?_⟩
  intro k hk f
  obtain ⟨l,hl,r,hr,pl,pr,z⟩ := prod_ok hc d hi hj hk f
  exact g (s l hl pl) (t r hr pr) z

end

noncomputable section

theorem turns {m w : ℕ} (g : testTurns) (hm : 2 ≤ m) (h : m ≤ 10)
    (hw : w < cnt (m+1)) : tryTurn m w ∧ tryLeft m w := by
  unfold testTurns at g
  have t := allOK g (by omega : m-2 < 9)
  change every (cnt (m-2+2+1)) (fun w => tryTurn (m-2+2) w && tryLeft (m-2+2) w) = true at t
  rw [Nat.sub_add_cancel hm] at t
  exact Bool.and_eq_true_iff.mp (allOK t hw)

theorem back_ok {m w : ℕ} (g : testTurns) (hm : 2 ≤ m) (h : m ≤ 10)
    (hw : w < cnt (m+1)) : right m w < cnt (m+1) ∧ left m (right m w) = w ∧
    Spin (m+1) m (state w) (state (right m w)) := by
  have p := (turns g hm h hw).1
  simp only [tryTurn,ap,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at p
  exact ⟨p.1.1,p.1.2,turn_front p.2⟩

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 150000 in
theorem turnsChecked : testTurns := by
  decide +kernel

theorem left_ok {m w : ℕ} (g : testTurns) (hm : 2 ≤ m) (h : m ≤ 10)
    (hw : w < cnt (m+1)) : left m w < cnt (m+1) ∧ right m (left m w) = w ∧
    Spin (m+1) 1 (state w) (state (left m w)) := by
  have p := (turns g hm h hw).2
  simp only [tryLeft,ap,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at p
  have q := (turns g hm h (show left m w < cnt (m+1) from p.1)).1
  simp only [tryTurn,ap,Bool.and_eq_true,p.2] at q
  exact ⟨p.1,p.2,turn_back q.2 (by omega)⟩

theorem shift_ok {m w s : ℕ} (g : testTurns) (hm : 2 ≤ m) (h : m ≤ 10)
    (hw : w < cnt (m+1)) (hs : s < m+1) :
    shift m s w < cnt (m+1) ∧ Spin (m+1) s (state w) (state (shift m s w)) := by
  induction s with
  | zero => exact ⟨hw,stay _ (by omega) _⟩
  | succ s ih =>
    obtain ⟨k,u⟩ := ih (by omega)
    obtain ⟨v,_,t⟩ := left_ok g hm h k
    have e : shift m (s+1) w = left m (shift m s w) := ap _ _
    rw [e]
    exact ⟨v,next hs u t⟩

theorem aim_ok {m w j : ℕ} (g : testTurns) (f : testFlips) (hm : 2 ≤ m) (h : m ≤ 9)
    (hw : w < cnt (m+1)) (hj : j < m+1) (o : Bool) :
    aimed (m+1) j o w < cnt (m+1) ∧ Aim (m+1) j o (state w) (state (aimed (m+1) j o w)) := by
  obtain ⟨v,t⟩ := shift_ok g hm (by omega) hw hj
  cases o
  · exact ⟨v,_,t,rfl⟩
  unfold testFlips at f
  have a := allOK f (by omega : m+1-3 < 8)
  change every (cnt (m+1-3+3)) (tryFlip (m+1-3+3)) = true at a
  rw [Nat.sub_add_cancel (by omega : 3 ≤ m+1)] at a
  have s := allOK a v
  simp only [tryFlip,ap,Bool.and_eq_true,Nat.ble_eq] at s
  have eq : aimed (m+1) j true w = opposite (m+1) (shift m j w) := ap _ _
  rw [eq]
  exact ⟨s.1,_,t,mirror_ok s.2⟩

end

noncomputable section

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 150000 in
theorem tipsChecked : tipTest := by
  decide +kernel

theorem cap_ok {m w : ℕ} (g : caps) (hm : 2 ≤ m) (h : m ≤ 9)
    (hw : w < cnt (m+2)) (a : closeId (m+1) w ≠ 0) :
    closeId (m+1) w < cnt (m+1) ∧ Tip (tr (pin m w)) ∧
      Link 1 2 m (tr (pin m w)) (state (right (m+1) w)) (state (closeId (m+1) w)) := by
  unfold caps at g
  have t := allOK g (by omega : m-2 < 8)
  change every (cnt (m-2+2+2)) (testCap (m-2+2)) = true at t
  rw [Nat.sub_add_cancel hm] at t
  have z := allOK t hw
  simp only [testCap,ap,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at z
  have q := z.resolve_left a
  exact ⟨q.1.1,atom_ok q.1.2,both_ok q.2⟩

structure Ready : Prop where
  cut : allCuts
  turn : testTurns
  flip : testFlips
  cap : caps

theorem attach_ok {m s j w : ℕ} {o : Bool} {u v : Stock} (g : Ready) (hm : 2 ≤ m) (h : m ≤ 9)
    (hs : s < m+1) (hj : j < m+1) (a : Attaching m s j o u v)
    (hw : w < cnt (m+2)) (e : closeId (m+1) w ≠ 0) (t : u (state w)) :
    let z := shift m s (closeId (m+1) w)
    aimed (m+1) j o z < cnt (m+1) ∧ v (state (aimed (m+1) j o z)) := by
  obtain ⟨_,_,p⟩ := back_ok g.turn (by omega : 2 ≤ m+1) (by omega) hw
  obtain ⟨r,d,k⟩ := cap_ok g.cap hm h hw e
  obtain ⟨z,w'⟩ := shift_ok g.turn hm (by omega) r hs
  obtain ⟨b,f⟩ := aim_ok g.turn g.flip hm h z hj o
  exact ⟨b,a t p d k w' f⟩

theorem pick_ok {f : ℕ → ℕ} {i j : ℕ} (g : (pick f i).testBit j) :
    i ≠ 0 ∧ (f i).testBit j := by
  by_cases h : i = 0
  · subst i; change Nat.testBit 0 j = true at g; simp at g
  rw [pick,show Nat.beq i 0 = false from Bool.eq_false_iff.mpr
    (fun e => h (Nat.eq_of_beq_eq_true e)),cond_false,ap] at g
  exact ⟨h,g⟩

theorem cap_find {f : ℕ → ℕ} {x j : ℕ} (g : (capCols f x).testBit j) :
    ∃ i < 5, (pick f (get 13 x i)).testBit j := by
  change (pick f (low 13 x) ||| (pick f (get 13 x 1) ||| (pick f (get 13 x 2) |||
    (pick f (get 13 x 3) ||| pick f (get 13 x 4))))).testBit j = true at g
  simp only [Nat.testBit_or,Bool.or_eq_true] at g
  rcases g with g|g|g|g|g
  · refine ⟨0,by decide,?_⟩
    change (pick f (low 13 (x >>> 0))).testBit j = true
    simpa using g
  · exact ⟨1,by decide,g⟩
  · exact ⟨2,by decide,g⟩
  · exact ⟨3,by decide,g⟩
  exact ⟨4,by decide,g⟩

theorem top_step {m j w : ℕ} {x : Vec} (g : inverses) (hm : 2 ≤ m) (h : m ≤ 9)
    (hw : w < cnt (m+1)) (z : row (top (m+1) x) j w) :
    ∃ a < cnt (m+2), closeId (m+1) a ≠ 0 ∧ closeId (m+1) a = w ∧ row x j a := by
  obtain ⟨i,hi,q⟩ := cap_find (f := x.f) (x := choices (m+1) w) (j := j) z
  obtain ⟨ne,t⟩ := pick_ok q
  unfold inverses at g
  have f := allOK g (by omega : m+1-3 < 8)
  change inverseCheck (m+1-3+3) = true at f
  rw [Nat.sub_add_cancel (by omega : 3 ≤ m+1),inverseCheck] at f
  have u := allOK f hw
  have r := allOK u hi
  simp only [Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at r
  obtain ⟨⟨sz,eq⟩,ok⟩ := r.resolve_left ne
  exact ⟨_,sz,by rw [eq]; omega,eq,t⟩

def Spun (m s : ℕ) (u : Stock) (p : Row) :=
  ∀ w < cnt (m+1), p w → u (state (shift m s w))

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 150000 in
theorem flipsChecked : testFlips := by
  decide +kernel

theorem top_ok {m s : ℕ} {x : Vec} {u v : Stock} (g : Ready) (f : inverses)
    (hm : 2 ≤ m) (h : m ≤ 9) (hs : s < m+1) (a : Attaching m s 0 false u v)
    (e : Gives (m+2) u x) :
    ∃ p, HasRow (top (m+1) x) p ∧ Spun m s v p := by
  obtain ⟨_,⟨i,hi,rfl⟩,t⟩ := e
  refine ⟨_,⟨i,hi,rfl⟩,fun w hw p => ?_⟩
  obtain ⟨k,hk,ne,eq,z⟩ := top_step (x := x) (j := i) f hm h hw p
  have ht := (attach_ok g hm h hs (by omega) a hk ne (t k hk z)).2
  rw [eq] at ht
  exact ht

end

noncomputable section

theorem cycle_one {m : ℕ} {x : Vec} {p : Row} (g : cycleTest m x) (a : HasRow x p) :
    ∃ q, HasRow x q ∧ ∀ w < cnt (m+1), q w → p (right m w) = true := by
  have e := empty_refute a
  obtain ⟨i,hi,rfl⟩ := a
  rw [cycleTest,Bool.or_eq_true,Nat.beq_eq] at g
  let d := offset m x
  have hd : d ≤ x.n := Nat.div_le_self ..
  let j := if d ≤ i then i-d else x.n-d+i
  have hj : j < x.n := by unfold j; split <;> omega
  refine ⟨row x j,⟨j,hj,rfl⟩,?_⟩
  intro w hw f
  have t := allOK (g.resolve_left e) hw
  simp only [ap] at t
  apply entails_bit t
  rw [lowbit _ hi]
  change ((x.f w <<< d) ||| (low x.n (x.f w) >>> (x.n-d))).testBit i = true
  rw [Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,Bool.or_eq_true]
  unfold row at f
  unfold j at f
  split at f
  · exact .inl (Bool.and_eq_true_iff.mpr ⟨decide_eq_true (by omega),f⟩)
  exact .inr (by rw [lowbit _ (by omega : x.n-d+i < x.n)]; exact f)

theorem cycle_ok {m s : ℕ} {x : Vec} {u : Stock} {p : Row} (t : testTurns)
    (hm : 2 ≤ m) (h : m ≤ 9) (g : cycleTest m x) (a : HasRow x p) (z : Spun m s u p) :
    Gives (m+1) u x := by
  induction s generalizing p with
  | zero => exact ⟨p,a,z⟩
  | succ s ih =>
    obtain ⟨q,hq,f⟩ := cycle_one g a
    apply ih hq
    intro w hw v
    obtain ⟨b,c,_⟩ := back_ok t hm (by omega) hw
    have eq (n : ℕ) : shift m (n+1) (right m w) = shift m n w := by
      induction n with
      | zero => exact (ap (left m) (right m w)).trans c
      | succ n ih =>
        change app (left m) (shift m (n+1) (right m w)) = app (left m) (shift m n w)
        rw [ih]
    rw [← eq]
    exact z _ b (f _ hw v)

end

noncomputable section

theorem shift_succ (m s w : ℕ) : shift m (s+1) w = shift m s (left m w) := by
  induction s with
  | zero => exact ap _ _
  | succ s ih =>
    change app (left m) (shift m (s+1) w) = app (left m) (shift m s (left m w))
    rw [ih]

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 150000 in
theorem capsChecked : caps := by
  decide +kernel

theorem wheel_bit {m l s i : ℕ} {y : Vec} (hs : s < l) (hi : i < y.n) (w : ℕ) :
    row (wheels m l y) (y.n*s+i) w = row y i (shift m s w) := by
  induction l generalizing s w with
  | zero => omega
  | succ l ih =>
    change (app (fun j => low y.n (y.f j)) w |||
      (app (wheels m l y).f (left m w) <<< y.n)).testBit (y.n*s+i) = _
    rw [ap,ap,Nat.testBit_or,Nat.testBit_shiftLeft]
    cases s with
    | zero =>
      rw [Nat.mul_zero,zero_add,lowbit _ hi,decide_eq_false (by omega),Bool.false_and,Bool.or_false]
      rfl
    | succ s =>
      rw [Nat.mul_succ,low_eq,Nat.testBit_mod_two_pow,decide_eq_false (by omega),
        Bool.false_and,Bool.false_or,decide_eq_true (by omega),Bool.true_and,
        show y.n*s+y.n+i-y.n=y.n*s+i by omega,shift_succ]
      exact ih (by omega) _

end

noncomputable section

def Stocks (s : Library) (k i : ℕ) (u : Stock) :=
  ∃ j ≤ i, Gives (k+2) u (s k j)
theorem Stocks.gives {s : Library} {k i : ℕ} {u : Stock} :
    Stocks s k i u ↔ Gives (k+2) u (cum s k i) := by
  constructor
  · rintro ⟨j,hj,a⟩
    exact a.enlarge fun _ z => in_sum.mpr ⟨j,Nat.lt_succ_of_le hj,z⟩
  rintro ⟨p,hp,v⟩
  obtain ⟨j,hj,a⟩ := in_sum.mp hp
  exact ⟨j,Nat.le_of_lt_succ hj,p,a,v⟩

theorem decode {m j w : ℕ} (g : testTurns) (t : flipsTwice) (hm : 2 ≤ m) (h : m ≤ 9)
    (hw : w < cnt (m+1)) (hj : j < m+1) (o : Bool) :
    undo m j o (aimed (m+1) j o w) = w := by
  have a (l : ℕ) (hl : l < m+1) : retreat m l (shift m l w) = w := by
    induction l with
    | zero => rfl
    | succ l ih =>
      have u := (shift_ok g hm (by omega) hw (by omega : l < m+1)).1
      have r := (left_ok g hm (by omega) u).2.1
      change retreat m l (app (right m) (app (left m) (shift m l w))) = _
      rw [ap,ap,r,ih (by omega)]
  cases o
  · exact a j hj
  unfold flipsTwice at t
  have z := allOK t (by omega : m+1-3 < 8)
  change every (cnt (m+1-3+3)) (fun p => Nat.beq (opposite (m+1-3+3)
    (opposite (m+1-3+3) p)) p) = true at z
  rw [Nat.sub_add_cancel (by omega : 3 ≤ m+1)] at z
  have u := allOK z (shift_ok g hm (by omega) hw hj).1
  rw [Nat.beq_eq] at u
  change retreat m j (app (opposite (m+1)) (app (opposite (m+1)) (shift m j w))) = w
  rw [ap,ap,u,a j hj]

def AllDirs (m : ℕ) (u : Stock) (y : Vec) := Gets (m+1) u (dihedral m y)

theorem grow_ok {m s j : ℕ} {o : Bool} {u v : Stock} {y : Vec}
    (g : Ready) (p : flipsTwice) (hm : 2 ≤ m) (h : m ≤ 9)
    (hs : s < m+1) (hj : j < m+1) (a : Attaching m s j o u v)
    (z : Gets (m+2) u (growY m s y)) :
    Gets (m+1) v (withDir m j o y) := by
  rintro _ ⟨i,hi,rfl⟩
  obtain ⟨w,hw,f,t⟩ := z _ ⟨i,hi,rfl⟩
  simp only [row,growY,ap] at f
  cases e : Nat.beq (closeId (m+1) w) 0 with
  | true =>
    change Nat.beq (closeId m.succ w) 0 = true at e
    rw [e,cond_true,Nat.zero_testBit] at f
    cases f
  | false =>
    have ne : closeId (m+1) w ≠ 0 := fun p => by rw [p] at e; cases e
    obtain ⟨h',v'⟩ := attach_ok g hm h hs hj a hw ne t
    refine ⟨_,h',?_,v'⟩
    change Nat.beq (closeId m.succ w) 0 = false at e
    rw [e,cond_false] at f
    simp only [row,withDir,ap]
    rw [decode g.turn p hm h (shift_ok g.turn hm (by omega) (cap_ok g.cap hm h hw ne).1 hs).1 hj]
    exact f

theorem tip_row {s : Library} {u : Stock} (g : tipRow (s 1 0)) (a : ∀ p, Tip p → u p) :
    Stocks s 1 0 u := by
  rw [tipRow,Bool.and_eq_true,Nat.ble_eq] at g
  refine ⟨0,le_rfl,_,⟨0,g.1,rfl⟩,fun w hw h => ?_⟩
  have t := allOK g.2 hw
  rw [Bool.or_eq_true,Nat.beq_eq] at t
  apply a
  apply atom_ok
  apply t.resolve_left
  intro z
  change (s 1 0).f w &&& 1 = 0 at z
  have e : ((s 1 0).f w).testBit 0 = true := h
  have z₀ := congrArg (fun x : ℕ => x.testBit 0) z
  rw [Nat.testBit_and,e,Nat.zero_testBit] at z₀
  cases z₀

theorem cum_mono {s : Library} {k i t : ℕ} {p : Row} (g : HasRow (cum s k i) p)
    (h : i ≤ t) : HasRow (cum s k t) p := by
  obtain ⟨j,hj,h⟩ := in_sum.mp g
  exact in_sum.mpr ⟨j,by omega,h⟩

theorem lined_ok {n : ℕ} {u v : Vec} (h : lined n u v) : covers n u v := by
  rw [lined,Bool.and_eq_true,Nat.ble_eq] at h
  rintro _ ⟨i,hi,rfl⟩
  refine ⟨_,⟨i,hi.trans_le h.1,rfl⟩,?_⟩
  intro w hw a
  have t := allOK h.2 hw
  simp only [ap] at t
  exact entails_bit t (by rw [lowbit _ hi]; exact a)

def Aligned (n : ℕ) (v : Vec) (z : ℕ) := ∀ i < n, ∀ j < v.n,
    row v j i = z.testBit (v.n*i+j)

theorem align_vec (n b z : ℕ) : Aligned n (fieldVec n b z) z := by
  intro i hi j hj
  change j < b at hj
  unfold row
  simp only [fieldVec]
  cases Nat.ble (Nat.mul (pow (height n)) b) 600000
  · have e := halve_bit (h := height n) z le_rfl (hi.trans_le (ht n))
      (by simpa using hj : j < b*2^(height n-height n))
    simpa using e
  exact getbit _ i hj

variable [Tables]

theorem alignQ (k i : ℕ) : Aligned (cnt (k+2)) (fq k i) (payload k i) := by
  simp only [fq,ap]
  exact align_vec (cnt (k+2)) (prepQ k i).1 (prepQ k i).2

end

noncomputable section

theorem val_live {f : ℕ → ℕ} {h j p i w : ℕ} (hw : w < 2^h)
    (u : p.testBit w) (g : (f (j+w)).testBit i) :
    (val f h j p).testBit i := by
  have z : Nat.beq p 0 = false := by
    apply Bool.eq_false_iff.mpr
    intro e
    rw [Nat.beq_eq.mp e,Nat.zero_testBit] at u
    cases u
  induction h generalizing j p w with
  | zero =>
    obtain rfl := show w = 0 by simpa using hw
    change (bif Nat.beq p 0 then 0 else app f j).testBit i = true
    rw [z,cond_false,ap]; exact g
  | succ h ih =>
    change (bif Nat.beq p 0 then 0 else app (val f h j) (low (pow h) p) |||
        app (val f h (j+pow h)) (p >>> pow h)).testBit i = true
    rw [z,cond_false,ap,ap,pow_eq,Nat.testBit_or,Bool.or_eq_true]
    have nz {x y : ℕ} (v : x.testBit y) : Nat.beq x 0 = false := by
      apply Bool.eq_false_iff.mpr
      intro e
      rw [Nat.beq_eq.mp e,Nat.zero_testBit] at v
      cases v
    rw [pow_succ] at hw
    by_cases s : w < 2^h
    · have t : (low (2^h) p).testBit w := by rw [lowbit _ s]; exact u
      left
      apply ih s t g
      exact nz t
    have t : (p >>> 2^h).testBit (w-2^h) := by
      rw [Nat.testBit_shiftRight,Nat.add_sub_of_le (by omega)]
      exact u
    right
    apply ih (by omega : w-2^h < 2^h) t
    · rw [add_assoc,Nat.add_sub_of_le (by omega)]
      exact g
    exact nz t

theorem wheeled {m i : ℕ} {x y : Vec} (u : wheelCover m x y) (hi : i < y.n) :
    ∃ p, HasRow x p ∧ ∃ r, ∀ w < cnt (m+1), p w → row y i (shift m r w) := by
  let d := wheels m (m+1) y
  simp only [wheelCover,Bool.and_eq_true] at u
  have f := entails_bit (i := i) u.2 (by
    rw [mask_eq,Nat.testBit_two_pow_sub_one]; exact decide_eq_true hi)
  obtain ⟨r,hr,t⟩ := redOK.mp f
  rw [getbit _ _ hi] at t
  obtain ⟨j,hj,h⟩ := redOK.mp t
  have q : (mask d.n).testBit (y.n*r+i) := by
    rw [mask_eq,Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (index_lt hr hi)
  refine ⟨row x j,⟨j,hj,rfl⟩,r,?_⟩
  intro w hw v
  let a := y.n*r+i
  let n := cnt (m+1)
  let bad := fun w => mask d.n ^^^ d.f w
  have t : (low n (rows n x j)).testBit w := by
    rw [lowbit _ hw,rows_bit u.1.1 u.1.2 hj hw]
    exact v
  by_contra! z
  rw [← wheel_bit hr hi] at z
  have b : (bad (0+w)).testBit a := by
    simp only [bad,zero_add,Nat.testBit_xor]
    change ((mask d.n).testBit a ^^ row d a w) = true
    rw [q,Bool.eq_false_iff.mpr z]; rfl
  have r' := val_live (hw.trans_le (ht n)) t b
  change (mask d.n ^^^ app (val bad (height n) 0) (low n (rows n x j))).testBit a = true at h
  rw [Nat.testBit_xor,ap,q,r'] at h
  cases h

end

noncomputable section

theorem rot_contains {m : ℕ} {x : Vec} {q : Row} (t : testTurns)
    (hm : 2 ≤ m) (h : m ≤ 9) (g : cycleTest m x)
    (u : ∃ p, HasRow x p ∧ ∃ r, ∀ w < cnt (m+1), p w → q (shift m r w)) :
    Contains (cnt (m+1)) x q := by
  obtain ⟨p,hp,r,z⟩ := u
  induction r generalizing p with
  | zero => exact ⟨p,hp,z⟩
  | succ r ih =>
    obtain ⟨v,hv,f⟩ := cycle_one g hp
    apply ih v hv
    intro w hw e
    obtain ⟨b,c,_⟩ := back_ok t hm (by omega) hw
    simpa only [shift_succ,c] using z _ b (f _ hw e)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 150000 in
theorem reflectionsChecked : flipsTwice := by
  decide +kernel

theorem rootCover {s : Library} {k i : ℕ} {y : Vec} (t : testTurns)
    (p : 0 < k) (h : k ≤ 8) (cy : ∀ j ≤ i, cycleTest (k+1) (s k j))
    (a : wheelCover (k+1) (roots s k i) y) :
    covers (cnt (k+2)) (cum s k i) y := by
  rintro _ ⟨u,hu,rfl⟩
  obtain ⟨d,g,z⟩ := wheeled a hu
  obtain ⟨j,hj,v,w,rfl⟩ := in_sum.mp g
  have hv : v < (s k j).n := by
    change v < (bif Nat.ble (s k j).n 1 then (s k j).n else (s k j).n / (k+2)) at w
    cases e : Nat.ble (s k j).n 1 <;> rw [e] at w
    · exact lt_of_lt_of_le w (Nat.div_le_self ..)
    exact w
  have u' := rot_contains (q := row y u) t (by omega) (by omega) (cy j (by omega))
    ⟨_,⟨v,hv,rfl⟩,z⟩
  obtain ⟨f,a,b⟩ := u'
  exact ⟨f,in_sum.mpr ⟨j,hj,a⟩,b⟩

end

noncomputable section
variable [Tables]

def Chains (k i : ℕ) (u : Stock) := ∃ j ≤ i, Gives (k+2) u (fullF k j)

structure Checked : Prop where
  table : ∀ {k i}, 0 < k → k ≤ 8 → k+i ≤ 10 → okF k i
  test : ∀ {k i}, 0 < k → k ≤ 8 → Small k (i+1) →
    covers (cnt (k+2)) (cum sx k (i+1)) (raw sx k (i+1))
  rotate : ∀ {k i}, 0 < k → k ≤ 8 → Small k i → cycleTest (k+1) (sx k i)
  choose : ∀ {k i}, 0 < k → k ≤ 8 → 0 < i → Small k i → i < k+2 →
    Picks k i (fun _ p => p ≤ half k ∧ get 1 (xmask k i) p ≠ 0)

omit [Tables] in
theorem Small.mono {k i j : ℕ} (h : Small k i) (a : j ≤ i) : Small k j := by
  unfold Small at *; omega

theorem fastF {k i : ℕ} (a : k+i ≤ 10) : fullF k i = fx k i := by
  change cond (Nat.ble (k+i) 10) _ _ = _
  rw [Nat.ble_eq.mpr a]; rfl

theorem full_ok {k i : ℕ} (c : Checked) (l : 0 < k) (h : k ≤ 8) :
    covers (cnt (k+2)) (fullF k i) (catCore sx k i) := by
  by_cases d : k+i ≤ 10
  · rw [fastF d]; exact lined_ok (c.table l h d)
  rw [fullF,show Nat.ble (Nat.add k i) 10 = false from
    Bool.eq_false_iff.mpr (fun v => d (Nat.ble_eq.mp v)),cond_false]
  exact fun p a => ⟨p,a,fun _ _ x => x⟩

theorem Stocks.lone {k i : ℕ} {u : Stock} (c : Checked) (h : 0 < k)
    (b : k ≤ 8) (a : Stocks sx k i u) : Chains k i u := by
  obtain ⟨j,hj,g⟩ := a
  refine ⟨j,hj,Gives.narrow ?_ (full_ok c h b)⟩
  exact g.enlarge (fun _ hp => in_add.mpr (.inl hp))

theorem Chains.thin {k i : ℕ} {u : Stock} (h : k+i ≤ 10) (g : Chains k i u) :
    ∃ j ≤ i, Gives (k+2) u (fx k j) := by
  obtain ⟨j,hj,a⟩ := g
  rw [fastF (by omega)] at a
  exact ⟨j,hj,a⟩

theorem Chains.tail {k i I : ℕ} {u : Stock} (g : Chains k i u) (h : i ≤ I) :
    Gives (k+2) u (tailZ sx k I) := by
  obtain ⟨j,hj,a⟩ := g
  exact a.enlarge (fun _ t => in_sum.mpr ⟨j,by omega,t⟩)

theorem Chains.short {k i I : ℕ} {u : Stock} (g : Chains k i u) (h : i ≤ I) (b : k+i ≤ 10) :
    Gives (k+2) u (tailVec sx k I) := by
  obtain ⟨j,hj,a⟩ := g.thin b
  exact a.enlarge (fun _ t => in_sum.mpr ⟨j,by omega,t⟩)

theorem chain_join {k i j n : ℕ} {u v w : Stock} (hc : allCuts) (c : Checked)
    (k0 : 0 < k) (j0 : 0 < j) (h : k+j ≤ 8) (b : j+n ≤ 10)
    (x : Stocks sx k i u) (y : Chains j n v) (g : Combining (k+1) (j+1) u v w) :
    Chains (k+j) (i+n) w := by
  obtain ⟨a,ha,f⟩ := x
  obtain ⟨t,ht,z⟩ := y.thin b
  refine ⟨a+t,by omega,Gives.narrow ?_ (full_ok c (by omega) h)⟩
  have r := cross_ok hc ⟨by omega,by omega,by omega,.inl (by omega)⟩ f z g
  rw [show k+1+(j+1) = k+j+2 by omega] at r
  apply r.enlarge
  intro p hp
  apply in_add.mpr
  right
  apply in_sum.mpr
  refine ⟨k-1,show k-1 < k+j-1 by omega,?_⟩
  apply in_sum.mpr
  refine ⟨a,show a < a+t+1 by omega,?_⟩
  simp only [show (k-1).succ = k by omega,show Nat.sub (k+j) k = j from Nat.add_sub_cancel_left k j,
    show Nat.sub (a+t) a = t from Nat.add_sub_cancel_left a t]
  exact hp

omit [Tables] in
theorem tip_live {u : Stock} (h : ∀ t, Tip t → u t) (i : ℕ) (hi : i < cnt 3)
    (ne : i ≠ 0) : u (state i) := by
  apply h
  apply atom_ok
  have : ∀ i < 4, i ≠ 0 → atomic (word i) := by decide +kernel
  exact this i hi ne

theorem plus_ok {k : ℕ} {u v w : Stock} {a : Vec} (hc : allCuts) (hk : 0 < k)
    (b : k ≤ 8) (h : ∀ t, Tip t → u t) (y : Gives (k+2) v a)
    (g : Combining 2 (k+1) u v w) : Gives (k+3) w (plusTip sx a) := by
  obtain ⟨_,⟨i,hi,rfl⟩,f⟩ := y
  refine ⟨_,⟨i,hi,rfl⟩,fun j hj t => ?_⟩
  simp only [row,plusTip,pick,ap] at t
  have l : low 13 (lower 2 j) ≠ 0 := by intro e; simp [e] at t
  have r : Nat.shiftRight (lower 2 j) 13 ≠ 0 := by
    intro e
    rw [e] at t
    simp at t
  obtain ⟨p,q,z⟩ := split_ok hc (show Bounds 2 (k+1) from ⟨by omega,by omega,by omega,.inr (by omega)⟩)
    (by rwa [show 2+(k+1) = k+3 by omega] : j < cnt (2+(k+1))) l r
  apply g (tip_live h _ p l) (f _ q ?_) z
  simp only [show Nat.beq (low 13 (lower 2 j)) 0 = false from
    Bool.eq_false_iff.mpr (fun v => l (Nat.beq_eq.mp v)),
    show Nat.beq (Nat.shiftRight (lower 2 j) 13) 0 = false from
    Bool.eq_false_iff.mpr (fun v => r (Nat.beq_eq.mp v)),cond_false] at t
  exact t

end

noncomputable section
variable [Tables]

def Within (P : Judge) := ∀ {k i u}, 0 < k → k ≤ 8 → Small k i →
  P (.strip k i) u → Chains k i u

theorem arm_rows {P : Judge} {k p i I : ℕ} {u : Stock} (g : allCuts) (a : Within P)
    (m : k ≤ 8) (hp : p < k) (hp' : p ≤ half k) (hi : i < I) (b : k+i ≤ 11)
    (z : p=0 → Small k i) (h : Fork P p (k-p) i u) :
    Gives (k+3) u (twig sx k I p) := by
  obtain ⟨l,r,t,v,w,e,f,y,c,d⟩ := h
  have u' := a (by omega) (by omega) (show Small (k-p) r by
    by_cases eq : p = 0
    · rw [eq,Nat.sub_zero]; exact (z eq).mono (by omega)
    exact .inl (by omega)) y
  rcases d with ⟨rfl,rfl,rfl⟩|⟨hl,x,x',s⟩
  · rw [twig,show Nat.beq 0 0 = true from rfl,cond_true]
    exact plus_ok g (by omega) m f (u'.tail (by omega : r ≤ I-1)) c
  obtain ⟨j,hj,t'⟩ := a hl (by omega) (.inl (by omega)) x'
  have right := plus_ok g (by omega) (by omega) f
    (u'.tail (by omega : r ≤ I-j.succ)) c
  have row := cross_ok g ⟨by omega,by omega,by omega,.inr (by change p ≤ k/2 at hp'; omega)⟩ t' right s
  rw [show p+1+(k-p+2)=k+3 by omega] at row
  rw [twig,show Nat.beq p 0 = false from Bool.eq_false_iff.mpr
    (fun q => hl.ne' (Nat.beq_eq.mp q)),cond_false]
  exact row.enlarge (fun _ x => in_sum.mpr ⟨j,by omega,x⟩)

omit [Tables] in
theorem turn_lt (k t : ℕ) : turnBy k t < k+2 := Nat.mod_lt _ (by omega)

theorem stock_cap {k i : ℕ} {u : Stock} {P : Judge}
    (g : Ready) (v : inverses) (d : Checked)
    (h : 0 < k) (m : k ≤ 8) (b : Small k (i+1))
    (a : Within P) (br : Branch P k i u) : Stocks sx k (i+1) u := by
  have goal {J s : ℕ} (pos : 0 < J) (le : J ≤ i+1) (lt : s < k+2)
      {w : Stock} (w' : Gives (k+3) w (family sx k J)) (atc : Attaching (k+1) s 0 false w u) :
      Stocks sx k (i+1) u := by
    obtain _|J := J
    · omega
    obtain ⟨r,has,live⟩ := top_ok g v (by omega) (by omega) lt atc w'
    obtain ⟨x,hx,sub⟩ := d.test h m (b.mono le) _ has
    obtain ⟨l,hl,hx⟩ := in_sum.mp hx
    refine ⟨l,by omega,?_⟩
    exact cycle_ok g.turn (by omega) (by omega) (d.rotate h m (b.mono (by omega))) hx
      (s := s) (fun t ht f => live _ ht (sub _ ht f))
  have t := br (i+1) le_rfl 0 (by omega) false
  rcases le_or_gt (k+2) (i+1) with e|e
  · obtain ⟨w,w',z⟩ := t.1 e
    obtain ⟨j,hj,r⟩ := a (by omega) (by unfold Small at b; omega)
      (.inl (by unfold Small at b; omega)) w'
    rcases le_or_gt (k+2) (j+1) with l|l
    · apply goal (J := j+1) (by omega) (by omega) (by omega) _ z
      simp only [family,show Nat.ble (Nat.add k 2) (j+1) = true from Nat.ble_eq.mpr l,cond_true]
      cases Nat.beq (Nat.add k 2) (j+1)
      · exact r
      change Gives (k+3) w (vsum (j+1) (fullF (k+1)))
      exact r.enlarge fun _ p => in_sum.mpr ⟨j,by omega,p⟩
    apply goal (J := k+2) (by omega) e (by omega) _ z
    change Gives (k+3) w (cond (Nat.ble (k+2) (k+2)) (cond (Nat.beq (k+2) (k+2)) _ _) _)
    simp only [Nat.ble_eq.mpr (le_refl (k+2)),Nat.beq_refl,cond_true]
    change Gives (k+3) w (vsum (k+2) (fullF (k+1)))
    exact r.enlarge fun _ p => in_sum.mpr ⟨j,by omega,p⟩
  obtain ⟨r,p,w,_,hp,⟨le,nz⟩,sub,z⟩ := t.2 e _ (d.choose h m (by omega) b e)
  apply goal (J := i+1) (by omega) le_rfl (turn_lt _ _) _ z
  have y := arm_rows g.cut a m hp le (by omega : i < i+1) (by unfold Small at b; omega)
    (fun _ => b.mono (by omega)) sub
  rw [family]
  rw [show Nat.ble (Nat.add k 2) (i+1) = false from
    Bool.eq_false_iff.mpr (fun f => (not_le_of_gt e) (Nat.ble_eq.mp f)),cond_false]
  apply y.enlarge
  intro q hq
  apply in_sum.mpr
  refine ⟨p,Nat.lt_succ_of_le le,?_⟩
  rw [show Nat.beq (get 1 (xmask k (i+1)) p) 0 = false from
    Bool.eq_false_iff.mpr (fun f => nz (Nat.beq_eq.mp f))]
  exact hq

end

noncomputable section

theorem allDir_of {m : ℕ} {u : Stock} {y : Vec}
    (g : ∀ j < m+1, ∀ o, Gets (m+1) u (withDir m j o y)) : AllDirs m u y := by
  intro p hp
  obtain ⟨j,hj,v⟩ := in_sum.mp hp
  rcases in_add.mp v with v|v
  · exact g j hj false p v
  exact g j hj true p v

def High (k i : ℕ) : Prop := 12 < k+i ∨ k+2 ≤ i
def Big (y : Library) (k i : ℕ) (u : Stock) :=
  ∀ I ≥ i, 10 < k+I → k+I ≤ 17 → High k I → AllDirs (k+1) u (y k I)
theorem tip_high {s y : Library} {u : Stock} (g : Stocks s 1 0 u)
    (z : ∀ I, 10 < 1+I → 1+I ≤ 17 →
      compareCols (cnt 3) (dihedral 2 (y 1 I)) (s 1 0)) :
    Big y 1 0 u := by
  obtain ⟨j,h,f⟩ := g
  obtain rfl := Nat.eq_zero_of_le_zero h
  exact fun I _ l r _ => f.gets (z I l r)
def Middle (z : Library) (k i : ℕ) (u : Stock) :=
  ∀ I ≥ i, 10 < k+I → k+I ≤ 17 → ¬ High k I → AllDirs (k+1) u (z k I)

def Asks (m r : ℕ) (y : Vec) : Vec := ⟨y.n,fun w => app y.f (shift m r w)⟩

def context (y z : Library) (k I : ℕ) :=
  vsum (18-(k+I)) fun j => dihedral (k+1)
    (cond (Nat.ble 13 (k+I+j) || Nat.ble (k+2) (I+j)) (y k (I+j)) (z k (I+j)))

variable [Tables]

def Patterns := ∀ {k I : ℕ}, 0 < k → k ≤ 8 → 10 < k+I → I < k+2 →
    Picks k I (ChooseY k I)

def GateOK (z : Library) (k I : ℕ) :=
  ∀ p ≤ half k, sec k I p ≠ 0 → ∀ r < k+2,
    ∀ a, HasRow (Asks (k+1) r (z k I)) a →
    ∀ q, HasRow (top (k+2) (twig sx k I p)) q → meet (cnt (k+2)) a q

theorem mid_cap {z : Library} {k i : ℕ} {u : Stock} {P : Judge}
    (g : Ready) (inv : inverses) (p : flipsTwice) (h : 0 < k) (m : k ≤ 8)
    (pat : Patterns)
    (checks : ∀ I, 10 < k+I → k+I ≤ 17 → ¬ High k I → GateOK z k I)
    (q : Within P) (br : Branch P k i u) : Middle z k (i+1) u := by
  intro I li b c e
  have rho := checks I b c e
  unfold High at e
  push Not at e
  apply allDir_of
  intro j hj o
  obtain ⟨t,l,w,_,hl,⟨le,nz,cost,_⟩,d,a⟩ := (br I li j hj o).2 e.2 _ (pat h m b e.2)
  have hr := turn_lt k t
  have y := arm_rows g.cut q m hl le (by omega : i < I) (by omega)
    (fun z => (cost e.1 z).mono (by omega)) d
  obtain ⟨_,⟨index,hx,rfl⟩,live⟩ := y
  rintro _ ⟨i',hi,rfl⟩
  obtain ⟨m',hm',hit,q'⟩ := rho l le nz _ hr _ ⟨i',hi,rfl⟩ _ ⟨index,hx,rfl⟩
  obtain ⟨d',hd',nonzero,eq,hp⟩ := top_step inv (by omega : 2 ≤ k+1) (by omega) hm' q'
  obtain ⟨hu,hv⟩ := attach_ok g (by omega) (by omega) hr hj a hd' nonzero (live _ hd' hp)
  rw [eq] at hu hv
  refine ⟨_,hu,?_,hv⟩
  simp only [row,withDir,ap]
  rw [decode g.turn p (by omega) (by omega) (shift_ok g.turn (by omega) (by omega) hm' hr).1 hj]
  simpa only [row,Asks,ap] using hit

def Queries (k i : ℕ) (u : Stock) :=
  ∀ I ≥ i, 9 < k+I → k+I ≤ 17 → Gets (k+2) u (fq k I)
def Answers (k i : ℕ) (u : Stock) :=
  ∀ I ≥ i, 9 < k+I → k+I ≤ 17 → Gets (k+2) u (nd k I)

def MeetAll (n : ℕ) (y x : Vec) := ∀ p q, HasRow y p → HasRow x q → meet n p q

theorem to_answer {s y z : Library} {k i : ℕ} {u : Stock}
    (hi : Big y k i u) (mid : Middle z k i u)
    (lo : k+i ≤ 10 → Stocks s k i u)
    (a : ∀ I, k+I = 10 → MeetAll (cnt (k+2)) (nd k I) (cum s k I))
    (b : ∀ I, 10 < k+I → k+I ≤ 17 → covers (cnt (k+2)) (context y z k I) (nd k I)) :
    Answers k i u := by
  intro I le low high
  by_cases l : k+I = 10
  · obtain ⟨t,ht,w⟩ := lo (by omega)
    obtain ⟨q,hq,f⟩ := w
    intro p hp
    obtain ⟨z,hz,hp',t'⟩ := a I l p q hp (in_sum.mpr ⟨t,show t < I+1 by omega,hq⟩)
    exact ⟨z,hz,hp',f _ hz t'⟩
  refine Gets.weaken ?_ (b I (by omega) high)
  intro r hr
  obtain ⟨j,hj,h⟩ := in_sum.mp hr
  cases v : Nat.ble 13 (k+I+j) || Nat.ble (k+2) (I+j) <;> rw [v] at h
  · apply mid (I+j) (by omega) (by omega) (by omega) _ _ h
    have z := Bool.eq_false_iff.mp v
    rw [Ne,Bool.or_eq_true,Nat.ble_eq,Nat.ble_eq] at z
    unfold High
    omega
  apply hi (I+j) (by omega) (by omega) (by omega) _ _ h
  rw [Bool.or_eq_true,Nat.ble_eq,Nat.ble_eq] at v
  unfold High
  omega

end

noncomputable section

theorem sparse_iff {c : Sparse} {n i w : ℕ} (g : enough n) (h : enough c.n)
    (hi : i < c.n) (hw : w < n) :
    row (sparse n c) i w ↔ ∃ j < len c i, elt n c i j = w := by
  change (rows c.n ⟨n,listing n c⟩ w).testBit i = true ↔ _
  rw [rows_bit (v := ⟨n,listing n c⟩) h g hw hi]
  simp only [listing,redOK,pow_eq,Nat.testBit_two_pow,decide_eq_true_iff]

theorem rollBack_bit {m l r i : ℕ} {v : Vec} (hr : r < l) (hi : i < v.n) (w : ℕ) :
    (rollBack m l v w).testBit (v.n*r+i) = row v i (retreat m r w) := by
  induction l generalizing r w with
  | zero => omega
  | succ l ih =>
    change (app (fun j => low v.n (v.f j)) w |||
      (app (rollBack m l v) (right m w) <<< v.n)).testBit (v.n*r+i) = _
    rw [ap,ap,Nat.testBit_or,Nat.testBit_shiftLeft]
    cases r with
    | zero =>
      rw [Nat.mul_zero,zero_add,lowbit _ hi,decide_eq_false (by omega),Bool.false_and,Bool.or_false]
      rfl
    | succ r =>
      rw [Nat.mul_succ,low_eq,Nat.testBit_mod_two_pow,decide_eq_false (by omega),
        Bool.false_and,Bool.false_or,decide_eq_true (by omega),Bool.true_and,
        show v.n*r+v.n+i-v.n=v.n*r+i by omega,ih (by omega)]
      change _ = row v i (retreat m r (app (right m) w))
      rw [ap]

theorem retreat_ok {m w : ℕ} (g : testTurns) (hm : 2 ≤ m) (h : m ≤ 10)
    (hw : w < cnt (m+1)) (r : ℕ) :
    retreat m r w < cnt (m+1) ∧ shift m r (retreat m r w) = w := by
  induction r generalizing w with
  | zero => exact ⟨hw,rfl⟩
  | succ r ih =>
    obtain ⟨a,b,_⟩ := back_ok g hm h hw
    obtain ⟨z,t⟩ := ih a
    change retreat m r (app (right m) w) < _ ∧
      app (left m) (shift m r (retreat m r (app (right m) w))) = w
    rw [ap,ap,t]
    exact ⟨z,b⟩

theorem from_roots {m i : ℕ} {x : Vec} (hi : i < x.n) (a : rounds m x) :
    ∃ j < (reps m x).n, ∃ r < m+1, offset m x*r+j = i := by
  rw [rounds,Bool.or_eq_true,Nat.beq_eq] at a
  unfold reps
  cases h : Nat.ble x.n 1
  · have e : x.n = offset m x * (m+1) := a.resolve_left (by rw [h]; decide)
    let d := offset m x
    have l : 0 < d := Nat.pos_of_ne_zero (by
      intro k
      change offset m x = 0 at k
      rw [k,zero_mul] at e
      omega)
    refine ⟨i%d,Nat.mod_lt _ l,i/d,(Nat.div_lt_iff_lt_mul l).mpr ?_,Nat.div_add_mod i d⟩
    rw [mul_comm]
    exact hi.trans_eq e
  exact ⟨i,hi,0,by omega,by simp⟩

theorem rot_row {m j r : ℕ} {x : Vec} (t : testTurns) (hm : 2 ≤ m) (h : m ≤ 9)
    (g : cycleTest m x) (hj : offset m x*r+j < x.n) {w : ℕ}
    (hw : w < cnt (m+1)) (a : row x j w) :
    row x (offset m x*r+j) (retreat m r w) := by
  induction r generalizing j w with
  | zero => rw [Nat.mul_zero,zero_add]; exact a
  | succ r ih =>
    rw [Nat.mul_succ] at hj
    rw [cycleTest,Bool.or_eq_true,Nat.beq_eq] at g
    have v := allOK (g.resolve_left (by omega)) hw
    simp only [ap] at v
    have z : row x (offset m x+j) (right m w) := by
      apply entails_bit v
      rw [lowbit _ (by omega : offset m x+j < x.n)]
      unfold wrap
      change (((x.f w <<< offset m x) ||| _ : ℕ).testBit (offset m x+j) = true)
      rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,
        decide_eq_true (by omega : offset m x ≤ offset m x+j),Bool.true_and,Nat.add_sub_cancel_left]
      exact .inl a
    rw [Nat.mul_succ,add_assoc]
    change row x _ (retreat m r (app (right m) w)) = true
    rw [ap]
    exact ih (j := offset m x+j) (by omega) (back_ok t hm (by omega) hw).1 z

theorem roots_ok {k I : ℕ} {s : Library} {v : Vec} (t : testTurns) (hk : 0 < k) (h : k ≤ 8)
    (c : ∀ j ≤ I, cycleTest (k+1) (s k j)) (g : checkRoot s k I v) :
    MeetAll (cnt (k+2)) v (cum s k I) := by
  rintro _ p ⟨l,hl,rfl⟩ u
  obtain ⟨j,hj,i,hi,rfl⟩ := in_sum.mp u
  simp only [checkRoot,Bool.or_eq_true,Nat.beq_eq,Bool.and_eq_true] at g
  have d := g.resolve_left (by omega)
  obtain ⟨b,hb,r,hr,e⟩ := from_roots hi (allOK d.1 hj)
  let a := (⟨v.n*(k+2),rollBack (k+1) (k+2) v⟩ : Vec)
  have z : v.n*r+l < a.n := by
    change _ < v.n*(k+2)
    rw [mul_comm v.n (k+2)]
    exact index_lt hr hl
  obtain ⟨w,hw,f,y⟩ := compare_ok d.2 (p := row a (v.n*r+l)) ⟨_,z,rfl⟩
    (q := row (s k j) b) (in_sum.mpr ⟨j,hj,⟨_,hb,rfl⟩⟩)
  refine ⟨_,(retreat_ok t (by omega : 2 ≤ k+1) (by omega) hw r).1,
    (rollBack_bit hr hl w).symm.trans f,?_⟩
  rw [← e]
  exact rot_row t (by omega) (by omega) (c j (by omega)) (e.trans_lt hi) hw y

theorem look_ok {m r : ℕ} {c : Sparse} {v : Vec} {p q : Row} (g : testTurns)
    (hm : 2 ≤ m) (h : m ≤ 10) (hr : r < m+1)
    (a : guarded (cnt (m+1)) c) (b : look m c v)
    (u : HasRow (Asks m r (sparse (cnt (m+1)) c)) p) (w : HasRow v q) :
    meet (cnt (m+1)) p q := by
  obtain ⟨i,hi,rfl⟩ := u
  obtain ⟨l,hl,rfl⟩ := w
  change i < c.n at hi
  simp only [guarded,Bool.and_eq_true] at a
  simp only [look,Bool.or_eq_true,Nat.beq_eq] at b
  have z := allOK (b.resolve_left (by omega)) hi
  have f := entails_bit (i := v.n*r+l) z (by
    rw [mask_eq,Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (index_lt hr hl))
  obtain ⟨j,hj,ok⟩ := redOK.mp f
  have u := allOK a.2 hi
  have t := allOK (f := fun j => Nat.ble (Nat.succ (elt (cnt (m+1)) c i j)) (cnt (m+1))) u hj
  have hw : elt (cnt (m+1)) c i j < cnt (m+1) := Nat.ble_eq.mp t
  rw [ap,rollBack_bit hr hl] at ok
  obtain ⟨d,e⟩ := retreat_ok g hm h hw r
  refine ⟨_,d,?_,ok⟩
  simp only [row,Asks,ap,e]
  exact (sparse_iff a.1.2 a.1.1 hi hw).mpr ⟨_,hj,rfl⟩

variable [Tables]

theorem gate_ok {k I : ℕ} {f : ℕ → ℕ → Sparse} (g : testTurns)
    (hk : 0 < k) (h : k ≤ 8) (a : gateCheck sx k I (f k I)) :
    GateOK (sparseLib f) k I := by
  intro p hp nz r hr i u q w
  simp only [gateCheck,Bool.and_eq_true] at a
  have b := allOK a.2 (Nat.lt_succ_of_le hp)
  simp only [gateAt,Bool.or_eq_true,Nat.beq_eq] at b
  exact look_ok g (by omega) (by omega) hr a.1 (b.resolve_left nz) u w

end

noncomputable section

theorem infs_ok {m n j : ℕ} {f : ℕ → ℕ} (h : (infs m n f).testBit j) :
    ∀ i < n, (f i).testBit j := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    change (f n &&& infs m n f).testBit j = true at h
    rw [Nat.testBit_and,Bool.and_eq_true] at h
    intro i hi
    rcases Nat.eq_or_lt_of_le (by omega : i ≤ n) with rfl|e
    · exact h.1
    exact ih h.2 i e

theorem reAim {m w : ℕ} (g : Ready) (p : flipsTwice) (hm : 2 ≤ m) (h : m ≤ 9)
    (hw : w < cnt (m+1)) (s : ℕ) (o : Bool) :
    undo m s o w < cnt (m+1) ∧ aimed (m+1) s o (undo m s o w) = w := by
  cases o
  · exact retreat_ok g.turn hm (by omega) hw s
  have u := (aim_ok g.turn g.flip hm h hw (by omega : 0 < m+1) true).1
  change app (opposite (m+1)) w < _ at u
  have z := allOK p (by omega : m+1-3 < 8)
  change every (cnt (m+1-3+3)) (fun t => Nat.beq (opposite (m+1-3+3)
    (opposite (m+1-3+3) t)) t) = true at z
  rw [Nat.sub_add_cancel (by omega : 3 ≤ m+1)] at z
  obtain ⟨a,b⟩ := retreat_ok g.turn hm (by omega) u s
  refine ⟨a,?_⟩
  change app (opposite (m+1)) (shift m s (retreat m s (app (opposite (m+1)) w))) = w
  rw [b,ap,ap]
  have q := allOK z hw
  exact Nat.eq_of_beq_eq_true q

theorem face_seen {m s i : ℕ} {o : Bool} {c : Sparse} {v : Vec}
    (g : Ready) (p : flipsTwice) (hm : 2 ≤ m) (h : m ≤ 9)
    (hs : s < m+1) (hi : i < v.n) (a : enough (cnt (m+1))) (b : enough c.n)
    (r : (faces m c v o).testBit (v.n*s+i)) :
    Contains (cnt (m+1)) (dihedral m (sparse (cnt (m+1)) c)) (row v i) := by
  obtain ⟨u,hu,f⟩ := redOK.mp r
  let t := withDir m s o (sparse (cnt (m+1)) c)
  refine ⟨row t u,in_sum.mpr ⟨s,hs,in_add.mpr ?_⟩,?_⟩
  · cases o
    · exact .inl ⟨u,hu,rfl⟩
    exact .inr ⟨u,hu,rfl⟩
  intro w hw e
  obtain ⟨hw',eq⟩ := reAim g p hm h hw s o
  simp only [row,t,withDir,ap] at e
  obtain ⟨j,hj,q⟩ := (sparse_iff a b hu hw').mp e
  have y := infs_ok f j hj
  rw [ap,q] at y
  have k := wheel_bit (m := m) (y := flipV m o v) hs hi (undo m s o w)
  change row (wheels m (m+1) (flipV m o v)) ((flipV m o v).n*s+i) (undo m s o w) = true at y
  rw [k] at y
  change (app v.f (aimed (m+1) s o (undo m s o w))).testBit i = true at y
  rw [eq,ap] at y
  exact y

theorem show_ok {m : ℕ} {c : Sparse} {v : Vec}
    (g : Ready) (p : flipsTwice) (hm : 2 ≤ m) (h : m ≤ 9) (u : showAll m c v) :
    covers (cnt (m+1)) (dihedral m (sparse (cnt (m+1)) c)) v := by
  simp only [showAll,Bool.and_eq_true] at u
  rintro _ ⟨i,hi,rfl⟩
  have r := entails_bit (i := i) u.2
    (by rw [mask_eq,Nat.testBit_two_pow_sub_one]; exact decide_eq_true hi)
  obtain ⟨s,hs,y⟩ := redOK.mp r
  rw [getbit _ _ hi] at y
  change ((faces m c v true ||| faces m c v false)).testBit (v.n*s+i) = true at y
  rw [Nat.testBit_or,Bool.or_eq_true] at y
  exact y.elim (face_seen g p hm h hs hi u.1.1 u.1.2) (face_seen g p hm h hs hi u.1.1 u.1.2)

end

noncomputable section

theorem matches_ok {n : ℕ} {x v : Vec} {i : ℕ} (hi : i < v.n)
    (a : enough n) (b : enough x.n) (h : (matchesOf n x v).testBit i) :
    Contains n x (row v i) := by
  obtain ⟨j,hj,h⟩ := redOK.mp h
  have q : (mask v.n).testBit i := by
    rw [mask_eq,Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hi
  refine ⟨row x j,⟨j,hj,rfl⟩,?_⟩
  intro w hw e
  let bad := fun w => mask v.n ^^^ v.f w
  have t : (low n (rows n x j)).testBit w := by
    rw [lowbit _ hw,rows_bit a b hj hw]
    exact e
  by_contra z
  have g : (bad (0+w)).testBit i := by
    simp only [bad,zero_add,Nat.testBit_xor]
    change ((mask v.n).testBit i ^^ row v i w) = true
    rw [q,Bool.eq_false_iff.mpr z]; rfl
  have r := val_live (hw.trans_le (ht n)) t g
  change (mask v.n ^^^ app (val bad (height n) 0) (low n (rows n x j))).testBit i = true at h
  rw [Nat.testBit_xor,ap,q,r] at h
  cases h

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 150000 in
theorem inversesChecked : inverses := by
  decide +kernel

theorem covered_dir {k I s i : ℕ} {o : Bool} {y z : Library} {v : Vec}
    (g : Ready) (p : flipsTwice) (hk : 0 < k) (h : k ≤ 8) (e : High k I)
    (hs : s < k+2) (hi : i < v.n) (a : enough (cnt (k+2)))
    (b : enough (larger y k I).n)
    (r : (matchesOf (cnt (k+2)) (larger y k I)
          (wheels (k+1) (k+2) (flipV (k+1) o v))).testBit (v.n*s+i)) :
    Contains (cnt (k+2)) (context y z k I) (row v i) := by
  have lt : v.n*s+i < (wheels (k+1) (k+2) (flipV (k+1) o v)).n := index_lt hs hi
  obtain ⟨d,A,f⟩ := matches_ok lt a b r
  obtain ⟨j,hj,u,hu,rfl⟩ := in_sum.mp A
  let t := withDir (k+1) s o (y k (I+j))
  refine ⟨row t u,in_sum.mpr ⟨j,hj,?_⟩,?_⟩
  · rw [show (Nat.ble 13 (k+I+j) || Nat.ble (k+2) (I+j)) = true by
      rw [Bool.or_eq_true,Nat.ble_eq,Nat.ble_eq]; unfold High at e; omega,cond_true]
    apply in_sum.mpr
    refine ⟨s,hs,in_add.mpr ?_⟩
    cases o
    · exact .inl ⟨u,hu,rfl⟩
    exact .inr ⟨u,hu,rfl⟩
  intro w hw a
  obtain ⟨hw',eq⟩ := reAim g p (by omega : 2 ≤ k+1) (by omega) hw s o
  simp only [row,t,withDir,ap] at a
  have Y := f _ hw' a
  have z := wheel_bit (m := k+1) (y := flipV (k+1) o v) hs hi (undo (k+1) s o w)
  change row (wheels (k+1) (k+2) (flipV (k+1) o v)) ((flipV (k+1) o v).n*s+i) _ = true at Y
  rw [z] at Y
  change (app v.f (aimed (k+2) s o (undo (k+1) s o w))).testBit i = true at Y
  rw [eq,ap] at Y
  exact Y

theorem large_ok {k I : ℕ} {y z : Library} {v : Vec}
    (g : Ready) (p : flipsTwice) (hk : 0 < k) (h : k ≤ 8) (e : High k I)
    (u : dirTest (k+1) (larger y k I) v) :
    covers (cnt (k+2)) (context y z k I) v := by
  simp only [dirTest,Bool.and_eq_true] at u
  rintro _ ⟨i,hi,rfl⟩
  have r := entails_bit (i := i) u.2
    (by rw [mask_eq,Nat.testBit_two_pow_sub_one]; exact decide_eq_true hi)
  obtain ⟨s,hs,w⟩ := redOK.mp r
  rw [getbit _ _ hi] at w
  have hbit (u v t : ℕ) : (Nat.lor u v).testBit t = (u.testBit t || v.testBit t) :=
    Nat.testBit_or ..
  rw [hbit,Bool.or_eq_true] at w
  exact w.elim (covered_dir g p hk h e hs hi u.1.1 u.1.2) (covered_dir g p hk h e hs hi u.1.1 u.1.2)

end

noncomputable section

theorem rear_row {m : ℕ} {x : Vec} {a : Row} (h : HasRow (rear m x) a) :
    ∃ j < m+1, ∃ p, HasRow x p ∧ a = fun w => p (retreat m j w) := by
  obtain ⟨i,hi,rfl⟩ := h
  change i < (m+1)*x.n at hi
  have pos : 0 < x.n := Nat.pos_of_mul_pos_left (by omega : 0 < (m+1)*x.n)
  have r := Nat.mod_lt i pos
  refine ⟨i/x.n,(Nat.div_lt_iff_lt_mul pos).mpr hi,_,⟨i%x.n,r,rfl⟩,?_⟩
  funext w
  have a := rollBack_bit (m := m) (v := x) ((Nat.div_lt_iff_lt_mul pos).mpr hi) r w
  rw [Nat.div_add_mod] at a
  exact a

theorem two_rows {m : ℕ} {x : Vec} {a : Row} (h : HasRow (directions m x) a) :
    ∃ j < m+1, ∃ o, ∃ p, HasRow x p ∧ a = fun w => p (undo m j o w) := by
  rcases in_add.mp h with r|⟨i,hi,rfl⟩
  · obtain ⟨j,hj,p,t,e⟩ := rear_row r
    exact ⟨j,hj,false,p,t,e⟩
  obtain ⟨j,hj,p,t,e⟩ := rear_row (x := x) (m := m) ⟨i,hi,rfl⟩
  refine ⟨j,hj,true,p,t,?_⟩
  funext w
  simp only [row,flipV,ap,cond_true,undo]
  exact congrFun e _

theorem dir_dom {k I c : ℕ} {y z : Library} {v : Vec}
    (e : High k I) (t : dom (cnt (k+2)) (directions (k+1) (larger y k I)) v c) :
    covers (cnt (k+2)) (context y z k I) v := by
  intro a ha
  obtain ⟨p,hp,h⟩ := dom_ok t a ha
  obtain ⟨s,hs,o,r,A,rfl⟩ := two_rows hp
  obtain ⟨j,hj,u,hu,rfl⟩ := in_sum.mp A
  refine ⟨_,in_sum.mpr ⟨j,hj,?_⟩,h⟩
  rw [show (Nat.ble 13 (k+I+j) || Nat.ble (k+2) (I+j)) = true by
    rw [Bool.or_eq_true,Nat.ble_eq,Nat.ble_eq]; unfold High at e; omega,cond_true]
  refine in_sum.mpr ⟨s,hs,in_add.mpr ?_⟩
  cases o
  · exact .inl ⟨u,hu,by funext w; simp only [row,withDir,ap]; rfl⟩
  exact .inr ⟨u,hu,by funext w; simp only [row,withDir,ap]; rfl⟩

end

noncomputable section

def Pin (m j w : ℕ) := ∃ t, Tip t ∧ Link 2 1 m t (state j) (state w)

theorem pinMove {m j a : ℕ} (hc : allCuts) (d : Bounds 2 m)
    (hj : j < cnt (m+1)) (h : a = 1 ∨ a = 0 ∧ Nat.beq (sig j) 0 = false) :
    place 2 j+a < cnt (2+m) ∧ Pin m j (place 2 j+a) := by
  have z : cnt 2 = 2 := by decide +kernel
  have u : cnt 3 = 4 := by decide +kernel
  have ha : a < span 2 j := by
    unfold span
    rw [z,u]
    cases Nat.beq (sig j) 0 <;> simp <;> omega
  obtain ⟨p,q,r⟩ := passage hc d hj ha
  have ne : skip 2 j + a ≠ 0 := by
    rcases h with rfl|⟨rfl,w⟩
    · omega
    rw [skip,w,cond_false,z]; omega
  exact ⟨q,_,tip_live (u:=Tip) (fun _ t => t) _ p ne,r⟩

def Pairing (n m i j w : ℕ) :=
  ∃ t, Pin m j t ∧ Link n 1 (m+1) (state i) (state t) (state w)

theorem operate {n m j a : ℕ} (hc : allCuts) (scan : pinTest)
    (d : Bounds n (m+1)) (hm : 2 ≤ m) (hj : j < cnt (m+1)) :
    (a < cnt (n+1) - cnt n → anchor n j + a < cnt (n+(m+1)) ∧
       Pairing n m (cnt n+a) j (anchor n j+a)) ∧
    (Nat.beq (sig j) 0 = false → a < cnt n → anchorB n j+a < cnt (n+(m+1)) ∧
       Pairing n m a j (anchorB n j+a)) := by
  obtain ⟨l,_,b,z⟩ := d
  have count : ∀ t < 10, cnt t ≤ cnt 9 := by decide +kernel
  have q := allOK scan (hj.trans_le (count _ (by omega)))
  simp only [Bool.and_eq_true,Bool.not_eq_true',Bool.or_eq_true] at q
  have f : Bounds 2 m := ⟨by omega,hm,by omega,.inr (by omega)⟩
  have d : Bounds n (m+1) := ⟨l,by omega,b,z⟩
  constructor
  · intro ha
    let e := cond (Nat.beq (sig j) 0) 1 0
    have h : e = 1 ∨ e = 0 ∧ Nat.beq (sig j) 0 = false := by
      unfold e; cases Nat.beq (sig j) 0 <;> simp
    obtain ⟨t,p⟩ := pinMove hc f hj h
    rw [show 2+m=m+1+1 by omega] at t
    obtain ⟨_,w,r⟩ := passage hc d t (by rw [span,q.1,cond_false]; exact ha
      : a < span n (place 2 j+e))
    rw [skip,q.1,cond_false] at r
    exact ⟨w,_,p,r⟩
  intro ne ha
  obtain ⟨t,p⟩ := pinMove (a := 1) hc f hj (.inl rfl)
  rw [show 2+m=m+1+1 by omega] at t
  have z := q.2.resolve_left (by rw [ne]; decide)
  obtain ⟨_,w,r⟩ := passage hc d t (by rw [span,z,cond_true]; exact ha
    : a < span n (place 2 j+1))
  rw [skip,z,cond_true,zero_add] at r
  exact ⟨w,_,p,r⟩

theorem four_ok {m : ℕ} {x : Vec} {u v w : Stock} (hc : allCuts) (d : Bounds 2 m)
    (h : ∀ t, Tip t → u t) (y : Gets (m+1) v (four x))
    (g : Combining 2 m u v w) : Gets (2+m) w x := by
  rintro _ ⟨j,hj,rfl⟩
  obtain ⟨a,ha,b,t⟩ := y _ ⟨j,hj,rfl⟩
  have z (r : ℕ) (hr : r = 1 ∨ r = 0 ∧ Nat.beq (sig a) 0 = false)
      (p : row x j (place 2 a+r)) : Hit (2+m) w (row x j) := by
    obtain ⟨s,l,f,q⟩ := pinMove hc d ha hr
    exact ⟨_,s,p,g (h l f) t q⟩
  simp only [row,four,ap] at b
  change ((_ ||| _ : Nat).testBit j) = true at b
  rw [Nat.testBit_or,Bool.or_eq_true] at b
  rcases b with b|b
  · exact z 1 (.inl rfl) b
  cases e : Nat.beq (sig a) 0
  · rw [e,cond_false] at b
    exact z 0 (.inr ⟨rfl,e⟩) b
  rw [e,cond_true,Nat.zero_testBit] at b
  cases b

end

noncomputable section

theorem disperse_bit {n m i j : ℕ} (x : ℕ) (hi : i < n) (hj : j < m) :
    (disperse n m x).testBit (m*i+j) = (decide (j=0) && x.testBit i) := by
  unfold disperse
  cases e : Nat.ble n.succ m
  · rw [cond_false,spread_bit x (by omega) (hi.trans_le (ht n)) hj]
    by_cases q : j=0 <;> simp [q]
  have l := Nat.ble_eq.mp e
  have a : low m 1 = 1 := by
    rw [low_eq,Nat.mod_eq_of_lt (one_lt_pow₀ (by decide) (by omega))]
  have b : low (m-1) (low n x) = low n x := by
    rw [low_eq,low_eq,Nat.mod_eq_of_lt ((Nat.mod_lt x (by positivity : 0 < 2^n)).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega)))]
  have f : scatter n m x = many m n 1 &&& many (m-1) n (low n x) := by
    change _ = (low m 1 * scaleA m n) &&& (low (m-1) (low n x) * scaleA (m-1) n)
    rw [a,b,one_mul]; rfl
  rw [cond_true,f,Nat.testBit_and,many_bit _ hi hj,bit_one]
  by_cases q : j = 0
  · subst j
    have r : m*i+0=(m-1)*i+i := by rw [Nat.sub_mul,one_mul]; have := Nat.le_mul_of_pos_left i (by omega : 0 < m); omega
    rw [r,many_bit _ hi (by omega : i < m-1),lowbit _ hi]
  simp [q]

theorem wholeProduct {m i j : ℕ} (r y : ℕ) (hj : j < m)
    (h : ∀ a ≤ i, ∀ b < m, b ≠ 0 → r.testBit (m*a+b) = false) :
    (r * low m y).testBit (m*i+j) = (r.testBit (m*i) && y.testBit j) := by
  induction i generalizing r
  all_goals
    have u : low m r = if r.testBit 0 then 1 else 0 := by
      apply Nat.eq_of_testBit_eq
      intro t
      by_cases t0 : t=0
      · subst t
        rw [lowbit _ (by omega : 0 < m)]
        cases r.testBit 0 <;> rfl
      have p : (low m r).testBit t = false := by
        by_cases l : t < m
        · rw [lowbit _ l]
          simpa only [Nat.mul_zero,zero_add] using h 0 (by omega) t l t0
        simp [low_eq,l]
      rw [p]
      split <;> simp [bit_one,t0]
    have l : low m r * low m y < 2^m := by
      rw [u]
      split
      · rw [one_mul,low_eq]; exact Nat.mod_lt _ (by positivity)
      simp
    have eq : r * low m y = 2^m * ((r >>> m) * low m y) + low m r * low m y := by
      rw [Nat.shiftRight_eq_div_pow,low_eq m r,← mul_assoc,← add_mul,Nat.div_add_mod]
    rw [eq,Nat.testBit_two_pow_mul_add _ l]
  case zero =>
      rw [Nat.mul_zero,zero_add,if_pos hj,u]
      cases e : r.testBit 0 <;> simp [lowbit _ hj]
  case succ i ih =>
      rw [Nat.mul_succ,if_neg (by omega),show m*i+m+j-m=m*i+j by omega,ih,Nat.testBit_shiftRight,add_comm m]
      intro a ha b hb ne
      rw [Nat.testBit_shiftRight,show m+(m*a+b)=m*(a+1)+b by rw [Nat.mul_succ]; omega]
      exact h _ (by omega) b hb ne

theorem merge_bit {n m i j : ℕ} {x y : ℕ} (hi : i < n) (hj : j < m) :
    (merge n m x y).testBit (m*i+j) = (x.testBit i && y.testBit j) := by
  change (disperse n m x * low m y).testBit (m*i+j) = _
  rw [wholeProduct _ _ hj]
  · have := disperse_bit x hi (by omega : 0 < m)
    simp at this
    rw [this]
  intro a ha b hb ne
  rw [disperse_bit x (ha.trans_lt hi) hb]; simp [ne]

end

noncomputable section

theorem left_entry {n m w i j : ℕ} {x y : Vec} (hc : allCuts) (d : Bounds n m)
    (hi : i < x.n) (hj : j < y.n) (hw : w < cnt (m+1))
    (g : row (pool n y x) (y.n*i+j) w) :
    ∃ p < cnt (n+1), ∃ q < cnt (n+m),
      row x i p ∧ row y j q ∧ Link n 1 m (state p) (state w) (state q) := by
  have h : (Nat.beq x.n 0 || Nat.beq y.n 0) = false :=
    Bool.eq_false_iff.mpr (fun e => by rw [Bool.or_eq_true,Nat.beq_eq,Nat.beq_eq] at e; omega)
  simp only [row,pool,h,cond_false,pmLeft,redOK] at g
  obtain ⟨a,ha,v⟩ := g
  simp only [ap] at v
  change (merge x.n y.n (x.f (skip n w+a)) (y.f (place n w+a))).testBit
    (y.n*i+j) = true at v
  rw [merge_bit hi hj,Bool.and_eq_true] at v
  obtain ⟨p,q,s⟩ := passage hc d hw ha
  exact ⟨_,p,_,q,v.1,v.2,s⟩

theorem pooled {n i j : ℕ} {x y : Vec}
    (hi : i < x.n) (hj : j < y.n) : y.n*i+j < (pool n y x).n := by
  have h : (Nat.beq x.n 0 || Nat.beq y.n 0) = false :=
    Bool.eq_false_iff.mpr (fun e => by rw [Bool.or_eq_true,Nat.beq_eq,Nat.beq_eq] at e; omega)
  rw [pool,h,cond_false]
  exact index_lt hi hj

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 150000 in
theorem positionsChecked : zone 11 chosenY := by
  decide +kernel

theorem poolL {n m : ℕ} {x y : Vec} {a b c : Stock} (hc : allCuts) (d : Bounds n m)
    (u : Gives (n+1) a x) (v : Gets (m+1) b (pool n y x))
    (g : Combining n m a b c) : Gets (n+m) c y := by
  rintro _ ⟨j,hj,rfl⟩
  obtain ⟨_,⟨i,hi,rfl⟩,f⟩ := u
  obtain ⟨w,hw,k,z⟩ := v _ ⟨_,pooled hi hj,rfl⟩
  obtain ⟨p,hp,q,hq,r,t,s⟩ := left_entry hc d hi hj hw k
  exact ⟨q,hq,t,g (f p hp r) z s⟩

end

noncomputable section

theorem pooledT {n m i j : ℕ} {x y : Vec} (L : Bool)
    (hi : i < x.n) (hj : j < y.n) : y.n*i+j < (poolT n m L y x).n := by
  have h : (Nat.beq x.n 0 || Nat.beq y.n 0) = false :=
    Bool.eq_false_iff.mpr (fun e => by rw [Bool.or_eq_true,Nat.beq_eq,Nat.beq_eq] at e; omega)
  rw [poolT,h,cond_false]
  exact index_lt hi hj

theorem left_T {n m w i j : ℕ} {x y : Vec} (hc : allCuts) (scan : pinTest)
    (d : Bounds n (m+1)) (hm : 2 ≤ m)
    (hi : i < x.n) (hj : j < y.n) (hw : w < cnt (m+1))
    (g : row (poolT n m true y x) (y.n*i+j) w) :
    ∃ p < cnt (n+1), ∃ q < cnt (n+(m+1)),
      row x i p ∧ row y j q ∧ Pairing n m p w q := by
  have h : (Nat.beq x.n 0 || Nat.beq y.n 0) = false :=
    Bool.eq_false_iff.mpr (fun e => by rw [Bool.or_eq_true,Nat.beq_eq,Nat.beq_eq] at e; omega)
  simp only [row,poolT,h,cond_false,cond_true,pmT,ap] at g
  change (_ ||| _ : Nat).testBit (y.n*i+j) = true at g
  rw [Nat.testBit_or,Bool.or_eq_true] at g
  rcases g with g|g
  · obtain ⟨a,ha,r⟩ := redOK.mp g
    change a < cnt (n+1)-cnt n at ha
    change (merge x.n y.n (x.f (cnt n+a)) (y.f (anchor n w+a))).testBit (y.n*i+j) = true at r
    rw [merge_bit hi hj,Bool.and_eq_true] at r
    obtain ⟨p,t⟩ := (operate hc scan d hm hw).1 ha
    exact ⟨_,by omega,_,p,r.1,r.2,t⟩
  cases e : Nat.beq (sig w) 0
  · rw [e,cond_false] at g
    obtain ⟨a,ha,r⟩ := redOK.mp g
    change (merge x.n y.n (x.f a) (y.f (anchorB n w+a))).testBit (y.n*i+j) = true at r
    rw [merge_bit hi hj,Bool.and_eq_true] at r
    obtain ⟨p,t⟩ := (operate hc scan d hm hw).2 e ha
    have q : ∀ l < 10, cnt l ≤ cnt (l+1) := by decide +kernel
    exact ⟨a,ha.trans_le (q n (by have := d.tot; omega)),_,p,r.1,r.2,t⟩
  rw [e,cond_true,Nat.zero_testBit] at g
  cases g

theorem right_T {n m w i j : ℕ} {x y : Vec} (hc : allCuts) (scan : pinTest)
    (d : Bounds n (m+1)) (hm : 2 ≤ m)
    (hi : i < x.n) (hj : j < y.n) (hw : w < cnt (n+1))
    (g : row (poolT n m false y x) (y.n*i+j) w) :
    ∃ p < cnt (m+1), ∃ q < cnt (n+(m+1)),
      row x i p ∧ row y j q ∧ Pairing n m w p q := by
  have h : (Nat.beq x.n 0 || Nat.beq y.n 0) = false :=
    Bool.eq_false_iff.mpr (fun e => by rw [Bool.or_eq_true,Nat.beq_eq,Nat.beq_eq] at e; omega)
  simp only [row,poolT,h,cond_false,pmU,redOK,ap] at g
  obtain ⟨p,hp,v⟩ := g
  cases e : Nat.ble (cnt n) w
  · have l : w < cnt n := Nat.lt_of_not_ge (fun a => by rw [Nat.ble_eq.mpr a] at e; cases e)
    cases f : Nat.beq (sig p) 0
    · rw [e,f] at v
      change (merge x.n y.n (x.f p) (y.f (anchorB n p+w))).testBit (y.n*i+j) = true at v
      rw [merge_bit hi hj,Bool.and_eq_true] at v
      obtain ⟨q,t⟩ := (operate hc scan d hm hp).2 f l
      exact ⟨p,hp,_,q,v.1,v.2,t⟩
    rw [e,f] at v
    change Nat.testBit 0 _ = true at v
    simp at v
  rw [e] at v
  have l := Nat.ble_eq.mp e
  change (merge x.n y.n (x.f p) (y.f (anchor n p+(w-cnt n)))).testBit (y.n*i+j) = true at v
  rw [merge_bit hi hj,Bool.and_eq_true] at v
  obtain ⟨q,t⟩ := (operate hc scan d hm hp).1 (by omega : w-cnt n < cnt (n+1)-cnt n)
  rw [Nat.add_sub_of_le l] at t
  exact ⟨p,hp,_,q,v.1,v.2,t⟩

def GlueT (n m : ℕ) (a b c : Stock) :=
  ∀ i j z, a (state i) → b (state j) → Pairing n m i j z → c (state z)

theorem paired {n m : ℕ} {a b c t u : Stock}
    (h : ∀ r, Tip r → t r) (g : Combining 2 m t b u)
    (l : Combining n (m+1) a u c) : GlueT n m a b c := by
  rintro i j z x y ⟨w,⟨r,p,q⟩,f⟩
  exact l x (g (h r p) y q) f

theorem twinL {n m : ℕ} {x y : Vec} {a b c : Stock} (hc : allCuts) (scan : pinTest)
    (d : Bounds n (m+1)) (hm : 2 ≤ m)
    (u : Gives (n+1) a x) (v : Gets (m+1) b (poolT n m true y x))
    (g : GlueT n m a b c) : Gets (n+(m+1)) c y := by
  rintro _ ⟨j,hj,rfl⟩
  obtain ⟨_,⟨i,hi,rfl⟩,f⟩ := u
  obtain ⟨w,hw,k,z⟩ := v _ ⟨_,pooledT true hi hj,rfl⟩
  obtain ⟨p,hp,q,hq,r,t,s⟩ := left_T hc scan d hm hi hj hw k
  exact ⟨q,hq,t,g p w q (f p hp r) z s⟩

theorem twinR {n m : ℕ} {x y : Vec} {a b c : Stock} (hc : allCuts) (scan : pinTest)
    (d : Bounds n (m+1)) (hm : 2 ≤ m)
    (u : Gives (m+1) b x) (v : Gets (n+1) a (poolT n m false y x))
    (g : GlueT n m a b c) : Gets (n+(m+1)) c y := by
  rintro _ ⟨j,hj,rfl⟩
  obtain ⟨_,⟨i,hi,rfl⟩,f⟩ := u
  obtain ⟨w,hw,k,z⟩ := v _ ⟨_,pooledT false hi hj,rfl⟩
  obtain ⟨p,hp,q,hq,r,t,s⟩ := right_T hc scan d hm hi hj hw k
  exact ⟨q,hq,t,g w p q z (f p hp r) s⟩

end

noncomputable section

theorem quick_ok {n : ℕ} {x y : Vec} {p q : Row}
    (g : quickC n x y) (a : HasRow x p) (b : HasRow y q) : meet n p q := by
  obtain ⟨i,hi,rfl⟩ := a
  obtain ⟨j,hj,rfl⟩ := b
  have e := entails_bit (i := y.n*i+j) g (by
    rw [mask_eq,Nat.testBit_two_pow_sub_one]; exact decide_eq_true (index_lt hi hj))
  obtain ⟨w,hw,v⟩ := redOK.mp e
  rw [merge_bit hi hj,Bool.and_eq_true] at v
  exact ⟨w,hw,v⟩

theorem Gives.matches {b : ℕ} {u : Stock} {x y : Vec} (g : Gives b u x)
    (h : cmp (cnt b) y x) : Gets b u y := by
  obtain ⟨q,hq,t⟩ := g
  intro p hp
  have f : meet (cnt b) p q := by
    unfold cmp at h
    dsimp only at h
    cases e : (Nat.ble y.n 4400 && Nat.ble 12 x.n &&
      Nat.ble (Nat.mul (cnt b) (Nat.mul x.n y.n)) 160000000) <;> rw [e] at h
    · exact compare_ok h hp hq
    cases l : Nat.ble x.n y.n <;> rw [l] at h
    · exact quick_ok h hp hq
    obtain ⟨w,hw,a,c⟩ := quick_ok h hq hp
    exact ⟨w,hw,c,a⟩
  obtain ⟨w,hw,z,v⟩ := f
  exact ⟨w,hw,z,t w hw v⟩

theorem term_hit {f : Project} {n m l : ℕ} {x y z : Vec} {a b c : Stock}
    (q : terminal f n m y x z) (u : Gives (n+1) a x) (v : Gives (m+1) b z)
    (left : Gets (m+1) b (f n m true y x) → Gets l c y)
    (right : Gets (n+1) a (f n m false y z) → Gets l c y) : Gets l c y := by
  by_cases hy : y.n = 0
  · exact fun _ w => (empty_refute w hy).elim
  have first {j : ℕ} {x : Vec} {u : Stock} (p : Gives j u x) : x.n ≠ 0 := by
    obtain ⟨_,a,_⟩ := p; exact empty_refute a
  simp only [terminal,Bool.or_eq_true,Nat.beq_eq,hy,first u,first v,false_or] at q
  cases h : Nat.ble (Nat.mul x.n (cnt m.succ)) (Nat.mul 2 (Nat.mul z.n (cnt n.succ))) <;> rw [h] at q
  · exact right (u.matches q)
  exact left (v.matches q)

end

noncomputable section

/-! Several projections can share a single multiplication.  The next
two lemmas prove separation of the blocks and identify each output bit. -/
theorem packet_bit {k m r t u : ℕ} (x y : ℕ) (ht : t < k)
    (fit : x * mask m < 2^k)
    (h : ∀ a ≤ u, low k (y >>> (k*a)) = low m (r >>> (m*a))) :
    (x*y).testBit (k*u+t) = (x*low m (r >>> (m*u))).testBit t := by
  induction u generalizing y r
  all_goals
    have z := h 0 (Nat.zero_le _)
    simp only [Nat.mul_zero,Nat.shiftRight_zero] at z
    have le : x * low k y < 2^k := by
      rw [z]
      apply lt_of_le_of_lt _ fit
      apply Nat.mul_le_mul_left
      rw [low_eq,mask_eq]
      have := Nat.mod_lt r (by positivity : 0 < 2^m)
      omega
    have e : x*y = 2^k*(x * (y >>> k)) + x * low k y := by
      rw [Nat.shiftRight_eq_div_pow,low_eq,← mul_assoc,mul_comm (2^k) x,mul_assoc,← mul_add,Nat.div_add_mod]
    rw [e,Nat.testBit_two_pow_mul_add _ le]
  case zero =>
    rw [Nat.mul_zero,zero_add,if_pos ht,z,Nat.mul_zero,Nat.shiftRight_zero]
  case succ u ih =>
    rw [Nat.mul_succ,if_neg (by omega),show k*u+k+t-k=k*u+t by omega,
      ih (r := r >>> m),← Nat.shiftRight_add,Nat.mul_succ,add_comm m]
    intro a ha
    rw [← Nat.shiftRight_add,← Nat.shiftRight_add,add_comm k,add_comm m,
      ← Nat.mul_succ,← Nat.mul_succ]
    exact h (a+1) (by omega)

theorem block_bit {n m h i j u : ℕ} (x y : ℕ) (hi : i < n) (hj : j < m) (hu : u < 2^h) :
    (joinBlock n m h x y).testBit (n*m*u+(m*i+j)) =
      (x.testBit i && y.testBit (m*u+j)) := by
  let k := n*m
  have mk : m ≤ k := Nat.le_mul_of_pos_left _ (by omega : 0<n)
  have fit : band n m x * mask m < 2^k := by
    have a : band n m x ≤ scaleA m n := Nat.and_le_right
    refine lt_of_le_of_lt (Nat.mul_le_mul_right _ a) ?_
    change mask (m*n) / mask m * mask m < _
    rw [geom,mask_eq,mul_comm m]; unfold k
    have := pow_pos (by decide : 0 < (2:ℕ)) (n*m)
    omega
  have lanes : ∀ a ≤ u, low k (spread h m k y >>> (k*a)) = low m (y >>> (m*a)) := by
    intro a ha
    apply Nat.eq_of_testBit_eq
    intro q
    by_cases t : q < k
    · rw [lowbit _ t,Nat.testBit_shiftRight,spread_bit y mk (ha.trans_lt hu) t,low_eq,
        Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
    simp [low_eq,t,show ¬ q < m by omega]
  change (band n m x * spread h m k y).testBit (k*u+(m*i+j)) = _
  rw [packet_bit _ _ (index_lt hi hj) fit lanes,wholeProduct _ _ hj]
  · have a : scaleA m n = many m n 1 := by
      change _ = low m 1 * scaleA m n
      rw [low_eq,Nat.mod_eq_of_lt (one_lt_pow₀ (by decide) (by omega)),one_mul]
    have q : (band n m x).testBit (m*i+0) = x.testBit i := by
      change (disperse n m x &&& scaleA m n).testBit _ = _
      rw [Nat.testBit_and,disperse_bit _ hi (by omega : 0 < m),a,many_bit 1 hi (by omega : 0 < m)]
      simp
    rw [Nat.add_zero] at q
    rw [q,Nat.testBit_shiftRight]
  intro a ha b hb ne
  change (disperse n m x &&& scaleA m n).testBit _ = _
  rw [Nat.testBit_and,disperse_bit x (ha.trans_lt hi) hb]
  simp [ne]

end

noncomputable section

theorem packed_entry {n m w i j b : ℕ} {x y : Vec} (hc : allCuts) (d : Bounds n m)
    (a : Aligned (cnt (n+m)) y b)
    (hi : i < x.n) (hj : j < y.n) (hw : w < cnt (n+1))
    (g : row (qpool b n m false y x) (y.n*i+j) w) :
    ∃ p < cnt (m+1), ∃ q < cnt (n+m),
      row x i p ∧ row y j q ∧ Link n 1 m (state w) (state p) (state q) := by
  have h : (Nat.beq x.n 0 || Nat.beq y.n 0) = false :=
    Bool.eq_false_iff.mpr (fun e => by rw [Bool.or_eq_true,Nat.beq_eq,Nat.beq_eq] at e; omega)
  simp only [row,qpool,h,cond_false,preR] at g
  let t := Nat.ble (cnt n) w
  let u := cond t (Nat.sub w (cnt n)) w
  let r := cond t (Nat.sub (cnt (n+1)) (cnt n)) (cnt n)
  have S : (cond t (chunksY n m x y b true) (chunksY n m x y b false)) =
      chunksY n m x y b t := by cases t <;> rfl
  change (get (x.n*y.n) _ u).testBit (y.n*i+j) = true at g
  rw [S,getbit _ _ (index_lt hi hj),chunksY,redOK] at g
  obtain ⟨p,hp,v⟩ := g
  have facts : u < span n p ∧ skip n p + u = w ∧
      (t == Nat.beq (sig p) 0) = false ∧ r = span n p := by
    unfold u r span skip t
    unfold u t at v
    cases f : Nat.ble (cnt n) w <;> cases c : Nat.beq (sig p) 0 <;> rw [f,c] at v
    · change Nat.testBit 0 _ = true at v; simp at v
    · have l : ¬ cnt n ≤ w := fun e => by rw [Nat.ble_eq.mpr e] at f; cases f
      exact ⟨show w < cnt n by omega,zero_add _,rfl,rfl⟩
    · have l := Nat.ble_eq.mp f
      exact ⟨show w-cnt n < cnt (n+1)-cnt n by omega,Nat.add_sub_of_le l,rfl,rfl⟩
    change Nat.testBit 0 _ = true at v; simp at v
  rw [facts.2.2.1,cond_false,ap] at v
  have ub : u < 2^(height r) := (show u<r by rw [facts.2.2.2]; exact facts.1).trans_le (ht r)
  change (joinBlock x.n y.n (height r) (x.f p) (b >>> (y.n*place n p))).testBit
      (x.n*y.n*u+(y.n*i+j)) = true at v
  rw [block_bit _ _ hi hj ub,Bool.and_eq_true,Nat.testBit_shiftRight,← add_assoc,← Nat.mul_add] at v
  obtain ⟨_,q,s⟩ := passage hc d hp facts.1
  rw [facts.2.1] at s
  exact ⟨_,hp,_,q,v.1,(a _ q _ hj).trans v.2,s⟩

theorem packedR {n m w : ℕ} {x y : Vec} {a b c : Stock} (hc : allCuts) (d : Bounds n m)
    (s : Aligned (cnt (n+m)) y w)
    (u : Gives (m+1) b x) (v : Gets (n+1) a (qpool w n m false y x))
    (g : Combining n m a b c) : Gets (n+m) c y := by
  rintro _ ⟨j,hj,rfl⟩
  obtain ⟨_,⟨i,hi,rfl⟩,f⟩ := u
  have l : y.n*i+j < (qpool w n m false y x).n := by
    have h : (Nat.beq x.n 0 || Nat.beq y.n 0) = false :=
      Bool.eq_false_iff.mpr (fun e => by rw [Bool.or_eq_true,Nat.beq_eq,Nat.beq_eq] at e; omega)
    rw [qpool,cond_false,h,cond_false]
    exact index_lt hi hj
  obtain ⟨r,hr,k,z⟩ := v _ ⟨_,l,rfl⟩
  obtain ⟨p,hp,q,hq,t,e,j'⟩ := packed_entry hc d s hi hj hr k
  exact ⟨q,hq,e,g z (f p hp t) j'⟩

end

noncomputable section

variable [Tables]

structure Transfers : Prop where
  pin : pinTest
  back : ∀ {k i}, 0 < k → k ≤ 8 → 12 < k+i → k+i ≤ 17 → i < k+2 → backSeed k i
  branches : ∀ {k i}, 0 < k → k ≤ 8 → 12 < k+i → k+i ≤ 17 → allArms sx sy k i
  ends : ∀ {k i}, 0 < k → k ≤ 8 → 9 < k+i → k+i ≤ 17 → endings sx sy k i
  rowQ : ∀ {k i}, 0 < k → k ≤ 8 → 9 < k+i → k+i ≤ 17 → checkQ k i
  rowN : ∀ {k i}, 0 < k → k ≤ 8 → 9 < k+i → k+i ≤ 17 → checkN k i

end

noncomputable section
variable [Tables]

theorem coverMark {k i s a r : ℕ} (hr : r < (sy k i).n)
    (f : (role k i s).testBit ((sy k i).n*a+r)) :
    s = turnBy k (selected k i a) := by
  let n := (sy k i).n
  obtain ⟨j,_,h⟩ := redOK.mp f
  change (bif Nat.beq (turnBy k (selected k i j)) s then mask n <<< (n*j) else 0).testBit
    (n*a+r) = true at h
  cases e : Nat.beq (turnBy k (selected k i j)) s <;> rw [e] at h
  · change Nat.testBit 0 _ = true at h; simp at h
  rw [cond_true,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_iff,
    mask_eq,Nat.testBit_two_pow_sub_one,decide_eq_true_iff] at h
  have ja : j = a := by
    change r < n at hr
    rcases lt_trichotomy j a with p|p|p
    · have t := Nat.mul_le_mul_left n p; rw [Nat.mul_succ] at t; omega
    · exact p
    have t := Nat.mul_le_mul_left n p; rw [Nat.mul_succ] at t; omega
  subst j
  exact (Nat.beq_eq.mp e).symm

theorem active {k i w r a : ℕ} (hr : r < (sy k i).n) (ha : a < links k i)
    (g : row (liveKey k i) ((sy k i).n*a+r) w) :
    row (growY (k+1) (turnBy k (selected k i a)) (sy k i)) r w := by
  let b := k+2
  let v := sy k i
  let u := wheels (k+1) b v
  let c := closeId b w
  let f := fun t => red b fun s =>
    Nat.land (role k i s) (many v.n (links k i) (get v.n (app u.f t) s))
  change (pick f c).testBit (v.n*a+r) = true at g
  obtain ⟨ne,t⟩ := pick_ok g
  obtain ⟨s,hs,h⟩ := redOK.mp t
  change (role k i s &&& many v.n (links k i) (get v.n (app u.f c) s)).testBit
    (v.n*a+r) = true at h
  rw [Nat.testBit_and,Bool.and_eq_true,many_bit _ ha hr,getbit _ _ hr,ap] at h
  have e := coverMark hr h.1
  have q := (wheel_bit (m := k+1) hs hr c).symm.trans h.2
  rw [e] at q
  simp only [row,growY,ap]
  rw [show Nat.beq (closeId (k+1).succ w) 0 = false from
    Bool.eq_false_iff.mpr (fun e => ne (Nat.beq_eq.mp e)),cond_false]
  exact q

theorem ask_back {k i t p : ℕ} {u : Stock} (h : backSeed k i) (a : ChooseY k i t p)
    (z : Gets (k+3) u (spokes sy k i p)) :
    Gets (k+3) u (growY (k+1) (turnBy k t) (sy k i)) := by
  obtain ⟨_,_,_,j,hj,ha,eq⟩ := a
  let v := sy k i
  rintro _ ⟨r,hr,rfl⟩
  change r < v.n at hr
  let n := v.n
  have len : n*j+r < (spokes sy k i p).n := by
    simp only [spokes,ap,unSpokes]
    change v.n*j+r < v.n*steps k i p
    rw [mul_comm v.n (steps ..)]
    exact index_lt hj hr
  obtain ⟨w,hw,f,g⟩ := z _ ⟨_,len,rfl⟩
  simp only [spokes,ap,unSpokes,row] at f
  change ((trk k i).f w >>> (n*beginAt k i p)).testBit (n*j+r) = true at f
  rw [Nat.testBit_shiftRight,← add_assoc,← Nat.mul_add] at f
  obtain ⟨_,c⟩ := Bool.and_eq_true_iff.mp h
  have r' := allOK c hw
  simp only [ap] at r'
  have il : n*(beginAt k i p+j)+r < (liveKey k i).n := by
    change n*_+r < n*links k i
    rw [mul_comm n (links ..)]
    exact index_lt ha hr
  have y := entails_bit (i := n*(beginAt k i p+j)+r) r' (by rw [lowbit _ il]; exact f)
  refine ⟨w,hw,?_,g⟩
  rw [← eq]
  exact active hr ha y

theorem Queries.take {k i I : ℕ} {u : Stock} (c : Transfers) (hk : 0 < k) (m : k ≤ 8)
    (a : Queries k i u) (b : i ≤ I) (l : 9 < k+I) (h : k+I ≤ 17) :
    Gets (k+2) u (addVec (seedF sx sy k I) (forwardLeft sx fq k I)) :=
  (a _ b l h).weaken (lined_ok (c.rowQ hk m l h))

theorem Answers.take {k i I : ℕ} {u : Stock} (c : Transfers) (hk : 0 < k) (m : k ≤ 8)
    (a : Answers k i u) (b : i ≤ I) (l : 9 < k+I) (h : k+I ≤ 17) :
    Gets (k+2) u (need sx sy k I) :=
  (a _ b l h).weaken (lined_ok (c.rowN hk m l h))

theorem Queries.arm {k i I a j : ℕ} {u : Stock} (c : Transfers) (hk : 0 < k)
    (m : k+a ≤ 8) (q : Queries k i u) (b : i ≤ I) (l : 9 < k+I) (h : k+I+a+j < 17) :
    Gets (k+2) u (arm sx sy k I a j) := by
  apply (q.take c hk (by omega) b l (by omega)).smaller
  intro p hp
  apply in_add.mpr
  left
  apply in_add.mpr
  right
  apply in_sum.mpr
  refine ⟨a,show a < 9-k by omega,?_⟩
  apply in_sum.mpr
  exact ⟨j,show j < 17-(k+I+a) by omega,hp⟩

end

noncomputable section
variable [Tables]

theorem ask_join {a b c : Stock} {k l i j : ℕ}
    (hc : allCuts) (e : Transfers) (hk : 0 < k) (hl : 0 < l) (bound : k+l ≤ 8)
    (us : k+i ≤ 9 → Stocks sx k i a) (u : Answers k i a)
    (vs : l+j ≤ 9 → Chains l j b) (v : Queries l j b)
    (g : Combining (k+1) (l+1) a b c) : Queries (k+l) (i+j) c := by
  intro I hI low high
  have d : Bounds (k+1) (l+1) := ⟨by omega,by omega,by omega,.inl (by omega)⟩
  rw [show k+l+2 = k+1+(l+1) by omega]
  have ps : Aligned (cnt (k+1+(l+1))) (fq (k+l) I) (payload (k+l) I) := by
    rw [show k+1+(l+1)=k+l+2 by omega]
    exact alignQ _ _
  by_cases st : k+i ≤ 9
  · obtain ⟨h,hh,x⟩ := us st
    by_cases big : 9 < l+(I-h)
    · apply poolL hc d x _ g
      apply (v.take e hl (by omega) (by omega) big (by omega)).smaller
      intro p hp
      apply in_add.mpr
      right
      apply in_sum.mpr
      refine ⟨k-1,show k-1 < 8-l by omega,?_⟩
      rw [show (k-1).succ = k by omega]
      apply in_sum.mpr
      refine ⟨h,show h < 18-(l+(I-h)+k) by omega,?_⟩
      obtain ⟨q,hq,_⟩ := x
      have nz := empty_refute hq
      simp only [show Nat.beq (sx k h).n 0 = false from
        Bool.eq_false_iff.mpr (fun t => nz (Nat.beq_eq.mp t)),cond_false,ap,
        show Nat.add l k = k+l from add_comm l k,
        show Nat.add (I-h) h = I from Nat.sub_add_cancel (by omega)]
      exact hp
    have z := (vs (by omega)).short (by omega : j ≤ I-h) (by omega)
    have f := e.ends (by omega) bound low high
    rw [endings,Bool.or_eq_true,Nat.beq_eq] at f
    rcases f with r|r
    · exact fun _ hq => (empty_refute hq r).elim
    have t := allOK r (by omega : k-1 < k+l-1)
    dsimp only at t
    rw [show (k-1).succ = k by omega] at t
    have w := allOK t (by omega : h < I.succ)
    have a₁ : Nat.sub (k+l) k = l := Nat.add_sub_cancel_left k l
    have a₂ : Nat.ble (Nat.add l (Nat.sub I h)) 9 = true := Nat.ble_eq.mpr (le_of_not_gt big)
    have a₃ : Nat.ble (Nat.add k h) 9 = true := Nat.ble_eq.mpr (by omega : k+h ≤ 9)
    simp only [a₁,a₂,a₃,Bool.and_self,cond_true,pairAt] at w
    exact term_hit w x z (fun t => poolL hc d x t g) (fun t => packedR hc d ps z t g)
  obtain ⟨n,hn,f⟩ := (vs (by omega)).thin (by omega)
  apply packedR hc d ps f _ g
  apply (u.take e hk (by omega) (by omega : i ≤ I-n) (by omega) (by omega)).smaller
  intro p hp
  apply in_add.mpr
  right
  apply in_sum.mpr
  refine ⟨l-1,show l-1 < 8-k by omega,?_⟩
  rw [show (l-1).succ = l by omega]
  apply in_sum.mpr
  refine ⟨n,show n < 18-(k+(I-n)+l) by omega,?_⟩
  rw [show Nat.add (I-n) n = I from Nat.sub_add_cancel (by omega)]
  exact hp

theorem ask_one {k i : ℕ} {u : Stock} (e : Transfers) (p : 0 < k) (h : k ≤ 8)
    (g : Answers k i u) : Queries k i u := by
  intro I b l r
  exact (g.take e p h b l r).smaller (fun _ t => in_add.mpr (.inl t))

end

noncomputable section
variable [Tables]

def Reach (P : Judge) :=
  ∀ {k i u}, 0 < k → k ≤ 8 → P (.strip k i) u → Queries k i u

theorem get_arm {k i a j K I : ℕ} {u : Stock} (e : Transfers) (q : Queries k i u)
    (hk : 0 < k) (sum : a+k=K) (small : K ≤ 8)
    (low : 9 < k+(I-j-1)) (le : i+j<I) (hi : K+I ≤ 17) (b : I<K+2) :
    Gets (k+2) u (addVec
      (cond (Nat.ble a k) (cond (Nat.beq a 0) (cond (Nat.beq j 0)
        (four (spokes sy K I a)) empty)
        (poolT (a+1) (k+1) true (spokes sy K I a) (fx a j))) empty)
      (cond (Nat.ble k a)
        (poolT (k+1) (a+1) false (spokes sy K I k) (fx a j)) empty)) := by
  have t := q.arm e hk (by omega : k+a ≤ 8) (by omega) low
    (by omega : k+(I-j-1)+a+j < 17)
  simp only [arm,show Nat.add a k = K from sum,show (Nat.add (I-j-1) j).succ = I by
    change (I-j-1)+j+1=I; omega,show Nat.ble (Nat.add K 2) I = false from
      Bool.eq_false_iff.mpr (fun h => (not_le_of_gt b) (Nat.ble_eq.mp h)),cond_false] at t
  exact t

theorem via_pair {P : Judge} {k p q l r I : ℕ} {a b c : Stock}
    (hc : allCuts) (e : Transfers) (x : Within P) (y : Reach P)
    (hp : 0 < p) (hq : 0 < q) (sum : p+q=k) (half' : p ≤ half k)
    (m : k ≤ 8) (le : l+r < I) (low : 12 < k+I) (hi : k+I ≤ 17) (bound : I < k+2)
    (u : P (.strip p l) a) (v : P (.strip q r) b)
    (g : GlueT (p+1) (q+1) a b c) : Gets (k+3) c (spokes sy k I p) := by
  have d : Bounds (p+1) (q+1+1) :=
    ⟨by omega,by omega,by omega,.inr (by change p ≤ k/2 at half'; omega)⟩
  have hq' : 2 ≤ q+1 := by omega
  have hb : p ≤ q := by change p ≤ k/2 at half'; omega
  rw [show k+3 = p+1+(q+1+1) by omega]
  by_cases small : p+l ≤ 9
  · obtain ⟨j,hj,z⟩ := (x hp (by omega) (.inl (by omega)) u).thin (by omega)
    by_cases other : 9 < q+(I-j-1)
    · have t := get_arm e (y hq (by omega) v) hq sum m other (by omega) hi bound
      rw [Nat.ble_eq.mpr hb,cond_true,show Nat.beq p 0 = false from
        Bool.eq_false_iff.mpr (fun f => hp.ne' (Nat.beq_eq.mp f)),cond_false] at t
      exact twinL hc e.pin d hq' z (t.smaller (fun _ z => in_add.mpr (.inl z))) g
    have r' := (x hq (by omega) (.inl (by omega)) v).short (by omega : r ≤ I-j-1) (by omega)
    have t := e.branches (by omega) m low hi
    rw [allArms,Bool.or_eq_true,Nat.ble_eq] at t
    have w := allOK (t.resolve_left (not_le_of_gt bound)) (by omega : p-1 < half k)
    rw [show (p-1).succ = p by omega,closeArm] at w
    simp only [Bool.or_eq_true,Nat.beq_eq] at w
    rcases w with w|w
    · exact fun _ z => (empty_refute z w).elim
    have r₁ := allOK w (by omega : j < I)
    simp only [show Nat.sub k p = q by change k-p=q; omega,
      show Nat.sub I j.succ = I-j-1 by change I-(j+1)=I-j-1; omega,
      show Nat.ble (Nat.add q (I-j-1)) 9 = true from Nat.ble_eq.mpr (le_of_not_gt other),
      show Nat.ble (Nat.add p j) 9 = true from Nat.ble_eq.mpr (by omega : p+j ≤ 9),
      Bool.and_self,cond_true] at r₁
    exact term_hit r₁ z r' (fun t => twinL hc e.pin d hq' z t g) (fun t => twinR hc e.pin d hq' r' t g)
  obtain ⟨j,hj,z⟩ := (x hq (by omega) (.inl (by omega)) v).thin (by omega)
  have t := get_arm (j := j) e (y hp (by omega) u) hp (by omega : q+p=k) m
    (by omega) (by omega) hi bound
  rw [Nat.ble_eq.mpr hb,cond_true] at t
  exact twinR hc e.pin d hq' z (t.smaller (fun _ z => in_add.mpr (.inr z))) g

theorem via_fork {P : Judge} {k p i I : ℕ} {u : Stock}
    (hc : allCuts) (e : Transfers) (x : Within P) (y : Reach P)
    (hp : p < k) (half' : p ≤ half k)
    (m : k ≤ 8) (le : i < I) (low : 12 < k+I) (hi : k+I ≤ 17) (bound : I < k+2)
    (sub : Fork P p (k-p) i u) : Gets (k+3) u (spokes sy k I p) := by
  obtain ⟨l,r,t,b,c,eq,tip,v,g,w⟩ := sub
  rcases w with ⟨rfl,rfl,rfl⟩|⟨hl,a,z,f⟩
  · have t := get_arm (j:=0) e (y (by omega) (by omega) v) (by omega)
      (by omega : 0+(k-0)=k) m (by omega) (by omega) hi bound
    rw [show Nat.ble 0 (k-0) = true from Nat.ble_eq.mpr (by omega),cond_true,
      show Nat.beq 0 0 = true from rfl,cond_true,cond_true] at t
    rw [show k+3=2+(k-0+1) by omega]
    exact four_ok hc ⟨by omega,by omega,by omega,.inr (by omega)⟩ tip
      (t.smaller (fun _ z => in_add.mpr (.inl z))) g
  exact via_pair hc e x y hl (by omega) (by omega) half' m (by omega) low hi bound z v
    (paired tip g f)

theorem high_cap {k i : ℕ} {u : Stock} {P : Judge}
    (g : Ready) (p : flipsTwice) (h : 0 < k) (m : k ≤ 8) (e : Transfers)
    (pat : Patterns) (x : Within P) (y : Reach P) (br : Branch P k i u) :
    Big sy k (i+1) u := by
  intro I li b c mode
  apply allDir_of
  intro j hj o
  have pair := br I li j hj o
  rcases le_or_gt (k+2) I with le|le
  · obtain ⟨w,z,a⟩ := pair.1 le
    have t := (y (by omega) (by omega) z).take e (by omega) (by omega)
      (by omega : i ≤ I-1) (by omega) (by omega)
    apply grow_ok g p (by omega) (by omega) (by omega) hj a
    apply t.smaller
    intro f hf
    apply in_add.mpr
    left
    apply in_add.mpr
    left
    rw [show Nat.ble (k+1) (I-1) = true from Nat.ble_eq.mpr (by omega),
      show Nat.ble 2 (k+1) = true from Nat.ble_eq.mpr (by omega),Bool.and_self,cond_true,
      show Nat.sub (k+1) 1 = k from rfl,show (I-1).succ = I by omega]
    exact hf
  obtain ⟨t,l,w,_,hl,r,z,a⟩ := pair.2 le _ (pat h m b le)
  have low := mode.resolve_right (not_le_of_gt le)
  exact grow_ok g p (by omega) (by omega) (turn_lt _ _) hj a
    (ask_back (e.back h m low c le) r (via_fork g.cut e x y hl r.1 m li low c le z))

end

noncomputable section
variable [Tables]

/-! The finite assertions used by the induction.  For a boundary
of size k + 2, we propagate requirements up to k + i = 17.  At k + i = 10
they can be compared directly with the small tables.  At 11 and 12
the intermediate cases use sparse rows and the fork checks. -/
structure Evidence (z : Library) : Prop where
  ready : Ready
  inv : inverses
  tw : flipsTwice
  low : Checked
  tr : Transfers
  pat : Patterns
  atom : tipRow (sx 1 0)
  tiny : ∀ I, 10 < 1+I → 1+I ≤ 17 →
      compareCols (cnt 3) (dihedral 2 (sy 1 I)) (sx 1 0)
  gates : ∀ k, 0 < k → k ≤ 8 →
    ∀ I, 10 < k+I → k+I ≤ 17 → ¬ High k I → GateOK z k I
  base : ∀ k, 0 < k → k ≤ 8 →
    ∀ I, k+I = 10 → MeetAll (cnt (k+2)) (nd k I) (cum sx k I)
  projection : ∀ k, 0 < k → k ≤ 8 →
    ∀ I, 10 < k+I → k+I ≤ 17 → covers (cnt (k+2)) (context sy z k I) (nd k I)

structure Sol (s y z : Library) (k i : ℕ) (u : Stock) : Prop where
  rows : Small k i → Stocks s k i u
  far : Big y k i u
  near : Middle z k i u

def Scheme (z : Library) : Kind → Stock → Prop
  | .solid b i, u => b-2 ≤ 8 → Sol sx sy z (b-2) i u
  | .strip k i, u => k ≤ 8 → (Small k i → Chains k i u) ∧ Queries k i u

theorem Scheme.sol {z : Library} {k i : ℕ} {u : Stock}
    (h : Scheme z (.solid (k+2) i) u) (b : k ≤ 8) : Sol sx sy z k i u := by
  simp only [Scheme,Nat.add_sub_cancel] at h
  exact h b

theorem Sol.ans {z : Library} {k i : ℕ} {u : Stock} (e : Evidence z)
    (a : Sol sx sy z k i u) (p : 0 < k) (m : k ≤ 8) : Answers k i u :=
  to_answer a.far a.near (fun h => a.rows (.inl h))
    (e.base k p m) (e.projection k p m)

theorem scheme_ok {z : Library} (e : Evidence z) : Rules (Scheme z) := by
  have x : Within (Scheme z) := fun _ m b a => (a m).1 b
  have y : Reach (Scheme z) := fun _ m a => (a m).2
  constructor
  · intro u h _
    have t := tip_row e.atom h
    exact ⟨fun _ => t,tip_high t e.tiny,fun _ _ _ _ g => (g (.inr (by omega))).elim⟩
  · intro k i u hk br
    simp only [Scheme,Nat.add_sub_cancel]
    intro m
    exact ⟨fun b => stock_cap e.ready e.inv e.low hk m b x br,
      high_cap e.ready e.tw hk m e.tr e.pat x y br,
      mid_cap e.ready e.inv e.tw hk m e.pat (e.gates k hk m) x br⟩
  · intro k i u hk a m
    have t := a.sol m
    exact ⟨fun h => Stocks.lone e.low hk m (t.rows h),ask_one e.tr hk m (t.ans e hk m)⟩
  intro k j i n u v w hk hj a b c h
  have d := a.sol (by omega)
  have f := b (by omega : j ≤ 8)
  constructor
  · intro p
    unfold Small at p
    exact chain_join e.ready.cut e.low hk hj h (by omega) (d.rows (.inl (by omega)))
      (f.1 (.inl (by omega))) c
  exact ask_join e.ready.cut e.tr hk hj h (fun _ => d.rows (.inl (by omega)))
    (d.ans e hk (by omega)) (fun _ => f.1 (.inl (by omega))) f.2 c

end

noncomputable section

def startFits (x y : Vec) :=
  (0 < y.n) ∧ ∀ i : Fin x.n, ∀ w : Fin (cnt 4), row y 0 w →
    ∃ j : Fin (cnt 4), row x i j ∧ finalOK (word j) (word w)

def three : Vec := ⟨3,fun w => cond (Nat.beq w 0) 0 (pow (w-1))⟩
def oneFits (y : Vec) := 0 < y.n ∧ row y 0 0 = false

def twoFits (x y z : Vec) :=
  let v := crossVec 2 y z
  ∀ i : Fin x.n, ∀ j : Fin v.n, ∀ h : Fin 4,
    ∃ a : Fin (cnt 4), ∃ b : Fin (cnt 4),
      row x i a ∧ row v j b ∧ finalOK (word a) (word (shift 3 h b))

structure Endpoints (s y : Library) : Prop where
  yes : startFits (cum s 2 1) (y 2 15)
  one : oneFits (y 1 15)
  a : twoFits (cum s 2 1) (cum s 1 6) three
  b : twoFits (cum s 2 1) three (cum s 1 6)
  c : twoFits (cum s 2 1) (cum s 1 8) (cum s 1 8)

theorem base_get {m : ℕ} {u : Stock} {y : Vec} (h : AllDirs m u y) :
    Gets (m+1) u y := by
  apply h.smaller
  rintro _ ⟨i,hi,rfl⟩
  apply in_sum.mpr
  refine ⟨0,by omega,in_add.mpr (.inl ⟨i,hi,?_⟩)⟩
  funext w
  simp only [row,withDir,ap]
  rfl

theorem Sol.tiny {s y z : Library} {i : ℕ} {u : Stock} (a : Sol s y z 1 i u)
    (v : i ≤ 15) (q : oneFits (y 1 15)) : Gives 3 u three := by
  obtain ⟨w,hw,b,c⟩ := base_get (a.far 15 v (by decide) (by decide) (.inl (by decide))) _
    ⟨0,q.1,rfl⟩
  have w0 : 0 < w := Nat.pos_of_ne_zero (fun h => by rw [h,q.2] at b; cases b)
  have wl : w < 4 := hw
  refine ⟨_,⟨w-1,show w-1 < 3 by omega,rfl⟩,?_⟩
  intro j _ e
  by_cases j0 : j = 0
  · subst j; simp [row,three] at e
  have f : Nat.beq j 0 = false := Bool.eq_false_iff.mpr (fun h => j0 (Nat.eq_of_beq_eq_true h))
  simp only [row,three,f,cond_false,pow_eq,Nat.testBit_two_pow,decide_eq_true_iff] at e
  rwa [show j=w by omega]

theorem Sol.capped {s y z : Library} {k i I : ℕ} {u : Stock} (a : Sol s y z k i u)
    (h : i ≤ I) (b : k+I ≤ 10) : Gives (k+2) u (cum s k I) :=
  (Stocks.gives.mp (a.rows (.inl (by omega)))).enlarge (fun _ hp => cum_mono hp h)

theorem two_ok {x y z : Vec} {u v w : Stock} {r : ℕ}
    (g : Ready) (p : twoFits x y z) (h : r < 4)
    (a : Gives 4 u x) (b : Gives 3 v y) (c : Gives 3 w z) :
    ∃ f l t q s, u f ∧ v l ∧ w t ∧ Link 2 1 2 l t q ∧ Spin 4 r q s ∧ Fit f s := by
  let out := fun q => ∃ l t, v l ∧ w t ∧ Link 2 1 2 l t q
  have step : Combining 2 2 v w out := fun x y z => ⟨_,_,x,y,z⟩
  obtain ⟨_,⟨i,hi,rfl⟩,e⟩ := a
  obtain ⟨_,⟨j,hj,rfl⟩,o⟩ := cross_ok g.cut ⟨by decide,by decide,by decide,by decide⟩ b c step
  obtain ⟨d,k,di,kj,f⟩ := p ⟨i,hi⟩ ⟨j,hj⟩ ⟨r,h⟩
  obtain ⟨l,t,u₀,v₀,y₀⟩ := o k k.isLt kj
  exact ⟨_,l,t,_,_,e d d.isLt di,u₀,v₀,y₀,
    (shift_ok (m := 3) g.turn (by decide) (by decide) k.isLt h).2,final_ok f⟩

variable [Tables]

theorem finish {z : Library} (g : Evidence z) (h : Endpoints sx sy) : Book := by
  have sol {k i : ℕ} {u : Stock} (q : Valid (.solid (k+2) i) u) (b : k ≤ 8) :
      Sol sx sy z k i u := (q _ (scheme_ok g)).sol b
  have square {u : Stock} (a : Valid (.solid 4 1) u) : Gives 4 u (cum sx 2 1) :=
    (sol (k := 2) a (by decide)).capped le_rfl (by decide)
  constructor
  · intro u v i a b hi
    obtain ⟨_,⟨j,hj,rfl⟩,q⟩ := square a
    have r := (sol (k := 2) b (by decide)).far 15 hi (by decide) (by decide) (.inl (by decide))
    obtain ⟨w,hw,f,c⟩ := base_get r _ ⟨0,h.yes.1,rfl⟩
    obtain ⟨l,k,z⟩ := h.yes.2 ⟨j,hj⟩ ⟨w,hw⟩ f
    exact ⟨_,_,q l l.isLt k,c,final_ok z⟩
  intro u v w i j r a b c hi hr
  have p := sol (k := 1) b (by decide)
  have d := sol (k := 1) c (by decide)
  by_cases l : i ≤ 6
  · exact two_ok g.ready h.a hr (square a) (p.capped l (by decide)) (d.tiny (by omega) h.one)
  by_cases t : j ≤ 6
  · exact two_ok g.ready h.b hr (square a) (p.tiny (by omega) h.one) (d.capped t (by decide))
  exact two_ok g.ready h.c hr (square a) (p.capped (by omega) (by decide)) (d.capped (by omega) (by decide))

end

noncomputable section

theorem apt_ok {k i d : ℕ} {R : ℕ → ℕ → Prop} [DecidableRel R] (h : apt k i d R) :
    Picks k i R := ⟨_,of_decide_eq_true h⟩

theorem below {k i : ℕ} : k+i ≤ heightX k ↔ Small k i := by
  unfold heightX Small
  cases e : Nat.beq k 6 || Nat.beq k 7
  · have := Bool.eq_false_iff.mp e
    rw [Ne,Bool.or_eq_true,Nat.beq_eq,Nat.beq_eq] at this
    rw [cond_false]
    omega
  rw [Bool.or_eq_true,Nat.beq_eq,Nat.beq_eq] at e
  rw [cond_true]
  omega

theorem zone_ok {b k i : ℕ} {f : ℕ → ℕ → Bool} (h : zone b f) (p : 0 < k) (m : k ≤ 8)
    (l : b ≤ k+i) (u : k+i ≤ 17) : f k i := by
  have t := allOK h (by omega : k-1 < 8)
  dsimp only at t
  rw [show (k-1).succ = k by omega] at t
  have r := allOK t (show k+i-b < 18-b by omega)
  rw [show Nat.sub (Nat.add b (k+i-b)) k = i by change b+(k+i-b)-k=i; omega] at r
  exact r

variable [Tables]

theorem full_stock (g : testTurns) (a : allStock) : Checked := by
  have t {k i : ℕ} (p : 0 < k) (h : k ≤ 8) (w : Small k i) : xCheck k i := by
    have b := allOK a (by omega : k-1 < 8)
    dsimp only at b
    rw [show (k-1).succ = k by omega] at b
    exact allOK b (show i < (heightX k-k).succ by have := below.mpr w; omega)
  have tests {k i : ℕ} (p : 0 < k) (h : k ≤ 8) (w : Small k i) : stockTest sx k i :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (t p h w)).1).1
  constructor
  · intro k i p h w
    have y := t p h (.inl w)
    simp only [xCheck,Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq] at y
    exact y.1.2.resolve_left (by change ¬11 ≤ k+i; omega)
  · intro k i p h w
    have e := tests p h w
    simp only [stockTest,Bool.and_eq_true,Bool.or_eq_true,Nat.beq_eq,Nat.succ_ne_zero,false_or] at e
    cases q : Nat.ble 11 (Nat.add k (i+1)) <;> rw [q] at e
    · exact rootCover g p h (fun j hj => (Bool.and_eq_true_iff.mp (tests p h (w.mono hj))).1) e.2
    intro v hv
    obtain ⟨y,hy,j⟩ := lined_ok e.2 _ hv
    exact ⟨y,in_sum.mpr ⟨i+1,Nat.lt_succ_self _,hy⟩,j⟩
  · intro k i p h w
    exact (Bool.and_eq_true_iff.mp (tests p h w)).1
  intro k i p h pos w lt
  have z := t p h w
  simp only [xCheck,Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq,Nat.beq_eq] at z
  exact apt_ok (z.2.resolve_left (not_or.mpr ⟨not_le_of_gt lt,pos.ne'⟩))

theorem patterns_ok (h : zone 11 chosenY) : Patterns := by
  intro k I p m b c
  have t := zone_ok h p m b (by omega)
  rw [chosenY,Bool.or_eq_true,Nat.ble_eq] at t
  exact apt_ok (t.resolve_left (not_le_of_gt c))

theorem transfers_ok (h : dataOK) : Transfers := by
  simp only [dataOK,Bool.and_eq_true] at h
  refine ⟨h.1.1.1.1,?_,fun p m b c => zone_ok h.1.1.2 p m b c,
    fun p m b c => zone_ok h.1.2 p m b c,
    fun p m b c => (Bool.and_eq_true_iff.mp (zone_ok h.2 p m b c)).1,
    fun p m b c => (Bool.and_eq_true_iff.mp (zone_ok h.2 p m b c)).2⟩
  intro k i p m b c l
  have r := zone_ok h.1.1.1.2 p m b c
  rw [checkBack,Bool.or_eq_true,Nat.ble_eq] at r
  exact r.resolve_left (not_le_of_gt l)

end

noncomputable section

theorem major_iff {k i : ℕ} : major k i ↔ High k i := by
  simp only [major,High,Bool.or_eq_true,Nat.ble_eq]
  change 13 ≤ k+i ∨ k+2 ≤ i ↔ _
  omega

variable [Tables]

theorem full_evidence {f : Cards} (g : Ready) (inv : inverses) (tw : flipsTwice)
    (lo : allStock) (term : dataOK) (pat : zone 11 chosenY) (tip : tipTest)
    (ask : zone 10 (atQuery f)) (gate : allGates f) : Evidence (sparseLib f) := by
  simp only [tipTest,Bool.and_eq_true] at tip
  refine ⟨g,inv,tw,full_stock g.turn lo,transfers_ok term,patterns_ok pat,tip.1,?_,?_,?_,?_⟩
  · intro I l u
    have r := allOK tip.2 (show I-10 < 7 by omega)
    rw [show Nat.add 10 (I-10) = I by change 10+(I-10)=I; omega] at r
    exact r
  · intro k p h I l _ e
    have t := allOK gate (show k-1 < 8 by omega)
    dsimp only at t
    rw [show (k-1).succ = k by omega] at t
    have r := allOK t (show k+I-11 < 2 by unfold High at e; omega)
    rw [show Nat.sub (Nat.add 11 (k+I-11)) k = I by change 11+(k+I-11)-k=I; omega,
      Bool.or_eq_true,major_iff] at r
    exact gate_ok g.turn p h (r.resolve_left e)
  · intro k p h I v
    have t := zone_ok ask p h (le_of_eq v.symm) (by omega)
    simp only [atQuery,show Nat.beq (Nat.add k I) 10 = true from Nat.beq_eq.mpr v,cond_true] at t
    exact roots_ok g.turn p h (fun j hj =>
      (full_stock g.turn lo).rotate p h (.inl (by omega))) t
  intro k p h I l u
  have t := zone_ok ask p h (by omega : 10 ≤ k+I) u
  have q : Nat.beq (Nat.add k I) 10 = false :=
    Bool.eq_false_iff.mpr (fun e => (Nat.ne_of_gt l) (Nat.beq_eq.mp e))
  simp only [atQuery,q,cond_false,Bool.or_eq_true,Nat.beq_eq] at t
  rcases t with t|t
  · exact fun _ hz => (empty_refute hz t).elim
  cases e : major k I <;> rw [e] at t
  · intro z hz
    obtain ⟨v,a,b⟩ := show_ok g tw (by omega : 2 ≤ k+1) (by omega) t _ hz
    refine ⟨v,in_sum.mpr ⟨0,show 0 < 18-(k+I) by omega,?_⟩,b⟩
    change HasRow (dihedral (k+1) (cond (major k I) (sy k I) (sparseLib f k I))) v
    rw [e,cond_false]
    exact a
  unfold hybrid at t
  cases a : Nat.ble 6 k && Nat.ble (Nat.add k I) 14 <;> rw [a] at t
  · exact large_ok g tw p h (major_iff.mp e) t
  exact dir_dom (major_iff.mp e) t

end
end Bits
end Prism

namespace Prism.Bits
noncomputable section

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 150000 in
theorem terminals : Endpoints sx sy := by
  constructor
  · unfold startFits
    decide +kernel
  · unfold oneFits
    decide +kernel
  all_goals unfold twoFits; decide +kernel

/-! Combine the transition checks, the induction invariant and the
two ways to attach the exterior to the initial quadrangle. -/
theorem squareBook : Book := by
  have transfer : dataOK :=
    splitB (splitB (splitB (splitB pinsChecked rotationsChecked) forksChecked) endingsChecked) projectionsChecked
  exact finish (z := sparseLib tests)
    (full_evidence ⟨cutsChecked, turnsChecked, flipsChecked, capsChecked⟩
      inversesChecked reflectionsChecked stocksChecked transfer
      positionsChecked tipsChecked compatibilityChecked gatesChecked) terminals

end
end Prism.Bits

theorem OMA.solution : OMA.R_opg_decomposing_the_prism_of_a_3_connected_cubic_planar_graphs_in_hamilton_cycles_R2_H1_R1.H1 := by
  exact Prism.conclusion Prism.Bits.squareBook
