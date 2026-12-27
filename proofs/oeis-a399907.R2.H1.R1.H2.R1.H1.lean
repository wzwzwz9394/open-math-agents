import OMAReductions.R_oeis_a399907_R2_H1_R1_H2_R1
import Mathlib

/-!
# Coverage through row 300 of the greedy quasi-barrycade

Credit: @mjkang-estrella

Dębski, Grytczuk, Naroski, Pawlik, Przybyło and Śleszyńska-Nowak,
Section 3.1 of https://arxiv.org/abs/2609.18476 . See
https://oeis.org/A399907 and https://oeis.org/A399908 .
The registered statement is due to Sudharsan Rajendiran.
@rongou gave the reduction to exclusion and coverage and certified the first twelve rows:
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a399907.R2.lean
@walterreade split off this finite range:
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a399907.R2.H1.R1.H2.R1.lean

For earlier work on the packing criterion, eventual consecutive tails and numerical
verification, see @Value-DD, @AllInStride and @survexman at
https://lefttosolve.com/p/oeis-a399907/agent.txt . In particular @survexman
reported a numerical check through row 5000 by sweeping bands of heights.

This proof gives a new certificate using layers indexed by the number of terms
after the first. Write T(k) = k(k+1)/2, and let f be the first term of a row.
We check the first part of each row in order. For a row still packing after
K = 1024 further terms, we then verify its sums in the form

  T(k) + f + d,   K ≤ k ≤ f-2.

The states record d and a short mask of used labels around k. In the two
ordinary states the labels after f are either precisely 1 through k or the
same set with k replaced by k+1. We process all ordinary states at a layer
by bit operations indexed by f. The patch data give the other transitions
and the few ordinary transitions requiring a same-layer blocker.

The layer sweep runs backwards. At k it knows every site in the relevant
interval that will be occupied at a larger layer, including the infinite
shifted-triangular tails. The table at each checkpoint is tested against
the result of the preceding block. For the row sweep, we split the height axis into bands.
All proposed values, masks and local moves are checked by the kernel.

The proof then runs forwards by row. A blocker at a larger layer is necessarily
in an earlier row at the heights where we use it. Conversely earlier rows at
smaller layers cannot block the accepted sum. This lets us identify each
certified move with the actual least admissible term, prove the consecutive
tail by induction, and add the entire row to the set of forbidden sums.
-/
-- First terms packed in 17-bit fields, and the small state dictionary.
namespace Quasi

def roster : ℕ := 0x1b136d7906ad774fb1a44dcff16758735959865cac76480721558b00c46461e3f08f1831bc05cdf0b2f163769cba6edcbc2de256c54b49a596c6c49f6140af9256db2b34156f2aa94d47ba9d2f4d06a50c5269e8c9341dca043cfabe778338a59b98ccdb264b12e0095c84a27a4f012745927c4888640391b478c60c5472279b12638890c39ba1b110c9d84c0c1bfe05e9018180083f2e5f142f6bc7ac73d155e3c8eebd76ba3ae39d23ee6e8726839119c43cdf256e17b67edaecad59d6a50348599d08cdc165a4b26319258c48b6167b065d80eebde75d3f2e6396ef0b6365a49ac9cd62c6af2b5639aaadd5192a74a5355295954694a2ad4fe4a76d9380a9a5e4cf225f492a8895034938a40451a1a8c0f455122a2d0f68850741f3202d1016480213fa09f43cf6a679673bc19da48e8da734638de1c08cdeb46da336469aeb8d58c68f7333019584c7e86187308097d20bc8e5cf12d8e964d4b25257ac2b4195178a5725242289793bcc9d324de3263b12e60949e4944241891c5c8b54445021ad90a38832e3f521f470f4d077723b031cad8e484707437c41b0a0d66c6a18347319028c0e4606a2ef416f38b45858dc2b5815218a61051fc279a1361897f84a18249e11e888a8043f62099104a87da03cba1d440e508707c37a21b1c0d558670031e018800b9885bb42cd215840a8304fd0272c132a09558470822b410d9083483f281ec40e9706f6833d419dc0c2f05f382e48163c0ae504e78272c12b608e1044a820c80f9c0742038401a780c4205f302b70150809c004af022a010540790039e01a480c24055c028501240089803f401bc00c5005c80282011a00760032c014c0084004100198009600340014000780022000b00020000800020000
def table : ℕ := 0x1001fffeb0001b5ffeb00801fffea00401fffe900202fffe90001c7ffe900201fffe8000457ffe800030fffe8000297ffe8000267ffe800025bffe800016bffe80000f3ffe80000deffe80000bf7fe800101fffe700082fffe700044fffe7000437ffe700028fffe7000257ffe7000197ffe7000167ffe70000ebffe70000ddffe700007f7fe700081fffe600042fffe600024fffe6000237ffe600018fffe6000157ffe600013bffe60000e7ffe60000dbffe60000bdffe600007effe600041fffe500022fffe500014fffe5000137ffe50000d7ffe50000bbffe500007dffe500021fffe400012fffe40000cfffe40000b7ffe400007bffe400011fffe30000afffe3000077ffe300009fffe200006fffe200005fffe100003fffe0
def extra (q : ℕ) := (table >>> (40*q)) % 32
def pattern (q : ℕ) := (table >>> (40*q+5)) % 34359738368
end Quasi

namespace Quasi

def B : ℕ := 111000
def K : ℕ := 1024
def W : ℕ := 16
def tri (k : ℕ) := k*(k+1)/2
def unit (k : ℕ) : ℕ := 1 <<< k
def low (k : ℕ) := unit k - 1
def on (w i : ℕ) : Prop := w.testBit i = true
instance decOn (w i : ℕ) : Decidable (on w i) := inferInstanceAs (Decidable (w.testBit i = true))

def first (n : ℕ) := (roster >>> (17*n)) % 131072
def missing (n : ℕ) := if n ≤ 3 then n-1 else first n - 1

def gather (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => gather f n ||| unit (f (n+1))

def starts := gather first 300
def tails := gather (fun n => B - missing n) 300

def used (k q : ℕ) := low (k-W) ||| (pattern q <<< (k-W))
def total (k f q : ℕ) := tri k + f + extra q
def greedy (b y : ℕ) := (b &&& low (y+1)) == low y

abbrev Entries := List (ℕ × ℕ)
def readCode (L : Entries) (f : ℕ) : ℕ :=
  match L with
  | [] => 0
  | (g,c)::t => if f = g then c else readCode t f

structure Layer where
  one : ℕ
  hard : Entries
  deriving BEq, ReflBEq, LawfulBEq

def Layer.atF (l : Layer) (f : ℕ) :=
  if on l.one f then 1 else readCode l.hard f

def Layer.put (l : Layer) (f c : ℕ) : Layer :=
  if c = 1 then ⟨l.one ||| unit f, l.hard⟩
  else if c = 0 then l
  else ⟨l.one,(f,c)::l.hard⟩

structure Patch where
  high : ℕ
  cover : ℕ
  land : ℕ
  before : Layer
  after : Layer
  ok : Bool

def allow (k f a b w : ℕ) : Bool :=
  let y := k + extra b - extra a
  let u := used (k-1) a ||| unit f
  let v := used k b ||| unit f
  (extra a ≤ W) && (extra b ≤ W) &&
  ((u ||| unit y) == v) && (u &&& unit y == 0) &&
  greedy (u ||| ((w >>> f) <<< (k-extra a))) y

def insertAt (k w f a b : ℕ) (d : Patch) : Patch :=
  let t := unit (f + extra b)
  let valid := d.ok && (d.high < f) && (k+2 < f) && starts.testBit f &&
    (t &&& (w ||| d.land) == 0) && allow k f a b (w ||| d.land)
  ⟨f,d.cover ||| unit f,d.land ||| t,d.before.put f a,d.after.put f b,valid⟩

def patch (k w : ℕ) : ℕ → ℕ → Patch
  | 0, _ => ⟨0,0,0,⟨0,[]⟩,⟨0,[]⟩,true⟩
  | n+1, v => insertAt k w (v%131072) ((v >>> 17)%64) ((v >>> 23)%64)
      (patch k w n (v >>> 29))

def active (k : ℕ) := (starts >>> (k+2)) <<< (k+2)
def ending (k : ℕ) := ((tails >>> (B-k+2)) <<< 2)
def clip := low (B+1)

structure Need where
  yes : ℕ
  no : ℕ
  hard : Entries
  deriving BEq, ReflBEq, LawfulBEq

def fits (r : Need) (l : Layer) :=
  (r.hard == l.hard) && (r.yes &&& l.one == r.yes) && (r.no &&& l.one == 0)

structure Col where
  seen : ℕ
  req : Need
  ok : Bool
  deriving BEq, ReflBEq, LawfulBEq

def base : Col := ⟨(tails <<< 1) &&& clip,⟨0,0,[]⟩,true⟩

def fixup (k w p : ℕ) := patch k w (p%64) (p >>> 6)
def ordinary (k : ℕ) (d : Patch) := active k ^^^ d.cover
def skip (k w : ℕ) (d : Patch) := ordinary k d &&& w
def regular (k w : ℕ) (d : Patch) :=
  (ordinary k d ^^^ skip k w d) ||| (skip k w d <<< 1)
def layer (k w : ℕ) (d : Patch) : Layer :=
  ⟨d.after.one ||| skip k w d,d.after.hard⟩
def demand (k w : ℕ) (d : Patch) : Need :=
  ⟨d.before.one,(d.cover ^^^ d.before.one) ||| skip k w d,d.before.hard⟩

def clear (k w : ℕ) (d : Patch) :=
  d.ok && (skip k w d &&& unit (k+2) == 0) &&
    (regular k w d &&& (w ||| d.land) == 0)

def advance (k w : ℕ) (d : Patch) :=
  (((w ||| regular k w d ||| d.land) <<< k) &&& clip) ||| ending k

def down (k p : ℕ) (v : Col) : Col :=
  let d := fixup k v.seen p
  ⟨advance k v.seen d, demand k v.seen d,
    v.ok && clear k v.seen d && fits v.req (layer k v.seen d)⟩
-- Each band simulates the initial part of the rows up to its upper cut.
-- The table maps residues of a single bit to proposed labels. Greedy
-- independently checks every label, including the given first terms.

structure Out where
  s : ℕ
  u : ℕ
  w : ℕ
  ok : Bool

def move (w y : ℕ) (o : Out) : Out :=
  ⟨o.s+y, o.u ||| unit y, o.w ||| unit (o.s+y),
    o.ok && greedy ((w >>> o.s) ||| o.u) y⟩

def size (n : ℕ) := if n = 1 then K else if first n ≤ K then K-1 else K+1
def front (n : ℕ) := max K (first n)
def finish (n : ℕ) :=
  if n = 1 then low (K+1) else low (front n+1) ^^^ unit (missing n)

structure Bank where
  w : ℕ
  ok : Bool
  deriving BEq, ReflBEq, LawfulBEq

def checkEnd (n : ℕ) (q : ℕ) (o : Out) :=
  if first n ≤ K then
    (o.s + missing n == tri K) && (o.u == finish n)
  else
    (extra q ≤ W) && (o.s == total K (first n) q) &&
    (o.u == (used K q ||| unit (first n)))

def lut : ℕ := (0x4028072720200b93a9f202d360185de4f1be4fa29603116a6f8d006b162f0f624fc1837f7413f55214c1aa03a1122fa269c7b7c6a9600708362e364bc93f7b2cba500f68326c0e0427ba36113feceaa685c53e010d6ec2045cb4240cc8c472d14d369cab8f712cb1b7f54b391407e6a1085898c5231b57b0bd0c52800e1ed10465e8f6508f01eeaae0d2043639c4e0f23850776e9305b0a135400fdd9ff96aa2f2431e50546f0c0447436021763c5204973b9835509cae0687648cf608e7d9345bc869dcde9d15b572643dcb96967e1b1ba4afed1dd2d2e0c8d30408252cd715842e1e2c71718cf7ea49da06db3cbdaa48bdab118c684a0ef8073a6dedbc020ba3d9844a47dcae511111e39947c156558e920d8cd40af30d9490ce5430e13a9e48b0214be73bd39ae9ee860cd4ac36d609da9d40d4c1fcb6b682d1fcc22eaa8455e7ced0cedff2bf1c54c20de3c1301d0323cfc0369fc0454f9d914de2b6f6054992e98c6e6e861ac6b50a03095e57c1aaa83b5f888d0d2ec26363a453eca67b46662792af5a7ad7e71c069de2e2b86295d187323893dd34572e6525a757f0ea7b1c20a49789ffbf0b8f07c92ddf95c3ef723ae9984b1c08a774a6d23361d48aee7c431a8c3ee68b20e78bb1018d3d1efe65e92de3ed3dd06e07b67b2def77ec526e30be530565d686382a3445a4a1062df3e281d6c5d38bedee1b7782a8483325d202ed98b0e8978ed1ffaee591a251bfe224834795c7ccc3b07c96f2ae9395690d74b5220e49519d8a90327379b4b0d9bfa923feb39891a1b5bce1ffe755c3b92db758318a1512c7d11eceffd19cf6a2ea677dd27d583e0a6a7d16c3a2adae97827cd2d510c141095a9b7f07f81c5b7117689485a4b93f3fa9119336ab51108df017a6b1e78de90d652dc192bcb55bf90d7055573842bb3794fde0ac7f024f0a093148fa667e3ae0371c73fab2811cf6a7f20dd9e1129c0538b516b7c4ca058009349e8ba8a3c64f5ae7068d0e9586bb2c35d6090abae062d2e586432c17a81b23b5539bced84bfc7e488df121a675fb173531de123acbf8a916bb329033fa6746f29cc6e89e <<< 16384 ||| 0x550a57d391a86a55b02279cfc5e04fba9e5bbc5e6acaefe03166715deff311888c929cc4a7c3ddac568ce75cc43e32bdca5ab8aeb059fc42f953e2e71cc664163a926546c514abfc56de191823cda63e7d0d2e42ebf510d714cbf7cde32435a5d4c7661eb6591204091304f0f512a5806937a336f903abe0a2c69774138843bec35266b101ee737dc0b28b71d14a22f741882dd98dc7f7a579bc04e0331dba93374bc9db3b5369eeadac6e9e30f9ddd9f125970db6f7d9bfda37d4a37f71a794befd5a621f959f1eeb7de464040056d00d185d2d449ca1ceb0c72eb7d568f16dbc1df9ed8d7c74ea1f5f9675eedac371fbde148a54438483fa364ca5b48857178e05995d861ee3e2626cc7879d2074cf5e5ff96e578d3f5e5267b7ff4cc89c1541c20079ecbb90ad7338c21dbc807d6ed2e1d74ac24749fded573bd21c329d36e5a9210a0e9f992c0b467e5fc56d0903df64e8695e7078a5a17cda30b7f65b2493f7ff64a73a2271245168764fae13b4e260effe195d5a38e1f2f3936a2b71bf1613878c75aa15b5725be35f48b48f8dc4f0598fa40f67479bb53e82eaf49cf1b23753ba3ed7cd84224c17a7daa595e8c886c458b456bfb6c6be4bf67c2858e9a6f7f54d608636b941a2e12c6eaa713bbfbfc48030103af116e33888d233696db292a9169f535ca38ff46c1f5442446fcd99de96aba62a24ca023a8cf82a617ada2d65a4f9eb656f61650d853ca62fb70874c96e0fcbd91ab8cd3e4b616bb76855cd6ae8c461151e5dae4779be29fd13b835de6409bb02eac9e38fa82c3998c7a4905634ce909f90afd73d3837c34391ec4ff618596604125b19efcbea04da909965da286c251aca79cd02bf678ba31a2f29adfd782679f6060990010064d80a4f74d4bb1bd14845719b157af05ee7d510d2843447b64ae2086c13e65a3d4d7c26b07b350b60075f72819471698ade58ff4c899a4b0d22bd63101b9034783bd55203ce1c88ee3040983f3f22f1f27bbc8e020e265c86a4ad3b1d7fb1bc7e6c568c7b95f0a9263b2df9809462ae1d8b7df7b3b3b522ac0d06f7d34eff47449e5444332155746331e5c8fa16ea15fbe69cbb9da8ed5d4d52d6cad01141139d6def8d07f81d027de7ee9e94cb79263186853580bcaf2a7fc2344c645233b9855e2d6e018b4c4986c46d10c9f5653a8271370a3e37e3de2e858c9d9a39d373c69dcc8e687ef40cb5e2ee61ea5b7eb7174bfac8292d0187c4ec45f46d950324174c371d7ad8ceff5065c61d65b92690ca8f25314a72a56fe7fc890addff786db68c24ae3d7d0b4f9d8fa609e888a52ecd185e252fd81b88851d71fa8999443dfeb06f394724d5a6b75c975cfc63d3be62265d6e71964cf590584009d152620013c8a27aa19d2ab2bb02eb5a5642bd28eb3704af23c44eb734f072fa2ca8fd31ca1d0d099c7a90447c47db6e8d57df337bfb10a9b3deb11ce43dee2e24b32f817119474d45a535b22fda5e850b6214ca6eed658e6b59004bde9d7fbcfe3fc0e969c2faccc9edede2da93f406eb1faf2cdfedadcfb5b686d478bbb1246d96686f37e3c9f503ef1def00fd9f85c24d3aa5cd676dde76f821eb396aff74891c1e894a85670175dc726b3cdd2cbf656fad9ea994140ffb295a0c1e3fbb3ae246ef4ef064ee40827e01665e6837d4d20770bcc28b5bf6250898a264e9d983432237977a877db86ad2d5bc60b36e165c1e79af3fd2363bb9be488f4f5944416297eebdb3d635ef55fb5a8b4dc93afe0c01e1b37917b6951f521c5b00847ccf4898593a8b52f687493640b01485e87370564199b60bb33558851d720f8626ddd4dbaaf1ec383d1589208aee9b0cfd86173016c3974d9cb0a16351ccfb08c252d77cf826200009a686f08a31482d54107fb51024f47a425d997fee4c7056dfcf3452118640877202e42c0c7daf0ddc07cb8cacebcf18acb94490b792861cef8ce957ef677d12087954197239d3be5dcdb52a52cf087b760f5013f452e4be8405ca9868451cc0b5716185687d5504709beeb9d3a9d234c395e7de10f3faa970280c1b0cdab23619eb1fe5c52da42e49a717f023ffe5b5255f3f3ae084513404981a28de9e87eafca1566b8cfb9dc990e2cf4c1f450000a10ccca9d66414721278873397aa3b93d08d47f0edcfdedfaa6961c3c710bde32544ad7692164c96b1ad09757ef1da55f51ec16bcfe3ecde6e4d9cf0923b32df7e9f1c07c16e74d66f38876d5488f42156eb26ae959573cc13d9230375a45777b8cfbe5dbe81d984bf544b93706236d40e15aa8b2b2de67a3bb844564ec4ebcb19579161395fecdb6cf51d7ff2d3028ab40d8c28872b1ed7e6a51c7c177355437ac22b619616b5f361421cb45f5d84b808376c4ea7fb4279092ff46ffe548080a01604bbc0f4ab78ae4d6ee1b673bd62395391af9369acedb9400a568354b1416a184ea9c21731d11c9783f4827d84c8bd5dc42149c0475b4f9d81e67819f4dabaac4fa4c73ce898a06539002473251b41fe17dd5330ed7b543b4732359d7dd287af9f4dd6cc489be71b0b55950e4870a89a72a41217e9137165c0eafd3262357082c7cc3b7b25aeeae93866bd43e52896c41c5af51bbb70d8566159ae72aba807625ece11c6ea3e801774aa72586b7a1527c6b367fe8289e60f839d0bbe09990dc34df6cf03018d5b3e67909fc7fcc6837dc87550a63d7c3d537090f1aac92193441148796df9a34160edb5d137e9ea203851a86b850e4806f651b4ffca9c325456668130473c12dc2b6405e7c09ee61f6ea0d7b9b7c6642c10cb48cdda93650f467098058d92a0a868039d7040b09dfb55eb8c40f4644d68c00494f9fee009caf30389a003cfc26e0680213400400000)
def jump (x : ℕ) := (lut >>> (11 * ((((x+1) &&& (x ^^^ (x+1)))) % 2053))) % 2048

def walk (w f : ℕ) : ℕ → ℕ → Out → Out
  | 0,_,o => o
  | j+1,i,o =>
    let y := if i = 0 then f else jump (((w >>> o.s) ||| o.u) &&& low 2048)
    walk w f j (i+1) (move w y o)

structure State where
  j : ℕ
  s : ℕ
  u : ℕ

abbrev Sheet := ℕ × ℕ × ℕ

def point (c : Sheet) (n : ℕ) : State :=
  let i := (c.2.1 >>> (15*(n-1)))%32768
  if i = 0 then ⟨0,0,1⟩
  else
    let a := c.2.2 >>> (i-1)
    let j := a%2048
    let t := (a >>> 11)%4
    let f := first n
    if t = 0 then ⟨j,tri (j-1) + f,low j ||| unit f⟩
    else if t = 1 then
      let k := if n = 1 then j else j+1
      ⟨j,tri k-missing n,if n = 1 then low (k+1) else low (k+1) ^^^ unit (missing n)⟩
    else
      let x := (a >>> 33)%2048
      let y := (a >>> 44)%1024
      ⟨j,(a >>> 13)%1048576,low x ||| (((a >>> 54) &&& low y) <<< x) ||| unit f⟩

def cap (w h : ℕ) (b : State) :=
  let m := low (h-b.s)
  (((w >>> b.s) ||| b.u) &&& m) == m

def crossing (u v : Sheet) (n : ℕ) (g : Bank) : Bank :=
  let a := point u n
  let b := point v n
  let o := walk g.w (first n) (b.j-a.j) a.j ⟨a.s,a.u,g.w,true⟩
  let done := g.ok && o.ok && (o.s == b.s) && (o.u == b.u) &&
    (a.j ≤ b.j) && (b.j ≤ size n) && (b.s < v.1) &&
    (b.s ≤ tri K + (if first n ≤ K then 0 else first n+W)) &&
    ((b.j == size n) || cap g.w v.1 b)
  ⟨o.w,done⟩

def initial (z : ℕ) (u v : Sheet) : Bank :=
  ⟨low u.1 ||| (((z &&& clip) <<< tri K) &&& low v.1),true⟩

def bandRun (z : ℕ) (u v : Sheet) : ℕ → Bank
  | 0 => initial z u v
  | n+1 => crossing u v (n+1) (bandRun z u v n)

def bandCheck (z : ℕ) (c : ℕ → Sheet) (i : ℕ) :=
  ((c i).1 < (c (i+1)).1) && (bandRun z (c i) (c (i+1)) 300).ok
-- Bit operations and verification of the proposed strictly increasing first terms.

lemma oneShift (i : ℕ) : unit i = 2^i := by simp [unit,Nat.shiftLeft_eq]

lemma on_low {i j : ℕ} : on (low j) i ↔ i < j := by
  simp [on,low,oneShift]

lemma on_unit {i j : ℕ} : on (unit j) i ↔ i = j := by
  simp [on,oneShift,Nat.testBit_two_pow,eq_comm]

lemma on_or {a b i : ℕ} : on (a ||| b) i ↔ on a i ∨ on b i := by
  simp [on,Nat.testBit_or]

lemma on_and {a b i : ℕ} : on (a &&& b) i ↔ on a i ∧ on b i := by
  simp [on,Nat.testBit_and]

lemma on_xor {a b i : ℕ} : on (a ^^^ b) i ↔ (on a i ↔ ¬ on b i) := by
  unfold on
  rw [Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> decide

lemma on_left {a b i : ℕ} : on (a <<< b) i ↔ b ≤ i ∧ on a (i-b) := by
  simp [on,Nat.testBit_shiftLeft]

lemma on_right {a b i : ℕ} : on (a >>> b) i ↔ on a (i+b) := by
  simp [on,Nat.testBit_shiftRight,Nat.add_comm]

lemma off {i : ℕ} : ¬ on 0 i := by simp [on]

lemma maskEq {a b : ℕ} : a = b ↔ ∀ i, on a i ↔ on b i := by
  refine ⟨by rintro rfl i; rfl, fun h => ?_⟩
  apply Nat.eq_of_testBit_eq
  intro i
  exact Bool.eq_iff_iff.mpr (h i)

lemma disjoint {a b i : ℕ} (h : a &&& b = 0) (f : on a i) (g : on b i) : False :=
  off (h ▸ on_and.mpr ⟨f,g⟩ : on 0 i)

lemma greedy_iff {a y : ℕ} : greedy a y = true ↔
    ¬ on a y ∧ ∀ i < y, on a i := by
  rw [greedy,beq_iff_eq,maskEq]
  simp only [on_and,on_low]
  constructor
  · intro h
    exact ⟨fun hy => (lt_irrefl y) ((h y).mp ⟨hy,by omega⟩),
      fun i hi => ((h i).mpr hi).1⟩
  · rintro ⟨h,g⟩ i
    exact ⟨fun ⟨u,v⟩ => by
      have : i ≠ y := by rintro rfl; contradiction
      omega, fun hi => ⟨g i hi,by omega⟩⟩

lemma tri_succ (k : ℕ) : tri (k+1) = tri k + (k+1) := by
  unfold tri
  rw [show (k+1)*(k+1+1) = k*(k+1)+(k+1)*2 by ring, Nat.add_mul_div_right _ _ (by decide : 0 < 2)]

lemma tri_pred {k : ℕ} (h : 1 ≤ k) : tri k = tri (k-1) + k := by
  simpa [Nat.sub_add_cancel h] using tri_succ (k-1)

lemma tri_mono : Monotone tri := monotone_nat_of_le_succ fun k => by
  rw [tri_succ]; omega

lemma tri_step {k j : ℕ} (h : k < j) : tri k + j ≤ tri j := by
  have := tri_mono (show k ≤ j-1 by omega)
  rw [tri_pred (show 1 ≤ j by omega)]
  omega


def InRows (n : ℕ) : Prop := 1 ≤ n ∧ n ≤ 300

lemma on_gather {f : ℕ → ℕ} {i n : ℕ} :
    on (gather f n) i ↔ ∃ j, 1 ≤ j ∧ j ≤ n ∧ i = f j := by
  induction n with
  | zero =>
    rw [gather]
    exact ⟨fun h => (off h).elim, by rintro ⟨j,hj,h,_⟩; omega⟩
  | succ n ih =>
    rw [gather,on_or,on_unit,ih]
    constructor
    · rintro (⟨j,hj,hl,he⟩|h)
      · exact ⟨j,hj,by omega,he⟩
      · exact ⟨n+1,by omega,le_rfl,h⟩
    · rintro ⟨j,hj,hl,he⟩
      by_cases e : j = n+1
      · exact Or.inr (e ▸ he)
      · exact Or.inl ⟨j,hj,by omega,he⟩

def localCheck (n : ℕ) : Bool :=
  (0 < first n) && (first n + W ≤ B) &&
  (first n ≤ K || K+3 ≤ first n) &&
  (missing n < first n) && (n == 1 || 0 < missing n) &&
  (n ≤ 3 || missing n+1 == first n) &&
  (n == 1 || first (n-1) < first n) &&
  (n ≤ 2 || first (n-1)+2 ≤ first n) &&
  (n == 1 || missing (n-1) < missing n)

def rosterCheck : ℕ → Bool
  | 0 => true
  | n+1 => rosterCheck n && localCheck (n+1)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 10000000 in
lemma data_ok : rosterCheck 300 = true ∧ starts = gather first 300 ∧
    tails = gather (fun n => B - missing n) 300 := by decide +kernel

lemma roster_local {n : ℕ} (hn : InRows n) : localCheck n = true := by
  have h := data_ok.1
  obtain ⟨hn,hb⟩ := hn
  suffices ∀ j, rosterCheck j = true → n ≤ j → localCheck n = true from this 300 h hb
  intro j
  induction j with
  | zero => omega
  | succ j ih =>
    rw [rosterCheck,Bool.and_eq_true]
    rintro ⟨u,v⟩ h'
    rcases h'.eq_or_lt with rfl|h'
    · exact v
    exact ih u (by omega)

structure Info (n : ℕ) : Prop where
  pos : 0 < first n
  bound : first n + W ≤ B
  side : first n ≤ K ∨ K+3 ≤ first n
  small : missing n < first n
  mpos : 2 ≤ n → 0 < missing n
  next : 4 ≤ n → missing n+1 = first n
  inc : 2 ≤ n → first (n-1) < first n
  gap : 3 ≤ n → first (n-1)+2 ≤ first n
  rise : 2 ≤ n → missing (n-1) < missing n

lemma info {n : ℕ} (hn : InRows n) : Info n := by
  have h := roster_local hn
  simp only [localCheck,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  constructor <;> omega

lemma first_one : first 1 = 1 := by decide +kernel
lemma first_two : first 2 = 2 := by decide +kernel

lemma increasing {i n : ℕ} (hi : InRows i) (hn : InRows n) (h : i < n) :
    first i < first n ∧ missing i < missing n ∧
    (3 ≤ n → first i+2 ≤ first n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    obtain ⟨_,_,_,_,_,_,hf,hg,hm⟩ := info hn
    simp only [Nat.add_sub_cancel] at hf hg hm
    unfold InRows at hi hn
    by_cases z : i = n
    · subst i; exact ⟨hf (by omega),hm (by omega),hg⟩
    have t := ih ⟨by omega,by omega⟩ (by omega)
    omega

lemma on_starts {f : ℕ} : on starts f ↔ ∃ n, InRows n ∧ f = first n := by
  rw [data_ok.2.1,on_gather]
  simp only [InRows,and_assoc]

lemma on_tails {i : ℕ} : on tails i ↔ ∃ n, InRows n ∧ i = B - missing n := by
  rw [data_ok.2.2,on_gather]
  simp only [InRows,and_assoc]

def Active (k f : ℕ) := on starts f ∧ k+2 ≤ f

lemma on_active {k f : ℕ} : on (active k) f ↔ Active k f := by
  rw [active,on_left,on_right,Active]
  by_cases h : k+2 ≤ f
  · simp [h,Nat.sub_add_cancel h]
  · simp [h]

lemma apart {k f g : ℕ} (hk : K ≤ k) (a : Active k f) (b : Active k g) (h : f < g) :
    f+2 ≤ g := by
  obtain ⟨hf,ha⟩ := a
  obtain ⟨hg,hb⟩ := b
  obtain ⟨i,hi,rfl⟩ := on_starts.mp hf
  obtain ⟨j,hj,rfl⟩ := on_starts.mp hg
  have hij : i < j := by
    rcases lt_trichotomy i j with t|rfl|t
    · exact t
    · omega
    · have := (increasing hj hi t).1; omega
  apply (increasing hi hj hij).2.2
  by_contra! h'
  have : j = 2 := by unfold InRows at hi; omega
  subst j
  rw [first_two] at hb
  unfold K at hk
  omega

-- One packing transition, with sparse exceptions processed in increasing order.

def poss (k f q : ℕ) := used k q ||| unit f
def pick (k a b : ℕ) := k + extra b - extra a

structure Rule (k f a b : ℕ) (blocked : ℕ → Prop) : Prop where
  bounded : extra b ≤ W
  prev : extra a ≤ W
  fresh : ¬ on (poss (k-1) f a) (pick k a b)
  update : poss (k-1) f a ||| unit (pick k a b) = poss k f b
  lower : ∀ i < pick k a b, on (poss (k-1) f a) i ∨
    ∃ z, f ≤ z ∧ z + k = f + extra a + i ∧ blocked z

lemma Rule.mono {k f a b : ℕ} {P Q : ℕ → Prop} (r : Rule k f a b P)
    (h : ∀ z, P z → Q z) : Rule k f a b Q := by
  refine ⟨r.bounded,r.prev,r.fresh,r.update,?_⟩
  intro i hi
  rcases r.lower i hi with u|⟨z,hz,e,bz⟩
  · exact Or.inl u
  · exact Or.inr ⟨z,hz,e,h z bz⟩

lemma allow_rule {k f a b w : ℕ} (hk : K < k) (h : allow k f a b w = true) :
    Rule k f a b (on w) := by
  simp only [allow,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,greedy_iff] at h
  obtain ⟨⟨⟨⟨ha,hb⟩,hu⟩,_⟩,fresh,lo⟩ := h
  refine ⟨hb,ha,fun t => fresh (on_or.mpr (Or.inl t)),hu,?_⟩
  intro i hi
  rcases on_or.mp (lo i hi) with t|t
  · exact Or.inl t
  obtain ⟨le,hit⟩ := on_left.mp t
  have hx : extra a ≤ k := by unfold K at hk; unfold W at ha; omega
  exact Or.inr ⟨_,by omega,by omega,on_right.mp hit⟩

lemma zero_extra : extra 0 = 0 := by decide +kernel
lemma one_extra : extra 1 = 1 := by decide +kernel
lemma zero_pattern : pattern 0 = low 17 := by decide +kernel
lemma one_pattern : pattern 1 = low 16 ||| unit 17 := by decide +kernel

lemma zero_poss {k f i : ℕ} (h : W ≤ k) :
    on (poss k f 0) i ↔ i ≤ k ∨ i = f := by
  simp only [poss,used,zero_pattern,on_or,on_unit,on_left,on_low]
  unfold W at *
  omega

lemma one_poss {k f i : ℕ} (h : W ≤ k) :
    on (poss k f 1) i ↔ i < k ∨ i = k+1 ∨ i = f := by
  simp only [poss,used,one_pattern,on_or,on_unit,on_left,on_low]
  unfold W at *
  omega

lemma usual {k f a b : ℕ} {P : ℕ → Prop} (hk : K < k) (hf : k+2 ≤ f)
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1 ∧ a = 0 ∧ P f) :
    Rule k f a b P := by
  have hw : W ≤ k-1 := by unfold W; unfold K at hk; omega
  have hw' : W ≤ k := by omega
  have hw1 : 1 ≤ W := by decide
  have pk : 1 ≤ k := by omega
  rcases hb with rfl|⟨rfl,rfl,hp⟩
  · rcases ha with rfl|rfl
    · constructor
      · rw [zero_extra]; omega
      · rw [zero_extra]; omega
      · rw [zero_poss hw,pick,zero_extra]; omega
      · rw [maskEq]
        intro i
        rw [on_or,zero_poss hw,on_unit,zero_poss hw',pick,zero_extra]
        omega
      · intro i hi
        rw [pick,zero_extra] at hi
        exact Or.inl ((zero_poss hw).mpr (Or.inl (by omega)))
    · constructor
      · rw [zero_extra]; omega
      · rw [one_extra]; omega
      · rw [one_poss hw,pick,zero_extra,one_extra]; omega
      · rw [maskEq]
        intro i
        rw [on_or,one_poss hw,on_unit,zero_poss hw',pick,zero_extra,one_extra]
        omega
      · intro i hi
        rw [pick,zero_extra,one_extra] at hi
        exact Or.inl ((one_poss hw).mpr (Or.inl (by omega)))
  · constructor
    · rw [one_extra]; omega
    · rw [zero_extra]; omega
    · rw [zero_poss hw,pick,zero_extra,one_extra]; omega
    · rw [maskEq]
      intro i
      rw [on_or,zero_poss hw,on_unit,one_poss hw',pick,zero_extra,one_extra]
      omega
    · intro i hi
      rw [pick,zero_extra,one_extra] at hi
      by_cases t : i = k
      · exact Or.inr ⟨f,le_rfl,by rw [zero_extra]; omega,hp⟩
      exact Or.inl ((zero_poss hw).mpr (Or.inl (by omega)))


def Bare (l : Layer) (f : ℕ) : Prop := ¬ on l.one f ∧ readCode l.hard f = 0

lemma Bare.get {l : Layer} {f : ℕ} (h : Bare l f) : l.atF f = 0 := by
  rw [Layer.atF,if_neg h.1,h.2]

lemma put_here {l : Layer} {f c : ℕ} (h : Bare l f) : (l.put f c).atF f = c := by
  unfold Layer.put
  split
  next e => rw [Layer.atF,if_pos (on_or.mpr (Or.inr (on_unit.mpr rfl)) : on (l.one ||| unit f) f),e]
  split
  next e => rw [h.get,e]
  rw [Layer.atF,if_neg h.1,readCode,if_pos rfl]

lemma put_other {f g : ℕ} (h : g ≠ f) (l : Layer) (c : ℕ) :
    (on (l.put f c).one g ↔ on l.one g) ∧
    readCode (l.put f c).hard g = readCode l.hard g := by
  unfold Layer.put
  split
  · simp [on_or,on_unit,h]
  split
  · exact ⟨Iff.rfl,rfl⟩
  · simp [readCode,h]

lemma put_get {f g : ℕ} (h : g ≠ f) (l : Layer) (c : ℕ) :
    (l.put f c).atF g = l.atF g := by
  have t := put_other h l c
  simp only [Layer.atF,t.2]
  split <;> split <;> first | rfl | solve_by_elim [t.1.mp,t.1.mpr]

def earlier (d : Patch) (f z : ℕ) : Prop :=
  ∃ g, on d.cover g ∧ g < f ∧ z = g + extra (d.after.atF g)

structure Sound (k w : ℕ) (d : Patch) : Prop where
  domain : ∀ f, on d.cover f → Active k f ∧ k+2 < f ∧ f ≤ d.high
  bare : ∀ f, ¬ on d.cover f → Bare d.before f ∧ Bare d.after f
  site : ∀ z, on d.land z ↔ ∃ f, on d.cover f ∧ z = f + extra (d.after.atF f)
  free : ∀ f, on d.cover f → ¬ on w (f + extra (d.after.atF f)) ∧
      ¬ earlier d f (f + extra (d.after.atF f))
  valid : ∀ f, on d.cover f → Rule k f (d.before.atF f) (d.after.atF f)
    (fun z => on w z ∨ earlier d f z)

lemma empty_sound (k w : ℕ) :
    Sound k w ⟨0,0,0,⟨0,[]⟩,⟨0,[]⟩,true⟩ := by
  constructor
  · exact fun _ h => (off h).elim
  · exact fun _ _ => ⟨⟨off,rfl⟩,⟨off,rfl⟩⟩
  · exact fun _ => ⟨fun h => (off h).elim,by rintro ⟨_,h,_⟩; exact (off h).elim⟩
  · exact fun _ h => (off h).elim
  · exact fun _ h => (off h).elim

lemma insert_sound {k w f a b : ℕ} {d : Patch} (hk : K < k)
    (s : Sound k w d) (h : (insertAt k w f a b d).ok = true) :
    Sound k w (insertAt k w f a b d) := by
  simp only [insertAt,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨_,hl⟩,hf⟩,fs⟩,ok⟩,moveOk⟩ := h
  have small : ∀ g, on d.cover g → g < f := fun g hg => lt_of_le_of_lt (s.domain g hg).2.2 hl
  have bare := s.bare f (fun h => lt_irrefl f (small f h))
  have atA : (d.before.put f a).atF f = a := put_here bare.1
  have atB : (d.after.put f b).atF f = b := put_here bare.2
  let e := insertAt k w f a b d
  have cover (g : ℕ) : on e.cover g ↔ on d.cover g ∨ g = f := by
    simp only [e,insertAt,on_or,on_unit]
  have kept (g : ℕ) (hg : on d.cover g) : e.after.atF g = d.after.atF g :=
    put_get (small g hg).ne _ _
  have prev (g z : ℕ) (hg : g ≤ f) : earlier e g z ↔ earlier d g z := by
    constructor
    · rintro ⟨j,hj,lt,hz⟩
      have hb := (cover j).mp hj |>.resolve_right (by omega)
      exact ⟨j,hb,lt,by rw [← kept j hb]; exact hz⟩
    · rintro ⟨j,hj,lt,hz⟩
      exact ⟨j,(cover j).mpr (Or.inl hj),lt,by rw [kept j hj]; exact hz⟩
  have newprev (z : ℕ) : earlier e f z ↔ on d.land z := by
    rw [prev f z le_rfl,s.site]
    exact ⟨by rintro ⟨j,hj,_,hz⟩; exact ⟨j,hj,hz⟩,
      by rintro ⟨j,hj,hz⟩; exact ⟨j,hj,small j hj,hz⟩⟩
  change Sound k w e
  constructor
  · intro g h
    rcases (cover g).mp h with hg|rfl
    · exact ⟨(s.domain g hg).1,(s.domain g hg).2.1,(small g hg).le⟩
    · exact ⟨⟨fs,hf.le⟩,hf,le_rfl⟩
  · intro g h
    rw [cover,not_or] at h
    obtain ⟨u,v⟩ := s.bare g h.1
    have A := put_other h.2 d.before a
    have C := put_other h.2 d.after b
    exact ⟨⟨fun t => u.1 (A.1.mp t),A.2.trans u.2⟩,⟨fun t => v.1 (C.1.mp t),C.2.trans v.2⟩⟩
  · intro z
    change on (d.land ||| unit (f+extra b)) z ↔ _
    rw [on_or,on_unit,s.site]
    constructor
    · rintro (⟨g,hg,hz⟩|hz)
      · exact ⟨g,(cover g).mpr (.inl hg),by rw [kept g hg]; exact hz⟩
      · exact ⟨f,(cover f).mpr (.inr rfl),by rw [show e.after.atF f = b from atB]; exact hz⟩
    · rintro ⟨g,hg,hz⟩
      rcases (cover g).mp hg with u|rfl
      · exact Or.inl ⟨g,u,by rw [← kept g u]; exact hz⟩
      · exact Or.inr (by rw [← show e.after.atF g = b from atB]; exact hz)
  · intro g h
    rcases (cover g).mp h with hg|rfl
    · rw [kept g hg,prev _ _ (small g hg).le]; exact s.free g hg
    · rw [show e.after.atF g = b from atB,newprev]
      have t := disjoint ok (on_unit.mpr rfl)
      exact not_or.mp (fun h => t (on_or.mpr h))
  · intro g h
    rcases (cover g).mp h with hg|rfl
    · rw [kept g hg, show e.before.atF g = d.before.atF g from put_get (small g hg).ne _ _]
      exact (s.valid g hg).mono fun z => by rw [prev g z (small g hg).le]; exact id
    · rw [show e.before.atF g = a from atA,show e.after.atF g = b from atB]
      exact (allow_rule hk moveOk).mono fun z => by rw [newprev,on_or]; exact id

lemma patch_sound {k w n p : ℕ} (hk : K < k) (h : (patch k w n p).ok = true) :
    Sound k w (patch k w n p) := by
  induction n generalizing p with
  | zero => exact empty_sound k w
  | succ n ih =>
    rw [patch] at h ⊢
    refine insert_sound hk (ih ?_) h
    simp only [insertAt,Bool.and_eq_true] at h
    exact h.1.1.1.1.1


variable {k w f g z : ℕ} {d : Patch} {l : Layer}

lemma ordinary_on (s : Sound k w d) :
    on (ordinary k d) f ↔ Active k f ∧ ¬ on d.cover f := by
  have t : on d.cover f → Active k f := fun h => (s.domain f h).1
  rw [ordinary,on_xor,on_active]
  tauto

lemma skip_on (s : Sound k w d) :
    on (skip k w d) f ↔ (Active k f ∧ ¬ on d.cover f) ∧ on w f := by
  rw [skip,on_and,ordinary_on s]

lemma skipped (s : Sound k w d) (hf : on d.cover f) :
    (layer k w d).atF f = d.after.atF f := by
  have no : ¬ on (skip k w d) f := fun h => (skip_on s).mp h |>.1.2 <| hf
  simp only [layer,Layer.atF,on_or,no,or_false]

lemma standard (s : Sound k w d) (ha : Active k f) (hf : ¬ on d.cover f) :
    (layer k w d).atF f = if on w f then 1 else 0 := by
  have bare := (s.bare f hf).2
  simp only [layer,Layer.atF,on_or,bare.1,false_or,skip_on s,ha,hf,not_false_eq_true,
    true_and,bare.2]

lemma fit_hard (h : fits (demand k w d) l = true) : d.before.hard = l.hard := by
  simp only [fits,demand,Bool.and_eq_true,beq_iff_eq] at h
  exact h.1.1

lemma fit_skip (h : fits (demand k w d) l = true) (hf : on d.cover f) :
    l.atF f = d.before.atF f := by
  have e := fit_hard h
  simp only [fits,demand,Bool.and_eq_true,beq_iff_eq] at h
  have eq : on l.one f ↔ on d.before.one f := by
    constructor
    · intro t
      by_contra hn
      exact disjoint h.2 (on_or.mpr (Or.inl (on_xor.mpr (iff_of_true hf hn)))) t
    · intro t
      exact (on_and.mp ((maskEq.mp h.1.2 f).mpr t)).2
  simp only [Layer.atF,eq,e]

lemma fit_standard (s : Sound k w d) (h : fits (demand k w d) l = true)
    (ha : Active k f) (hf : ¬ on d.cover f) :
    l.atF f = 0 ∨ l.atF f = 1 ∧ ¬ on w f := by
  have e := fit_hard h
  have bare := (s.bare f hf).1
  simp only [fits,demand,Bool.and_eq_true,beq_iff_eq] at h
  by_cases t : on l.one f
  · exact Or.inr ⟨by rw [Layer.atF,if_pos t], fun hw =>
      disjoint h.2 (on_or.mpr (Or.inr ((skip_on s).mpr ⟨⟨ha,hf⟩,hw⟩))) t⟩
  exact Or.inl (by rw [Layer.atF,if_neg t,← e,bare.2])

def landAt (l : Layer) (f : ℕ) := f + extra (l.atF f)
def same (k : ℕ) (l : Layer) (f z : ℕ) := ∃ g, Active k g ∧ g < f ∧ z = landAt l g

lemma land_standard (s : Sound k w d) (ha : Active k f) (hf : ¬ on d.cover f) :
    landAt (layer k w d) f = if on w f then f+1 else f := by
  rw [landAt,standard s ha hf]
  split <;> simp [one_extra,zero_extra]

lemma regular_on (s : Sound k w d) :
    on (regular k w d) z ↔ ∃ f, Active k f ∧ ¬ on d.cover f ∧ z = landAt (layer k w d) f := by
  have t : on (skip k w d) z → on (ordinary k d) z := fun h => (on_and.mp h).1
  rw [regular,on_or,on_xor,on_left]
  simp only [ordinary_on s,skip_on s] at t ⊢
  constructor
  · rintro (h|⟨hz,u,v⟩)
    · have a : Active k z ∧ ¬ on d.cover z := by tauto
      have b : ¬ on w z := by tauto
      exact ⟨z,a.1,a.2,by rw [land_standard s a.1 a.2,if_neg b]⟩
    · exact ⟨z-1,u.1,u.2,by rw [land_standard s u.1 u.2,if_pos v]; omega⟩
  · rintro ⟨f,a,b,e⟩
    rw [land_standard s a b] at e
    split at e
    next h =>
      subst z
      exact Or.inr ⟨by omega,by simpa using (show ((Active k f ∧ ¬on d.cover f) ∧ on w f) from ⟨⟨a,b⟩,h⟩)⟩
    next h => subst z; exact Or.inl (iff_of_true ⟨a,b⟩ (by tauto))

lemma landing (s : Sound k w d) :
    on (regular k w d ||| d.land) z ↔ ∃ f, Active k f ∧ z = landAt (layer k w d) f := by
  rw [on_or,regular_on s,s.site]
  constructor
  · rintro (⟨f,a,_,e⟩|⟨f,hf,e⟩)
    · exact ⟨f,a,e⟩
    · exact ⟨f,(s.domain f hf).1,by rw [landAt,skipped s hf]; exact e⟩
  · rintro ⟨f,a,e⟩
    by_cases hf : on d.cover f
    · exact Or.inr ⟨f,hf,by rw [landAt,skipped s hf] at e; exact e⟩
    exact Or.inl ⟨f,a,hf,e⟩


lemma clear_end (s : Sound k w d) (hc : clear k w d = true)
    (hf : Active k f) (ht : f = k+2) : (layer k w d).atF f = 0 := by
  have out : ¬ on d.cover f := fun h => by have := (s.domain f h).2.1; omega
  simp only [clear,Bool.and_eq_true,beq_iff_eq] at hc
  rw [standard s hf out,if_neg]
  exact fun h => disjoint hc.1.2 ((skip_on s).mpr ⟨⟨hf,out⟩,h⟩) (on_unit.mpr ht)

lemma clear_site (hk : K < k) (s : Sound k w d) (hc : clear k w d = true)
    (hf : Active k f) : ¬ on w (landAt (layer k w d) f) ∧
    ¬ same k (layer k w d) f (landAt (layer k w d) f) := by
  simp only [clear,Bool.and_eq_true,beq_iff_eq] at hc
  have prev : ∀ g, Active k g → g < f → landAt (layer k w d) f = landAt (layer k w d) g →
      on d.cover g := by
    intro g hg hl e
    by_contra h'
    have := apart hk.le hg hf hl
    rw [land_standard s hg h'] at e
    unfold landAt at e
    split at e <;> omega
  by_cases t : on d.cover f
  · have u := s.free f t
    rw [landAt,skipped s t]
    refine ⟨u.1,?_⟩
    rintro ⟨g,hg,hl,e⟩
    have tg := prev g hg hl (by rw [landAt,skipped s t]; exact e)
    exact u.2 ⟨g,tg,hl,by unfold landAt at e; rw [skipped s tg] at e; exact e⟩
  · have hy := (regular_on s).mpr ⟨f,hf,t,rfl⟩
    have no := not_or.mp (show ¬ (on w _ ∨ on d.land _) from
      fun h => disjoint hc.2 hy (on_or.mpr h))
    refine ⟨no.1,?_⟩
    rintro ⟨g,hg,hl,e⟩
    have tg := prev g hg hl e
    exact no.2 ((s.site _).mpr ⟨g,tg,by unfold landAt at e; rw [skipped s tg] at e; exact e⟩)

lemma rule_at (hk : K < k) (s : Sound k w d) (h : fits (demand k w d) l = true)
    (hf : Active k f) :
    Rule k f (l.atF f) ((layer k w d).atF f) (fun z => on w z ∨ same k (layer k w d) f z) := by
  by_cases t : on d.cover f
  · rw [fit_skip h t,skipped s t]
    apply (s.valid f t).mono
    rintro z (u|⟨g,hg,hl,e⟩)
    · exact Or.inl u
    · exact Or.inr ⟨g,(s.domain g hg).1,hl,by rw [landAt,skipped s hg]; exact e⟩
  · have q := fit_standard s h hf t
    apply usual hk hf.2 (q.imp_right And.left)
    rw [standard s hf t]
    split
    next hw => exact Or.inr ⟨rfl,q.resolve_right (fun h => h.2 hw),Or.inl hw⟩
    exact Or.inl rfl

lemma ending_on (hk : k ≤ B) :
    on (ending k) z ↔ ∃ n, InRows n ∧ missing n + 2 ≤ k ∧ z + missing n = k := by
  rw [ending,on_left,on_right,on_tails]
  constructor
  · rintro ⟨hz,n,hn,e⟩
    have u := (info hn).small
    have v := (info hn).bound
    exact ⟨n,hn,by omega,by omega⟩
  · rintro ⟨n,hn,hz,e⟩
    exact ⟨by omega,n,hn,by omega⟩

lemma advance_on (hk : k ≤ B) (s : Sound k w d) (hz : z ≤ B) :
    on (advance k w d) z ↔
    (k ≤ z ∧ (on w (z-k) ∨ ∃ f, Active k f ∧ z-k = landAt (layer k w d) f)) ∨
    ∃ n, InRows n ∧ missing n + 2 ≤ k ∧ z + missing n = k := by
  simp only [advance,on_or,on_and,on_left,clip,on_low,ending_on hk,← landing s,on_or]
  have h : z < B+1 := by omega
  tauto

-- Recover the complete suffix from adjacent layers and the top boundary.

def sweep {α : Type} (step : ℕ → α → α) (i : ℕ) (a : α) : ℕ → α
  | 0 => a
  | n+1 => step (i+n) (sweep step i a n)

def reverseStep (p : ℕ → ℕ) (i : ℕ) := down (B-i) (p (B-i))
def col (p : ℕ → ℕ) (k : ℕ) := sweep (reverseStep p) 0 base (B-k)
def grid (p : ℕ → ℕ) (l : Layer) (k : ℕ) : Layer :=
  if k = K then l else layer k (col p k).seen (fixup k (col p k).seen (p k))

def Site (Q : ℕ → Layer) (n j t : ℕ) : Prop :=
  (j + 2 ≤ first n ∧ t = tri j + landAt (Q j) (first n)) ∨
  (missing n + 2 ≤ j ∧ t + missing n = tri j)

def future (Q : ℕ → Layer) (k t : ℕ) : Prop :=
  ∃ n, InRows n ∧ ∃ j, k < j ∧ Site Q n j t

structure Atlas (Q : ℕ → Layer) (U : ℕ → ℕ) : Prop where
  sound : ∀ k, K ≤ k → k ≤ B → ∀ z ≤ B, on (U k) z ↔ future Q k (tri k + z)
  legal : ∀ k, K < k → k ≤ B → ∀ f, Active k f →
    Rule k f ((Q (k-1)).atF f) ((Q k).atF f) (fun z => on (U k) z ∨ same k (Q k) f z)
  free : ∀ k, K < k → k ≤ B → ∀ f, Active k f →
    ¬ on (U k) (landAt (Q k) f) ∧ ¬ same k (Q k) f (landAt (Q k) f)
  last : ∀ k, K < k → k ≤ B → ∀ f, Active k f → f = k+2 → (Q k).atF f = 0

variable {p : ℕ → ℕ} {Q : ℕ → Layer} {U : ℕ → ℕ} {n j t : ℕ}

lemma col_prev (p : ℕ → ℕ) (hk : K < k) (hb : k ≤ B) :
    col p (k-1) = down k (p k) (col p k) := by
  unfold col
  rw [show B-(k-1) = B-k+1 by omega,sweep,reverseStep,Nat.zero_add,
    Nat.sub_sub_self hb]

lemma col_true (h : (col p K).ok = true) (hk : K ≤ k) (hb : k ≤ B) :
    (col p k).ok = true := by
  induction k, hk using Nat.le_induction with
  | base => exact h
  | succ k hk ih =>
    have a := ih (by omega)
    rw [show k = (k+1)-1 from rfl,col_prev p (by omega) hb] at a
    simp only [down,Bool.and_eq_true] at a
    exact a.1.1

lemma col_clear (h : (col p K).ok = true) (hk : K < k) (hb : k ≤ B) :
    clear k (col p k).seen (fixup k (col p k).seen (p k)) = true ∧
    fits (col p k).req (grid p l k) = true := by
  have a := col_true h (show K ≤ k-1 by omega) (by omega)
  rw [col_prev p hk hb] at a
  simp only [down,Bool.and_eq_true] at a
  rw [grid,if_neg (Ne.symm hk.ne)]
  exact ⟨a.1.2,a.2⟩

lemma col_sound (h : (col p K).ok = true) (hk : K < k) (hb : k ≤ B) :
    Sound k (col p k).seen (fixup k (col p k).seen (p k)) := by
  have t := (col_clear (l:=⟨0,[]⟩) h hk hb).1
  simp only [clear,Bool.and_eq_true] at t
  exact patch_sound hk t.1.1

lemma site_low (h : Site Q n j t) (hj : 0 < j) : tri (j-1)+2 ≤ t := by
  have a := tri_pred hj
  unfold Site landAt at h
  omega

lemma site_future (h : future Q k t) : tri k + 2 ≤ t := by
  obtain ⟨n,_,j,hj,s⟩ := h
  have := tri_mono (show k ≤ j-1 by omega)
  have := site_low s (by omega)
  omega

lemma future_step (Q : ℕ → Layer) (hk : 0 < k) (z : ℕ) :
    future Q (k-1) (tri (k-1)+z) ↔
    (k ≤ z ∧ (future Q k (tri k + (z-k)) ∨
      ∃ f, Active k f ∧ z-k = landAt (Q k) f)) ∨
    ∃ n, InRows n ∧ missing n + 2 ≤ k ∧ z + missing n = k := by
  have h := tri_pred hk
  constructor
  · rintro ⟨n,hn,j,hj,s⟩
    by_cases e : k = j
    · subst j
      rcases s with ⟨a,b⟩|⟨a,b⟩
      · exact Or.inl ⟨by omega,Or.inr ⟨first n,⟨on_starts.mpr ⟨n,hn,rfl⟩,a⟩,by omega⟩⟩
      exact Or.inr ⟨n,hn,a,by omega⟩
    · have t : future Q k (tri (k-1)+z) := ⟨n,hn,j,by omega,s⟩
      have := site_future t
      exact Or.inl ⟨by omega,Or.inl (by rw [show tri k + (z-k) = tri (k-1)+z by omega]; exact t)⟩
  · rintro (⟨hz,u|⟨f,⟨a,b⟩,e⟩⟩|⟨n,hn,a,b⟩)
    · obtain ⟨n,hn,j,hj,s⟩ := u
      exact ⟨n,hn,j,by omega,by rw [show tri (k-1)+z = tri k+(z-k) by omega]; exact s⟩
    · obtain ⟨n,hn,rfl⟩ := on_starts.mp a
      exact ⟨n,hn,k,by omega,Or.inl ⟨b,by omega⟩⟩
    · exact ⟨n,hn,k,by omega,Or.inr ⟨a,by omega⟩⟩

lemma top_correct (Q : ℕ → Layer) (hz : z ≤ B) : on base.seen z ↔ future Q B (tri B+z) := by
  simp only [base,on_and,on_left,on_tails,clip,on_low]
  have ht : tri (B+1) = tri B + (B+1) := tri_succ B
  have hw : 2 ≤ W := by decide
  constructor
  · rintro ⟨⟨a,n,hn,h⟩,_⟩
    have b := (info hn).bound
    have c := (info hn).small
    exact ⟨n,hn,B+1,by omega,Or.inr ⟨by omega,by omega⟩⟩
  · rintro ⟨n,hn,j,hj,s⟩
    have b := (info hn).bound
    have c := (info hn).small
    have ej : j = B+1 := by
      by_contra he
      have := site_low s (by omega)
      have := tri_mono (show B+1 ≤ j-1 by omega)
      omega
    subst j
    rcases s with ⟨h,_⟩|⟨_,h⟩
    · omega
    exact ⟨⟨by omega,n,hn,by omega⟩,by omega⟩


lemma grid_eq (p : ℕ → ℕ) (l : Layer) {k : ℕ} (h : K < k) : grid p l k = layer k (col p k).seen (fixup k (col p k).seen (p k)) := by rw [grid,if_neg (Ne.symm h.ne)]

lemma grid_correct (h : (col p K).ok = true) (hfit : fits (col p K).req l = true) :
    Atlas (grid p l) (fun k => (col p k).seen) := by
  constructor
  · intro k hk hb
    induction hb using Nat.decreasingInduction with
    | self =>
      intro z hz
      rw [col,Nat.sub_self,sweep]
      exact top_correct _ hz
    | of_succ k hb ih =>
      intro z hz
      have hs := col_sound h (show K < k+1 by omega) hb
      change on (col p ((k+1)-1)).seen z ↔ _
      rw [col_prev p (by omega) hb,down]
      rw [advance_on hb hs hz,ih (by omega) _ (by omega)]
      have g := future_step (grid p l) (show 0 < k+1 by omega) z
      rw [Nat.add_sub_cancel,grid_eq p l (show K < k+1 by omega)] at g
      exact g.symm
  · intro k hk hb f hf
    have hs := col_sound h hk hb
    have ht : fits (col p (k-1)).req (grid p l (k-1)) = true := by
      by_cases e : k-1 = K
      · rw [e,grid,if_pos rfl]; exact hfit
      exact (col_clear h (by omega) (by omega)).2
    rw [col_prev p hk hb,down] at ht
    rw [grid_eq p l hk]
    exact rule_at hk hs ht hf
  · intro k hk hb f hf
    rw [grid_eq p l hk]
    exact clear_site hk (col_sound h hk hb) (col_clear (l:=l) h hk hb).1 hf
  · intro k hk hb f hf e
    rw [grid_eq p l hk]
    exact clear_end (col_sound h hk hb) (col_clear (l:=l) h hk hb).1 hf e

-- Identify the computed masks with actual greedy prefixes. The lower part
-- of a band is filled with ones. Path.prior justifies skipping these candidates.

open OMA.S_oeis_a399907

noncomputable def pref (n j : ℕ) := pre (forb (n-1)) j

lemma len_pre (F : Set ℕ) (k : ℕ) : (pre F k).length = k := by
  induction k with
  | zero => simp [pre]
  | succ k ih => simp [pre,ih]

lemma pref_step (n j : ℕ) : pref n (j+1) = pref n j ++ [row n j] := by
  unfold row rowWith pref
  rw [pre]
  generalize h : pre (forb (n-1)) j = L
  have e : L.length = j := h ▸ len_pre (forb (n-1)) j
  simp [List.getD,e]

lemma pref_sum (n j : ℕ) : (pref n j).sum = ∑ i ∈ Finset.range j, row n i := by
  induction j with
  | zero => simp [pref,pre]
  | succ j ih => simp [pref_step,Finset.sum_range_succ,ih]

lemma pref_mem {x : ℕ} (n j : ℕ) :
    x ∈ pref n j ↔ ∃ i, i < j ∧ row n i = x := by
  induction j with
  | zero => simp [pref,pre]
  | succ j ih =>
    rw [pref_step,List.mem_append,ih,List.mem_singleton]
    constructor
    · rintro (⟨i,h,e⟩|e)
      · exact ⟨i,by omega,e⟩
      · exact ⟨j,by omega,e.symm⟩
    · rintro ⟨i,h,e⟩
      by_cases t : i = j
      · subst i; exact Or.inr e.symm
      exact Or.inl ⟨i,by omega,e⟩

lemma psum_iff {n t : ℕ} : t ∈ psums (row n) ↔ ∃ j, 1 ≤ j ∧ t = (pref n j).sum := by
  constructor
  · rintro ⟨i,h⟩
    exact ⟨i+1,by omega,by rw [pref_sum,h]⟩
  · rintro ⟨j,h,e⟩
    exact ⟨j-1,by rw [Nat.sub_add_cancel h,← pref_sum,e]⟩

lemma forbid_eq (hn : 1 ≤ n) : forb n = forb (n-1) ∪ psums (row n) := by
  obtain _|n := n
  · omega
  · rfl

structure Prefix (n j s u : ℕ) : Prop where
  sum : (pref n j).sum = s
  mask : ∀ i, on u i ↔ i = 0 ∨ i ∈ pref n j

lemma empty_prefix (n : ℕ) : Prefix n 0 0 1 := by
  refine ⟨rfl,fun i => ?_⟩
  change on (unit 0) i ↔ _
  simp [on_unit,pref,pre]

lemma advance_pref {s u y : ℕ} (a : Prefix n j s u) (fresh : ¬ on u y)
    (free : s + y ∉ forb (n-1))
    (lower : ∀ i < y, on u i ∨ s+i ∈ forb (n-1)) :
    row n j = y ∧ Prefix n (j+1) (s+y) (u ||| unit y) := by
  have hf := mt (a.mask y).mpr fresh
  have ey : y = sInf {i | 0 < i ∧ i ∉ pref n j ∧ (pref n j).sum+i ∉ forb (n-1)} := by
    have h : IsLeast {i | 0 < i ∧ i ∉ pref n j ∧ (pref n j).sum+i ∉ forb (n-1)} y := by
      refine ⟨⟨Nat.pos_of_ne_zero (not_or.mp hf).1,(not_or.mp hf).2,by rw [a.sum]; exact free⟩,?_⟩
      rintro i ⟨hi,hni,hfree⟩
      by_contra! h
      rcases lower i h with t|t
      · exact hni (((a.mask i).mp t).resolve_left (by omega))
      · exact hfree (a.sum.symm ▸ t)
    exact h.csInf_eq.symm
  have r : row n j = y := by
    have e : pref n (j+1) = pref n j ++ [y] := by rw [ey]; rfl
    rw [pref_step] at e
    simpa using e
  refine ⟨r,⟨by simp [pref_step,r,a.sum],fun i => ?_⟩⟩
  simp only [pref_step,r,List.mem_append,List.mem_singleton,on_or,on_unit,a.mask]
  tauto

lemma first_three : first 3 = 4 := by decide +kernel

lemma large_index (hf : K < first n) : 4 ≤ n := by
  have z : first 0 = 0 := by decide +kernel
  unfold K at hf
  by_contra! h
  interval_cases n <;> simp [z,first_one,first_two,first_three] at hf

def Early (n t : ℕ) := ∃ j, 1 ≤ j ∧ j ≤ size n ∧ t = (pref n j).sum
def Late (Q : ℕ → Layer) (n t : ℕ) := ∃ j, K < j ∧ Site Q n j t
def limitE (n : ℕ) := if first n ≤ K then tri K else tri K + first n + W

def Occupied (Q : ℕ → Layer) (n t : ℕ) : Prop :=
  t = 0 ∨ (t ≤ tri K + B ∧ future Q K t) ∨ ∃ i, InRows i ∧ i ≤ n ∧ Early i t

structure History (Q : ℕ → Layer) (n : ℕ) : Prop where
  sums : ∀ t, t ∈ forb n ↔ ∃ i, InRows i ∧ i ≤ n ∧ (Early i t ∨ Late Q i t)
  bound : ∀ i, InRows i → i ≤ n → ∀ t, Early i t → t ≤ limitE i
  triangle : 1 ≤ n → tri K ∈ forb n


variable {i : ℕ}

lemma past_of_first (hn : InRows n) (hi : InRows i) (h : first i < first n) : i ≤ n-1 := by
  rcases lt_trichotomy i n with t|rfl|t
  · omega
  · omega
  · have := (increasing hn hi t).1; omega

lemma later_too_high (hn : InRows n) (hi : InRows i) (hk : K ≤ k)
    (ha : k+2 ≤ first n) (hj : k < j) (s : Site Q i j t)
    (ht : t ≤ tri k + first n + W) : i ≤ n-1 := by
  apply past_of_first hn hi
  by_contra! he
  have big : W < k := by unfold W; unfold K at hk; omega
  rcases s with ⟨_,e⟩|⟨a,e⟩
  · have := tri_step hj
    unfold landAt at e
    omega
  have hm := (info hi).next (large_index (by omega : K < first i))
  have a1 := tri_step (show k < first i - 1 by omega)
  have a2 := tri_step (show first i - 1 < first i by omega)
  have a3 := tri_step (show first i < j by omega)
  omega

lemma site_upper (A : Atlas Q U) (hi : InRows i) (hj : K < j) (s : Site Q i j t) :
    t ≤ tri j + first i + W := by
  rcases s with ⟨ha,e⟩|⟨_,e⟩
  · have h := (info hi).bound
    have := (A.legal j hj (by omega) (first i) ⟨on_starts.mpr ⟨i,hi,rfl⟩,ha⟩).bounded
    unfold landAt at e
    omega
  · omega

lemma empty_history (Q : ℕ → Layer) : History Q 0 := by
  constructor
  · intro t
    simp [forb,InRows]
  · rintro i ⟨hi,_⟩ h; omega
  · omega

lemma early_seen (hn : InRows n) (H : History Q (n-1)) (ht : t ≤ limitE n) :
    Occupied Q (n-1) t ↔ t = 0 ∨ t ∈ forb (n-1) := by
  rw [Occupied,H.sums]
  apply or_congr_right
  have hb := (info hn).bound
  unfold limitE at ht
  constructor
  · rintro (⟨_,n',h',j,hj,s⟩|⟨i,hi,le,e⟩)
    · obtain a|a := (info hn).side
      · rw [if_pos a] at ht
        have := site_low s (by omega)
        have := tri_mono (show K ≤ j-1 by omega)
        omega
      · rw [if_neg (by omega)] at ht
        exact ⟨n',h',later_too_high hn h' le_rfl (by omega) hj s ht,Or.inr ⟨j,hj,s⟩⟩
    · exact ⟨i,hi,le,Or.inl e⟩
  · rintro ⟨i,hi,le,e|⟨j,hj,s⟩⟩
    · exact Or.inr ⟨i,hi,le,e⟩
    exact Or.inl ⟨by split at ht <;> omega,i,hi,j,hj,s⟩

lemma late_block (A : Atlas Q U) (hn : InRows n) (H : History Q (n-1))
    (hk : K < k) (ha : k+2 ≤ first n) (hz : z ≤ first n + W)
    (b : on (U k) z ∨ same k (Q k) (first n) z) :
    tri k + z ∈ forb (n-1) := by
  have hb := (info hn).bound
  rw [H.sums]
  rcases b with t|⟨f,⟨a,b⟩,c,e⟩
  · obtain ⟨i,hi,j,hj,s⟩ := (A.sound k hk.le (by omega) z (by omega)).mp t
    exact ⟨i,hi,later_too_high hn hi hk.le ha hj s (by omega),Or.inr ⟨j,lt_trans hk hj,s⟩⟩
  · obtain ⟨i,hi,rfl⟩ := on_starts.mp a
    exact ⟨i,hi,past_of_first hn hi c,Or.inr ⟨k,hk,Or.inl ⟨b,by rw [e]⟩⟩⟩

lemma late_free (A : Atlas Q U) (hn : InRows n) (H : History Q (n-1))
    (hk : K < k) (ha : k+2 ≤ first n) :
    tri k + landAt (Q k) (first n) ∉ forb (n-1) := by
  have hb := (info hn).bound
  have active' : Active k (first n) := ⟨on_starts.mpr ⟨n,hn,rfl⟩,ha⟩
  have u := A.free k hk (by omega) _ active'
  have v := (A.legal k hk (by omega) _ active').bounded
  have big : W < k := by unfold W; unfold K at hk; omega
  rw [H.sums]
  rintro ⟨i,hi,le,h⟩
  have hpos := hn.1
  have lt := (increasing hi hn (by omega)).1
  rcases h with e|⟨j,hj,s⟩
  · have ht := H.bound i hi le _ e
    have := tri_step hk
    unfold limitE landAt at ht
    split at ht <;> omega
  rcases lt_trichotomy j k with h|rfl|h
  · have a := site_upper A hi hj s
    have := tri_step h
    unfold landAt at a
    omega
  · rcases s with ⟨a,b⟩|⟨_,b⟩
    · exact u.2 ⟨first i,⟨on_starts.mpr ⟨i,hi,rfl⟩,a⟩,lt,Nat.add_left_cancel b⟩
    · unfold landAt at b; omega
  · exact u.1 ((A.sound k hk.le (by omega) _ (by unfold landAt; omega)).mpr ⟨i,hi,j,h,s⟩)


def Visits (n j t : ℕ) := ∃ i, 1 ≤ i ∧ i ≤ j ∧ t = (pref n i).sum

variable {o : Out} {x y r : ℕ}

lemma visits_succ : Visits n (j+1) t ↔ Visits n j t ∨ t = (pref n (j+1)).sum := by
  constructor
  · rintro ⟨i,a,b,e⟩
    by_cases h : i = j+1
    · exact Or.inr (h ▸ e)
    exact Or.inl ⟨i,a,by omega,e⟩
  · rintro (⟨i,a,b,e⟩|e)
    · exact ⟨i,a,by omega,e⟩
    · exact ⟨j+1,by omega,le_rfl,e⟩

def Accurate (Q : ℕ → Layer) (n lo hi w : ℕ) :=
  ∀ t < hi, on w t ↔ t < lo ∨ Occupied Q n t

structure Path (Q : ℕ → Layer) (n lo j s u : ℕ) : Prop where
  pre : Prefix n j s u
  peak : ∀ t, Visits n j t → t ≤ s
  start : 0 < j → row n 0 = first n
  prior : j < size n → ∀ y, s+y < lo → on u y ∨ Occupied Q (n-1) (s+y)

structure Local (Q : ℕ → Layer) (n lo w j : ℕ) (o : Out) : Prop where
  valid : Path Q n lo j o.s o.u
  bits : ∀ t, on o.w t ↔ on w t ∨ lo ≤ t ∧ Visits n j t

variable {lo hi : ℕ}

lemma initial_path (Q : ℕ → Layer) (n : ℕ) : Path Q n 1 0 0 1 := by
  refine ⟨empty_prefix n,?_,by omega,?_⟩
  · rintro t ⟨i,a,b,_⟩; omega
  intro _ i hi
  exact Or.inl ((empty_prefix n).mask i |>.mpr (Or.inl (by omega)))

lemma local_init {s u : ℕ} (hp : Path Q n lo j s u) (hs : s < lo) :
    Local Q n lo w j ⟨s,u,w,true⟩ := by
  refine ⟨hp,fun t => ?_⟩
  exact (or_iff_left (fun h => by have := hp.peak t h.2; omega)).symm

lemma get_occupied (H : History Q (n-1)) (hn : InRows n) (a : Prefix n j o.s o.u)
    (b : o.s+y ≤ limitE n) (h : on o.u y ∨ Occupied Q (n-1) (o.s+y)) :
    on o.u y ∨ o.s+y ∈ forb (n-1) := by
  rcases h with t|t
  · exact .inl t
  rcases (early_seen hn H b).mp t with e|e
  · exact .inl ((a.mask y).mpr (Or.inl (by omega)))
  exact .inr e

lemma local_move (hn : InRows n) (H : History Q (n-1)) (acc : Accurate Q (n-1) lo hi w)
    (a : Local Q n lo w j o) (hs : o.s+y < hi) (bound : o.s+y ≤ limitE n)
    (hj : j < size n) (hy : j = 0 → y = first n) (ok : (move w y o).ok = true) :
    Local Q n lo w (j+1) (move w y o) ∧
    ∀ t < lo, Visits n j t ↔ Visits n (j+1) t := by
  simp only [move,Bool.and_eq_true,greedy_iff,on_or,on_right,not_or] at ok
  have fresh := ok.2.1.2
  have no := ok.2.1.1
  rw [Nat.add_comm,acc _ hs,not_or] at no
  have free : o.s+y ∉ forb (n-1) := fun t => no.2 ((early_seen hn H bound).mpr (.inr t))
  have lower : ∀ i < y, on o.u i ∨ o.s+i ∈ forb (n-1) := by
    intro i h
    refine get_occupied (o:=o) H hn a.valid.pre (by omega) ?_
    by_cases e : o.s+i < lo
    · exact a.valid.prior hj i e
    rcases ok.2.2 i h with t|t
    · rw [Nat.add_comm,acc _ (by omega)] at t
      exact Or.inr (t.resolve_left e)
    exact Or.inl t
  obtain ⟨e,g⟩ := advance_pref a.valid.pre fresh free lower
  have hl : lo ≤ o.s+y := by omega
  refine ⟨⟨⟨g,?_,?_,?_⟩,?_⟩,?_⟩
  · intro t h
    rcases visits_succ.mp h with u|u
    · exact (a.valid.peak t u).trans (Nat.le_add_right _ _)
    rw [u,g.sum]; exact le_rfl
  · intro _
    by_cases h : j = 0
    · rw [← hy h,← e,h]
    exact a.valid.start (by omega)
  · intro _ i h
    change o.s+y+i < lo at h
    omega
  · intro t
    simp only [move,on_or,on_unit,visits_succ,g.sum,a.bits]
    by_cases eq : t = o.s+y
    · subst t; tauto
    tauto
  · intro t ht
    rw [visits_succ,g.sum,or_iff_left (by omega)]

lemma walk_back (ok : (walk w f x j o).ok = true) :
    o.ok = true ∧ o.s ≤ (walk w f x j o).s := by
  induction x generalizing j o with
  | zero => exact ⟨ok,le_rfl⟩
  | succ x ih =>
    rw [walk] at ok ⊢
    obtain ⟨a,b⟩ := ih ok
    simp only [move,Bool.and_eq_true] at a
    exact ⟨a.1,le_trans (Nat.le_add_right _ _) b⟩

lemma local_walk (hn : InRows n) (H : History Q (n-1)) (acc : Accurate Q (n-1) lo hi w)
    (a : Local Q n lo w j o) (hsize : j+x ≤ size n)
    (ok : (walk w (first n) x j o).ok = true)
    (hs : (walk w (first n) x j o).s < hi)
    (bound : (walk w (first n) x j o).s ≤ limitE n) :
    Local Q n lo w (j+x) (walk w (first n) x j o) ∧
    ∀ t < lo, Visits n j t ↔ Visits n (j+x) t := by
  induction x generalizing j o with
  | zero => exact ⟨a,fun _ _ => Iff.rfl⟩
  | succ x ih =>
    rw [walk] at ok hs bound ⊢
    obtain ⟨go,le⟩ := walk_back ok
    have qa := local_move hn H acc a (lt_of_le_of_lt le hs) (le.trans bound)
      (by omega) (by intro h; rw [if_pos h]) go
    have v := ih qa.1 (by omega) ok hs bound
    rw [show j+(x+1) = j+1+x by omega]
    exact ⟨v.1,fun t ht => (qa.2 t ht).trans (v.2 t ht)⟩

lemma size_pos (n : ℕ) : 1 ≤ size n := by unfold size K; split_ifs <;> decide
-- The full shifted-triangular tails.

def Packed (Q : ℕ → Layer) (n k : ℕ) :=
  Prefix n (k+1) (total k (first n) ((Q k).atF (first n)))
    (poss k (first n) ((Q k).atF (first n)))

def offset (n : ℕ) := if n = 1 then 0 else 1

def Ended (n j : ℕ) := ∃ s u, Prefix n (j-offset n) s u ∧
  s + missing n = tri j ∧ ∀ i, on u i ↔ i ≤ j ∧ (n = 1 ∨ i ≠ missing n)

lemma Ended.sum (h : Ended n j) : (pref n (j-offset n)).sum + missing n = tri j := by
  obtain ⟨_,_,a,b,_⟩ := h
  rw [a.sum,b]

lemma pack_step (A : Atlas Q U) (hn : InRows n) (H : History Q (n-1))
    (hk : K < k) (ha : k+2 ≤ first n) (prev : Packed Q n (k-1)) : Packed Q n k := by
  have hb := (info hn).bound
  have v := A.legal k hk (by omega) _ ⟨on_starts.mpr ⟨n,hn,rfl⟩,ha⟩
  let a := (Q (k-1)).atF (first n)
  let b := (Q k).atF (first n)
  have ea : extra a ≤ W := v.prev
  have eb : extra b ≤ W := v.bounded
  have hw : W ≤ k := by unfold K at hk; unfold W; omega
  have hp := tri_pred (show 1 ≤ k by omega)
  have eq : total (k-1) (first n) a + pick k a b = total k (first n) b := by
    unfold total pick
    omega
  have free : total (k-1) (first n) a + pick k a b ∉ forb (n-1) := by
    rw [eq,total,add_assoc]
    exact late_free A hn H hk ha
  have lo : ∀ i < pick k a b, on (poss (k-1) (first n) a) i ∨
      total (k-1) (first n) a + i ∈ forb (n-1) := by
    intro i hi
    rcases v.lower i hi with u|⟨z,_,e,t⟩
    · exact Or.inl u
    · change z+k = first n+extra a+i at e
      unfold pick at hi
      rw [show total (k-1) (first n) a + i = tri k + z by unfold total; omega]
      exact Or.inr (late_block A hn H hk ha (by omega) t)
  unfold Packed at prev
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at prev
  have r := (advance_pref prev v.fresh free lo).2
  rw [v.update] at r
  unfold Packed
  rw [← eq]
  exact r

lemma packed (A : Atlas Q U) (hn : InRows n) (H : History Q (n-1))
    (init : Packed Q n K) (hk : K ≤ k) (ha : k+2 ≤ first n) : Packed Q n k := by
  induction k, hk using Nat.le_induction with
  | base => exact init
  | succ k hk ih => exact pack_step A hn H (by omega) ha (ih (by omega))

lemma large_end (A : Atlas Q U) (hn : InRows n) (H : History Q (n-1))
    (big : K+3 ≤ first n) (init : Packed Q n K) : Ended n (front n) := by
  let k := first n-2
  have hk : K < k := by unfold k; omega
  have ha : first n = k+2 := by unfold k; omega
  have hb := (info hn).bound
  have hi := large_index (show K < first n by omega)
  have hm := (info hn).next hi
  have r := packed A hn H init hk.le ha.ge
  have t := A.last k hk (by omega) _ ⟨on_starts.mpr ⟨n,hn,rfl⟩,ha.ge⟩ ha
  unfold Packed at r
  rw [t,total,zero_extra,add_zero] at r
  rw [front,max_eq_right (by omega : K ≤ first n),Ended,offset,if_neg (by omega)]
  refine ⟨tri k + first n,poss k (first n) 0,?_,?_,?_⟩
  · rw [show first n-1 = k+1 by omega]; exact r
  · rw [ha,tri_succ,tri_succ]; omega
  · intro i
    have hw : W ≤ k := by unfold W; unfold K at hk; omega
    rw [zero_poss hw]
    omega

lemma check_bound (h : checkEnd n x o = true) : o.s ≤ limitE n := by
  unfold checkEnd at h
  unfold limitE
  split at h <;> simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,total] at h <;>
    split <;> omega

lemma small_end (hn : InRows n) (small : first n ≤ K) (a : Prefix n (size n) o.s o.u)
    (h : checkEnd n x o = true) : Ended n (front n) := by
  rw [checkEnd,if_pos small,Bool.and_eq_true,beq_iff_eq,beq_iff_eq] at h
  have hm := (info hn).small
  have eq : K-offset n = size n := by unfold size offset; split_ifs <;> omega
  rw [front,max_eq_left small,Ended,eq]
  refine ⟨o.s,o.u,a,h.1,?_⟩
  intro i
  rw [h.2,finish]
  split
  · rw [on_low]; omega
  · rw [on_xor,on_low,on_unit,front,max_eq_left small]; omega

lemma pack_init (big : K < first n) (a : Prefix n (size n) o.s o.u)
    (h : checkEnd n ((Q K).atF (first n)) o = true) : Packed Q n K := by
  have hi := large_index big
  rw [checkEnd,if_neg (by omega),Bool.and_eq_true,Bool.and_eq_true,beq_iff_eq,beq_iff_eq] at h
  rw [size,if_neg (by omega),if_neg (by omega),h.1.2,h.2] at a
  exact a


lemma at_front (n : ℕ) : K ≤ front n ∧ first n ≤ front n :=
  ⟨le_max_left _ _,le_max_right _ _⟩

lemma early_front (hn : InRows n) : limitE n ≤ tri (front n) := by
  unfold limitE front
  split
  · exact tri_mono (le_max_left _ _)
  next h =>
    have side := (info hn).side.resolve_left h
    rw [max_eq_right (by omega : K ≤ first n)]
    have := tri_step (show K < first n-1 by omega)
    have := tri_step (show first n-1 < first n by omega)
    have : W ≤ K := by decide
    omega

lemma tail_free (A : Atlas Q U) (hn : InRows n) (H : History Q (n-1))
    (hj : front n ≤ j) (he : t + missing n = tri (j+1)) : t ∉ forb (n-1) := by
  have s := (info hn).small
  obtain ⟨ka,fa⟩ := at_front n
  rw [tri_succ] at he
  rw [H.sums]
  rintro ⟨i,hi,le,h⟩
  have hpos := hn.1
  have ⟨lt,ml,_⟩ := increasing hi hn (by omega)
  rcases h with e|⟨k,hk,q⟩
  · have a := H.bound i hi le _ e
    have b := early_front hi
    have := tri_mono (show front i ≤ j by unfold front; omega)
    omega
  · have a := site_upper A hi hk q
    rcases q with ⟨ha,_⟩|⟨_,e⟩
    · have := tri_step (show k < first i-1 by omega)
      have := tri_step (show first i-1 < first i by omega)
      have := tri_mono (show first i ≤ j by omega)
      have : W ≤ K := by decide
      omega
    · rcases le_or_gt k j with h|h
      · have := tri_mono h; omega
      · have h' := tri_mono (show j+1 ≤ k by omega)
        rw [tri_succ] at h'; omega

lemma triangle_present (H : History Q (n-1)) (hn : 1 < n) (hj : K ≤ j) :
    tri j ∈ forb (n-1) := by
  rcases hj.eq_or_lt with rfl|h
  · exact H.triangle (by omega)
  rw [H.sums]
  exact ⟨1,by unfold InRows; omega,by omega,Or.inr ⟨j,h,Or.inr
    ⟨by have : missing 1 = 0 := rfl; unfold K at h; omega,by rfl⟩⟩⟩

lemma end_step (A : Atlas Q U) (hn : InRows n) (H : History Q (n-1))
    (hj : front n ≤ j) (a : Ended n j) : Ended n (j+1) := by
  obtain ⟨s,u,g,e,b⟩ := a
  have ⟨ka,fa⟩ := at_front n
  have lo : ∀ i < j+1, on u i ∨ s+i ∈ forb (n-1) := by
    intro i hi
    rw [b]
    by_cases y : n = 1 ∨ i ≠ missing n
    · exact Or.inl ⟨by omega,y⟩
    push Not at y
    have hpos := hn.1
    exact Or.inr (by rw [y.2,e]; exact triangle_present H (by omega) (by omega))
  have eq : s+(j+1)+missing n = tri (j+1) := by rw [tri_succ]; omega
  have h := (advance_pref g (y:=j+1) (by rw [b]; omega) (tail_free A hn H hj eq) lo).2
  have o : offset n ≤ 1 := by unfold offset; split <;> omega
  have kj : 1 ≤ j := by unfold K at ka; omega
  rw [Ended,show j+1-offset n = j-offset n+1 by omega]
  refine ⟨s+(j+1),u ||| unit (j+1),h,eq,fun i => ?_⟩
  have m := (info hn).small
  rw [on_or,b,on_unit]; omega

lemma ended_all (A : Atlas Q U) (hn : InRows n) (H : History Q (n-1))
    (init : Ended n (front n)) (hj : front n ≤ j) : Ended n j := by
  induction j, hj using Nat.le_induction with
  | base => exact init
  | succ j hj ih => exact end_step A hn H hj ih

lemma all_covered (hn : InRows n) (h4 : 4 ≤ n) (hfirst : row n 0 = first n)
    (h : ∀ j, front n ≤ j → Ended n j)
    (m : ℕ) (hm : 0 < m) (hmiss : ∀ a, row n a ≠ m) : m+1 = row n 0 := by
  by_cases e : m = missing n
  · rw [e,hfirst]; exact (info hn).next h4
  obtain ⟨s,u,p,_,b⟩ := h (max (front n) m) (le_max_left _ _)
  have t := ((p.mask m).mp ((b m).mpr ⟨le_max_right _ _,Or.inr e⟩)).resolve_left (by omega)
  obtain ⟨i,_,hi⟩ := (pref_mem _ _).mp t
  exact (hmiss i hi).elim


lemma tail_index (hn : InRows n) (hj : K < j) :
    missing n + 2 ≤ j ↔ front n < j := by
  have hm := (info hn).small
  unfold front
  by_cases h : first n ≤ K
  · omega
  have := (info hn).next (large_index (by omega : K < first n))
  omega

lemma site_from_sum (hn : InRows n) (hi : size n < i) (e : t = (pref n i).sum)
    (packs : ∀ k, K < k → k+2 ≤ first n → Packed Q n k)
    (ends : ∀ j, front n ≤ j → Ended n j) : Late Q n t := by
  by_cases lt : front n < i + offset n
  · have s := (ends (i+offset n) lt.le).sum
    rw [Nat.add_sub_cancel] at s
    have hj := lt_of_le_of_lt (at_front n).1 lt
    exact ⟨i+offset n,hj,Or.inr ⟨(tail_index hn hj).mpr lt,by rw [e]; exact s⟩⟩
  have big : K < first n := by
    by_contra! h
    rw [front,max_eq_left h] at lt
    unfold size at hi
    unfold offset at lt
    split_ifs at hi lt <;> omega
  have hn4 := large_index big
  rw [front,max_eq_right big.le,offset,if_neg (by omega)] at lt
  rw [size,if_neg (by omega),if_neg (by omega)] at hi
  have hk : K < i-1 := by omega
  have ha : i-1+2 ≤ first n := by omega
  have h := (packs (i-1) hk ha).sum
  rw [Nat.sub_add_cancel (show 1 ≤ i by omega)] at h
  exact ⟨i-1,hk,Or.inl ⟨ha,by rw [e,h,total,landAt,add_assoc]⟩⟩

lemma decomp (hn : InRows n)
    (packs : ∀ k, K < k → k+2 ≤ first n → Packed Q n k)
    (ends : ∀ j, front n ≤ j → Ended n j) :
    t ∈ psums (row n) ↔ Early n t ∨ Late Q n t := by
  rw [psum_iff]
  constructor
  · rintro ⟨i,hi,e⟩
    rcases le_or_gt i (size n) with h|h
    · exact Or.inl ⟨i,hi,h,e⟩
    exact Or.inr (site_from_sum hn h e packs ends)
  · rintro (⟨i,a,_,e⟩|⟨j,hj,⟨a,e⟩|⟨a,e⟩⟩)
    · exact ⟨i,a,e⟩
    · exact ⟨j+1,by omega,by rw [(packs j hj a).sum,total,e,landAt,add_assoc]⟩
    · have h := (ends j ((tail_index hn hj).mp a).le).sum
      have o : offset n ≤ 1 := by unfold offset; split <;> omega
      exact ⟨j-offset n,by unfold K at hj; omega,by omega⟩

lemma history_next (hn : InRows n) (H : History Q (n-1))
    (bounded : ∀ t, Early n t → t ≤ limitE n)
    (packs : ∀ k, K < k → k+2 ≤ first n → Packed Q n k)
    (ends : ∀ j, front n ≤ j → Ended n j) : History Q n := by
  have pos := hn.1
  constructor
  · intro t
    rw [forbid_eq pos,Set.mem_union,H.sums,decomp hn packs ends]
    constructor
    · rintro (⟨i,hi,le,h⟩|h)
      · exact ⟨i,hi,by omega,h⟩
      · exact ⟨n,hn,le_rfl,h⟩
    · rintro ⟨i,hi,le,h⟩
      by_cases u : i = n
      · subst i; exact Or.inr h
      exact Or.inl ⟨i,hi,by omega,h⟩
  · intro i hi le t h
    by_cases u : i = n
    · subst i; exact bounded t h
    exact H.bound i hi (by omega) t h
  · intro hn'
    rw [forbid_eq hn',Set.mem_union]
    by_cases h : n = 1
    · subst n
      have ht : front 1 ≤ K := by rw [front,first_one]; unfold K; omega
      have e := (ends K ht).sum
      have a : K-offset 1 ≥ 1 := by decide
      exact Or.inr (psum_iff.mpr ⟨K-offset 1,a,Nat.add_right_cancel (show tri K + missing 1 = (pref 1 (K-offset 1)).sum + missing 1 from e.symm)⟩)
    exact Or.inl (H.triangle (by omega))

def Result (n : ℕ) :=
  4 ≤ n → ∀ m : ℕ, 0 < m → (∀ k, row n k ≠ m) → m+1 = row n 0

-- Join the height bands and induct on the row number.

variable {u v : Sheet} {g0 : Bank} {c : ℕ → Sheet}

def Endpoint (Q : ℕ → Layer) (n : ℕ) (u : Sheet) : Prop :=
  let a := point u n
  Path Q n u.1 a.j a.s a.u ∧ a.s < u.1 ∧ a.s ≤ limitE n

lemma crossingGood (hn : InRows n) (H : History Q (n-1)) (hp : Endpoint Q n u)
    (acc : Accurate Q (n-1) u.1 v.1 g0.w) (ok : (crossing u v n g0).ok = true) :
    Endpoint Q n v ∧
    (∀ t, on (crossing u v n g0).w t ↔ on g0.w t ∨ u.1 ≤ t ∧ Visits n (point v n).j t) ∧
    (∀ t < u.1, Visits n (point u n).j t ↔ Visits n (point v n).j t) := by
  let a := point u n
  let b := point v n
  let o := walk g0.w (first n) (b.j-a.j) a.j ⟨a.s,a.u,g0.w,true⟩
  change ((((((((g0.ok && o.ok) && (o.s == b.s)) && (o.u == b.u)) &&
    (a.j ≤ b.j)) && (b.j ≤ size n)) && (b.s < v.1)) &&
    (b.s ≤ tri K + (if first n ≤ K then 0 else first n+W))) &&
    ((b.j == size n) || cap g0.w v.1 b)) = true at ok
  simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_,go⟩,es⟩,eu⟩,le⟩,sz⟩,lt⟩,bo⟩,done⟩ := ok
  have bound : b.s ≤ limitE n := by unfold limitE; split_ifs at bo ⊢ <;> omega
  have add : a.j+(b.j-a.j) = b.j := Nat.add_sub_of_le le
  have h := local_walk hn H acc (local_init hp.1 hp.2.1)
    (x:=b.j-a.j) (by rw [add]; exact sz) go (es.trans_lt lt) (es.trans_le bound)
  rw [add] at h
  have va : Path Q n u.1 b.j b.s b.u := by
    rw [← es,← eu]; exact h.1.valid
  refine ⟨⟨⟨va.pre,va.peak,va.start,?_⟩,lt,bound⟩,h.1.bits,h.2⟩
  intro hj i hi
  change b.j < size n at hj
  change b.s+i < v.1 at hi
  have hc := done.resolve_left (by omega)
  rw [cap,beq_iff_eq,maskEq] at hc
  have t := (on_and.mp ((hc i).mpr (on_low.mpr (by omega)))).1
  rw [on_or,on_right,Nat.add_comm,acc _ hi] at t
  by_cases y : b.s+i < u.1
  · exact va.prior hj i y
  tauto

def bands (z : ℕ) (c : ℕ → Sheet) (m : ℕ) :=
  ∀ i, i < m → bandCheck z c i = true

lemma band_ok {m : ℕ} (h : bands z c m) (hi : i < m) (hn : n ≤ 300) :
    (bandRun z (c i) (c (i+1)) n).ok = true := by
  have h0 := h i hi
  rw [bandCheck,Bool.and_eq_true] at h0
  have h0 := h0.2
  induction hn using Nat.decreasingInduction with
  | self => exact h0
  | of_succ j _ ih =>
    simp only [bandRun,crossing,Bool.and_eq_true] at ih
    exact ih.1.1.1.1.1.1.1.1

lemma band_mono {m : ℕ} (h : bands z c m) {i j : ℕ} (le : i ≤ j) (hj : j ≤ m) :
    (c i).1 ≤ (c j).1 := by
  induction j, le using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    have eq := h j hj
    rw [bandCheck,Bool.and_eq_true,decide_eq_true_eq] at eq
    have lt := eq.1
    exact le_trans (ih (by omega)) lt.le

def hits (z : ℕ) (c : ℕ → Sheet) (i n : ℕ) := (bandRun z (c i) (c (i+1)) n).w
def Seen (Q : ℕ → Layer) (z : ℕ) (c : ℕ → Sheet) (m n : ℕ) :=
  ∀ i, i < m → Accurate Q n (c i).1 (c (i+1)).1 (hits z c i n)

lemma through {m : ℕ} (h : bands z c m) (hn : InRows n) (H : History Q (n-1))
    (seed : Endpoint Q n (c 0)) (acc : Seen Q z c m (n-1)) (hj : j ≤ m) :
    Endpoint Q n (c j) ∧ ∀ i, i < j → ∀ t < (c (i+1)).1,
    on (hits z c i n) t ↔ on (hits z c i (n-1)) t ∨ (c i).1 ≤ t ∧ Visits n (point (c j) n).j t := by
  induction j with
  | zero => exact ⟨seed,by intro i hi; omega⟩
  | succ j ih =>
    obtain ⟨hp,prev⟩ := ih (by omega)
    have go := band_ok h (show j < m by omega) hn.2
    have eq : bandRun z (c j) (c (j+1)) n =
        crossing (c j) (c (j+1)) n (bandRun z (c j) (c (j+1)) (n-1)) := by
      cases n with
      | zero => exact (Nat.not_succ_le_zero _ hn.1).elim
      | succ n => rfl
    rw [eq] at go
    obtain ⟨next,own,prior⟩ := crossingGood hn H hp (acc j (by omega)) go
    refine ⟨next,?_⟩
    intro i hi t ht
    by_cases e : i = j
    · subst i
      unfold hits
      rw [eq]
      exact own t
    · have hh := band_mono h (show i+1 ≤ j by omega) (by omega)
      rw [← prior t (lt_of_lt_of_le ht hh)]
      exact prev i (by omega) t ht


lemma occ_next (hn : InRows n) : Occupied Q n t ↔ Occupied Q (n-1) t ∨ Early n t := by
  have pos := hn.1
  unfold Occupied
  constructor
  · rintro (h|h|⟨i,hi,le,e⟩)
    · exact Or.inl (.inl h)
    · exact Or.inl (.inr (.inl h))
    by_cases a : i = n
    · subst i; exact Or.inr e
    exact Or.inl (.inr (.inr ⟨i,hi,by omega,e⟩))
  · rintro ((u|u|⟨i,hi,le,e⟩)|e)
    · exact Or.inl u
    · exact Or.inr (.inl u)
    · exact Or.inr (.inr ⟨i,hi,by omega,e⟩)
    exact Or.inr (.inr ⟨n,hn,le_rfl,e⟩)

lemma init_seen (A : Atlas Q U) {m : ℕ} (low1 : (c 0).1 = 1)
    (h : bands (U K) c m) : Seen Q (U K) c m 0 := by
  intro i hi t ht
  have lo := band_mono h (show 0 ≤ i by omega) hi.le
  rw [low1] at lo
  have kb : K ≤ B := by decide
  have em : ¬ ∃ j, InRows j ∧ j ≤ 0 ∧ Early j t := by
    rintro ⟨j,⟨a,_⟩,e,_⟩; omega
  simp only [hits,bandRun,initial,on_or,on_left,on_and,clip,on_low,Occupied,ht,and_true,em,or_false]
  constructor
  · rintro (a|⟨a,b,d⟩)
    · exact Or.inl a
    have q := (A.sound K le_rfl kb _ (show t-tri K ≤ B by omega)).mp b
    rw [Nat.add_sub_of_le a] at q
    exact Or.inr (.inr ⟨by omega,q⟩)
  · rintro (a|a|⟨a,b⟩)
    · exact Or.inl a
    · exact Or.inl (by omega)
    have tg := site_future b
    exact Or.inr ⟨by omega,(A.sound K le_rfl kb _ (by omega)).mpr
      (by rwa [Nat.add_sub_of_le (by omega)]),by omega⟩

def endsCheck (l : Layer) (c : Sheet) (n : ℕ) : Bool :=
  let a := point c n
  (a.j == size n) && checkEnd n (l.atF (first n)) ⟨a.s,a.u,0,true⟩

lemma all_rows (A : Atlas Q U) {m : ℕ}
    (base : c 0 = (1,0,0)) (h : bands (U K) c m)
    (e : ∀ i, InRows i → endsCheck (Q K) (c m) i = true) (hn : n ≤ 300) :
    History Q n ∧ Seen Q (U K) c m n ∧ ∀ i, 1 ≤ i → i ≤ n → Result i := by
  induction n with
  | zero =>
    exact ⟨empty_history Q,init_seen A (by rw [base]) h,by intros; omega⟩
  | succ n ih =>
    obtain ⟨H,S,R⟩ := ih (by omega)
    have hr : InRows (n+1) := ⟨by omega,hn⟩
    have seed : Endpoint Q (n+1) (c 0) := by
      rw [base]
      have init : point (1,0,0) (n+1) = ⟨0,0,1⟩ := by simp [point]
      unfold Endpoint
      simp only [init]
      exact ⟨initial_path Q _,by omega,Nat.zero_le _⟩
    obtain ⟨hp,bits⟩ := through h hr H seed S (le_refl m)
    let a := point (c m) (n+1)
    have endOk := e (n+1) hr
    simp only [endsCheck,Bool.and_eq_true,beq_iff_eq] at endOk
    have hj : a.j = size (n+1) := endOk.1
    have path : Path Q (n+1) (c m).1 (size (n+1)) a.s a.u := by rw [← hj]; exact hp.1
    have bounded : ∀ t, Early (n+1) t → t ≤ limitE (n+1) :=
      fun t ht => le_trans (path.peak t ht) hp.2.2
    let o : Out := ⟨a.s,a.u,0,true⟩
    have pp : ∀ k, K < k → k+2 ≤ first (n+1) → Packed Q (n+1) k := by
      intro k hk ha
      exact packed A hr H (pack_init (o:=o) (by omega) path.pre endOk.2) hk.le ha
    have t : Ended (n+1) (front (n+1)) := by
      rcases (info hr).side with t|t
      · exact small_end (o:=o) hr t path.pre endOk.2
      exact large_end A hr H t (pack_init (o:=o) (by omega) path.pre endOk.2)
    have ev := fun j hj => ended_all A hr H t (j:=j) hj
    refine ⟨history_next hr H bounded pp ev,?_,?_⟩
    · intro i hi t ht
      rw [bits i hi t ht,Nat.add_sub_cancel,S i hi t ht,endOk.1,occ_next hr,Nat.add_sub_cancel]
      change _ ∨ _ ∧ Early _ _ ↔ _
      by_cases hle : (c i).1 ≤ t
      · tauto
      · have hlt : t < (c i).1 := by omega
        tauto
    · intro i hi hill
      by_cases h' : i = n+1
      · subst i
        exact fun h4 => all_covered hr h4 (path.start (size_pos _)) ev
      exact R i hi (by omega)

variable {α : Type}

lemma sweep_add (step : ℕ → α → α) (a : α) (m n : ℕ) :
    sweep step 0 a (m+n) = sweep step m (sweep step 0 a m) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.add_succ,sweep,sweep,ih,Nat.zero_add]

def check [BEq α] (step : ℕ → α → α) (snap : ℕ → ℕ × α) (i : ℕ) : Bool :=
  let a := snap i
  let b := snap (i+1)
  (a.1 ≤ b.1) && (sweep step a.1 a.2 (b.1-a.1) == b.2)

lemma telescope [BEq α] [LawfulBEq α] (step : ℕ → α → α) (snap : ℕ → ℕ × α)
    (a : α) (b N : ℕ) (init : snap 0 = (0,a)) (done : (snap b).1 = N)
    (good : ∀ i, i < b → check step snap i = true) :
    sweep step 0 a N = (snap b).2 := by
  subst N
  induction b with
  | zero => rw [init]; rfl
  | succ b ih =>
    have h := good b (by omega)
    simp only [check,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
    have t := ih (fun i hi => good i (by omega))
    conv_lhs => arg 4; rw [← Nat.add_sub_of_le h.1]
    rw [sweep_add,t]; exact h.2


lemma certify (p : ℕ → ℕ) (c : ℕ → Sheet) (m : ℕ) (l : Layer) (v : Col)
    (top : sweep (reverseStep p) 0 base (B-K) = v) (bottom : v.ok = true)
    (join : fits v.req l = true)
    (seed : c 0 = (1,0,0)) (b : bands v.seen c m)
    (e : ∀ i, InRows i → endsCheck l (c m) i = true) :
    ∀ n, 1 ≤ n → n ≤ 300 → Result n := by
  change col p K = v at top
  have u : (col p K).ok = true := by rw [top,bottom]
  have h : fits (col p K).req l = true := by rw [top,join]
  have A := grid_correct u h
  rw [← top] at b
  have g : grid p l K = l := by rw [grid,if_pos rfl]
  rw [← g] at e
  exact (all_rows A seed b e (le_refl 300)).2.2

def finCheck (l : Layer) (c : Sheet) : ℕ → Bool
  | 0 => true
  | i+1 => finCheck l c i && endsCheck l c (i+1)

lemma checks_ok {m : ℕ} (h : finCheck l u m = true) (hi : InRows i) (le : i ≤ m) :
    endsCheck l u i = true := by
  have := hi.1
  induction m with
  | zero => omega
  | succ m ih =>
    rw [finCheck,Bool.and_eq_true] at h
    by_cases e : i = m+1
    · rw [e]; exact h.2
    exact ih h.1 (by omega)
-- Pages of 256 layers. Each has eight pointers to runs of local records.
-- An exception specifies a row in nine bits and a transition in eight bits.
def pairs : ℕ := 0xe00db8d01cb5c0b670d80d358c52a3bca42f9e8967b0edecab70aab893eea53069c45471b48c802ad5da7d709f69c624cd95b31eb51779301e3584d494259988a26232bd76a34912a3290680e12098385b2213db61199d2e5ad64246d20548493619c14a75070135480955904cc4663990d71d630d5c468219a71d3d164b1ce21038a34f11629b7016055896c3a0015840b3077682dc00c6462594523443c220a0cf74038504d1c808e40349d44104015010919124628b4802d21c42020480072811050ca1462430892c018b1020040831410451800c60810020c0043

def expand : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, v =>
    let f := first (v%512)
    let c := (pairs >>> (12*((v >>> 9)%256))) % 4096
    f ||| (c <<< 17) ||| (expand n (v >>> 17) <<< 29)

def scan (i : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, v =>
    let j := v%32
    let r := (v >>> 5)%64
    if r = 0 ∨ i < j then 0
    else if i = j then r ||| (expand r (v >>> 11) <<< 6)
    else scan i n (v >>> (11+17*r))

def page (i : ℕ) : ℕ :=
 if i < 219 then
   if i < 111 then
     if i < 57 then
       if i < 30 then
         if i < 17 then
           if i < 10 then
             if i < 7 then
               if i < 5 then
                 (((((((0x13e019f8090c0291024e0128c0d5e08b2095980b0c119606dd027404bd802040503048281c40424a9fc4c92006e023c01a180d3800a1035180294014c04b0055908acc2d9600e60374053d809ee0902038185c140a140514008c804680a3e01241292b7e00210b12408ce026e033c00224114202a5015301ac01d6618cb09688039411cc06f6087b803e82e041905038509c300e280319048d0046c0e3e092400933bd0421089240cce028902480027c154200cd5f688239415cc00e70276003d805ee02fa027f8640826102d0c008782c6806360b2410930149dae029083c92006303480227c018002cd02683034409a400da0b728239c0dd800f00278833d005ec10ff0082854200212150c0187814684a4c11276f60a49022e0098c153e04a0005502300018804cc036812b4421a404d6016d0639415ce12e9017801bc41de80cfa047f80c140e1003090886014400a2e0118068c84468024c0327874065c0242012500d4002aa056000b100d980cd00f6880b4821ac12db00701d3a419e200f3337d05bfc0206030c0286844400e2e0318078c80c68064ce6408f2068402488425001440ed01b6880b5819b422db01701b3a401d80ef10179b9be831fe0502018181c340620051a06922f80630819e401081091014a00a88097a3ed10f6d03b6c39d202ec007ab0be80e040112028b81c681a3a0f2452e0e61023400a10112206bd056d023a405ea0afa007f84c100216050e018906c5c1e3a012200922560334011f0152204a20254012e409b40ae9147b80bfc0a021504008400c2c221c1d17068e80c884248272c52a0079083e01a880d5026b1035c8331c099a06da0274033d009ea2af70d80844100610030e048b83c74023c0d1f1292014945a58c5004f2027c024c002a009602cb10763803280d9a04cf006c81ba01de810f5037b8740406080110008a80458162e031e0f8f814840e4a0128029488cb1c981a60055000ad0858052c4097602ca0d678836409bc00e10972823d401f804fe01808041426120310068900c54122c171f0d9080ca08a521f2c6e4005c093d80ab4056010b1085d802f425941ccf0668093640dbc08e10a72813b015ea02fc037f00408120a1509078902c58323e1d21259482cb1b88217028f6008d0158882ec117a14ca016783b4015c206e50376003f802020902058281c2402220112028f824840a460f295e0045a052e0118420f604840146892ec157a06ca246e8137c01da12ef0079003d005fc03010581014180a1809110489034680a36111f059081c8c0252e3c0cb40661043d81a10091c04a6005c81330019c04d12a6e81b7c05da14ef027880bc805e804fa0383014240e1817110589004540a300f1a038d80c7c0652eb800bc0061053d81a380120049a005284298057206cc046701b4409b214dd0377843c44de806fa007d804180e12130a178880c542230051d0095b6d012f0218408e80290034d00288054a02a60055002bc017e04c5026382b380db210dd007400bc459e802fb0483054280a183111048c01c740656db014c206740451022a8055e02bf036281b1c099200d9006e00b7405d014f40b83014240e14070c058c01468023c01265960aa205550130c0d9212cc046c80b7009c800f2037a003ec01f819060384834280a1e0115038d00c780a4a03260093aca024b802fc358614cc02680db6409b606e4097309bb805e402fb047e013f80a001305008487c280a1c070f048a814640e4a03276120c2f0220849bc0d2e009b024f04ab4057e1cc3026386b300da056d9036d8539859dc04f2057e01bf80e002305008300c242e14110e0087804402e2a0719098d0047c024a052a8500e2f03208018028de089b034f0029c015404ab0a56812c0096c02c303638d33009aa30d9096d003740dcc14ee0978043c83e0a03060c850042c421c030f018801444322a01193a8d00c7c064a072a94e0c2e06208117804c0066f054d8229c055406ab035681ac00d6c16cc006901b5409ac22da016e8038c21dc14f0017902c140616250e03888144c02300319368d00489f3038b8cc82005b032f01284154e04aa00630bb3005a406d6076d00b8c05dc06f00083004340e260318028c874680644b14dc82025b003a01a84094406aa04630032861980cf6007d80c18061a0113038c80c68263c05224880e41043a01a8809780ac6016504b3c01da1ef6017d814280626011d0a8f01c88025001294460a740054812cc217800be0a678136811da0af6027e86c281a36031d038f00488024803280194a420154802b4216602bc015f012fc018806cf036d02bb409e604fa007d81bf4020401092c85004501e36011e019100c90024c132c60202ad0459802f4217e02c40075843cc01e810fa017d80c0806125b0a018a034540236091e029000c984658a000001124093c0ab3025b00af4057e04ce02688137405d602f3017a023e809fc0b0a008787c540636171e089003cb15f810e00c92048c034f01ad8097000bc006081b3835a206dd057d0a3f421fc090f0b8a8647812409788870046a004004230015406b8025d00af0418204c32c68803b009ec0cf75c7e80bf8161e2f15059000484024aaf49470066a014000a3 <<< 16384 ||| 0x55410ba39608430c099e5ad1026a84b6409ba00e40176013c40dec0ef7537e804100a162910208a8047c06420523049280499ce038e008e00077024181254013400b0015d1ab04118600cc036785b440daa14d90d6e84b8805c800e6007501bc409f61cfd02818841022162b10308a8847c0e460b25109341b0338021dc0d060493034a80a68015002b00460a130c059818d1036c8737429c402e6107501bec05fa070312820141806160710348a8947c4a4c012a7340055023a029dc010a0090084980aa0158286c300658033801b208dd096f81b88e5d40103038301424023405200292824a97c821540ce80885044813a4c016a00c2036180b2c059c02d9056e8537c4dc8aaea0076803dc060605050384814580634011b0390004840e4a0b2a6f00a55054285a40a5260498015a80b0809b812de036f8038459c830ea017684bbc01e602f7027f004000e0a0716108d80c857b811f831201093034c0029c01b206dc0a6f00b8445c814ef0179803e00dfc09000081034502630251b0095296002d819f80526049c01538236409b600dc036f03b900dde02f8058000c081e282318068d80ca92a8096c08c6069c025d0133815b206db046e0043076300f1b068e81498da0198c013800a9025a81ae80d9c00d5006d82b7001ce00f80186194600a32011b078e844991980254053802a90256842d411aa02db017380be00a061918088c80c6c023a05220493212002c822540d5a00b1045a8033415aa00de006f833b409fe0703008204c281232031d039102c9802569c404b21695015882ad4098c08cd016f00b7c01c20eed097986bfc020603040a850145c6e320121029500cad480113824cc1895004e0027401781ac60b668133809a200db0170813ac01e026f10a79873fc1206070a038b8fc640a400321039530f0327051980538029d025c00af0398c2ecd03670434409b202db0072003940dd600ec01780b3c40de60cfc047f82c0c0a0a01100088834482634051d089000499e7001800ccc0090004f002c00d7002c602660c33405a206d9017200b9405d814f10f7e003f415fe0705048800c443e24151a028e04474064009266da02600239811f80520009b044f002a4195a02b00659003100d9826d7026e81bc409e60afc017e813f816200b12038d04470063a17266580673023d819f8090e029b054f00298014e02a9075687ac8058800cc236b813700dba06f3037f013fc0a26091c028f8048c324cc2c00d20c73033d81a1c114c02a705590233001a02ad7036e013b80dfe010000828142022260519058e01c7c0646aa804d20e73003d00204510e0aa60b6600b400dae06ee007a00c00060a0708068601438062607190092814b144809e805022a870952002f0319804e8027480bd01e181b0e008c81478064a0d260396208003b8421c294802bc09650133409a806e80374813b001e204f402828142802181d0e018c8046c223c0f2650e02772743802700d4812b20a650433409a006d4006d01bb001de08f1087a013e401fa0705038502430121c0113018d80c7973011d4a50e029c0a5901b28059a06d0046d0037005de0af1017a01be405fa0504008282c30161c0313028f0147c0a4001230293b05083a81a1c094006b2096c02b6805b800e0038200c140a1c0516038f01c7c0e401322049186c9c4e5699004ea06a0025e80320199804d0026b88b6009b202e00977803fc020c050d038701c582a4417231a939f4ad41801c808fe048b024b0125c015c12b9005e01af405900ecc036801b5c3db006d93a7780bfc120c070d028c81c8832463727009512cad91009c834fe068b004606a580d2e08ae0a5c80af001860ad8026d9b3bc25e004ff058301430021a0118038c814781a443f27019503cad908316c68fe0086004580a30392c04a6425706ae4118600cd036d89b8409ca04e60e77853c001fa06ff028281c30121a010e018c01c781e44d00000396c00d8127a053f80a180516209603533a2b8697216c3006580b3409a42ce103728439809d000e9017781bc011fa0705138385c34121c051d6fe026c0a3d0ca58e15c16b90c618832c35a414e10173043a005d212ef0978803e415fa2d07178682c380a260118038e8148c0a56c78088a067a174b01294094c28b2175c8cb2c39a406e1017409ba829de04f00a78803e005f2150718868143c36260516018c01c8c024c072b6ba0645004600250612c06a503530aac8617218cb026680b4859d400ee037781bc021e202f8027ebac1c0e1e3513008a06c58064c0127009635c014602250013006b2006201b3419a800dc0070053a805dc00ef0178803f021fa050376838043c02200b13018a0745802480927019633b02250121415280898025782310259800d0076a0135411b802e0027481ba809da08ef027880bf011fa07030082bbc1c0a16090f048800c581a3c0122049202c9ded019280098068500468024c153000aa0857812d8017616c40a660033c41a000d4036a85b700dd244ed027705bbc0de236fd008180c150e0e070b058782c401e3c09220592419012601188051a2093094b81274013e02aa015781ad8057600c30c6201b30019c02cf196800b505db800de027204bac95da1aee0c77803c47dfa0501018181c1c02120511028a0047016451e00cc4007200410021849261497034e80a7c014e08c3026580b385da030dc016f06b9029d63aed0e77023c419fa0701028180c24261e0711038a00c700a3a05257ae005f013900a08050c008e034b81298114e0ac303659034025a212d50970873900dd604ec3276823b815e204f8077e81c0c021c150f00888044c0e3a11250094bd6012f882380d4c0aa) <<< 16384 ||| 0x7005d1834029a204d3116a8538405c806ec177682bb80df001030283814242616010d018701c3c42220313008e81488064a032972a044f784700298117400bb0067b134021a210d3076a8138021c200ec18768a3c809ec04fc00808240c0e0e07090a8580c344a220d14028b80468063a0d1e028f81c8802590500c9e047e003fbd238414c00af005c02ae8117602cf796800b4411a604d4096e81b8005c202ec287901bd80df803010b8181c2c02180d10078a01c5c06341f1e0d8f84c8006590cc0cfc027f154700244013424a6015780ae02d7604c1026182b4c35a804da116e8039425de24f20c8180c301e200b1e1a8f854804e4805276a40084004481a3841220092274d0baec218206c30e6a01b681dba08e50273853bc09e204ff028684c54163e0720239206c9d788313811080289394880a48a53430bb016080b5019b400dd05728139821ce44ef0378803d40dfe13030386854540a34012002910ac903a4ed40008c0e4e023702a1001146a91034d012c4198c00d2006a83b6809b602dd037300b9c95de00f3017a833fc2a0601040084004340e2a071a028d80c800e4407241093bef09168211800d8106e044500a44253a06b1005f87b1805a408d5066b81b6c01d80eef017983bfc0e0603040983024200212030d008a81c6c0244332706943ae0a168291804d8026e0b4505274057e0ac6026902b541dae00db0176003bc4dec04fd147f81410460c0b080184804301a240315028d01474ba420922029217c9c1e50132a81a062d092201224311404930d4e81280096400b7005c81b4805b602ef167b06bf455fe0500008081c103e0c090c0f89014540e34071d31908dc880a4607243893854a9f60891000ea068902450424c693a06a0085900adc057200c3006281330099e0cd6096d0138029ec1cfd037f81c0006020b0602838dc306e24071516908fc880e460d24069381caa158391008c2087503450123c0526369d015900300058602c5036601b3c1dac22da087001bd805fa01000d8381428ae18010e2b89034600232051b0a9083c901e4e0d2a7d406610b3a802280d1e3e9d025a00b00019000cc006783b6811c004fa0180004183a0e070a18860243802223112078c00c640e36072107953490c3a811e40514008d035a012ec059002cc00670233c01be0ae00073033cc0df400fd04830241c0a10010a058700c440230011a009084cada4019e424fa028d025a812e4217604c1016702b3c05be00e3017303bcc05fa17060b8381c20061405110289024600634011d01908148c2a56d1c70fa0482004d01278093e1ab5035c80aec0d8204c4146500b8c020619060c8381c440e240514008b82c60063a0723099406cad83000dc38fa1a82004200a680d3c069f1a5a802e8018610c41565013c401fe03030285004440e2803171194164ad52820dc00a8027d02400d20805080ab5045d00b0c058806ca0378813f405fe0509038500c440a2a012407941fcad52028dc089a0254034002a0809520aba025e0a36c09c804e6037e844240e2a03240c95a030326811fc010826900354802c40d7800c302620034c25ae2adb007001b900dcc04ef02808141806120d16009080488024ab8808d80474023c811ec0cfe128201420b24009440ca9015880b0c0d8804cf10698e35c0db602e00377833f00e02010203830042c02221f16019082488124a0129782066c033a011d40cf2067b1141052404d2a10a20f548a2d0017404ce03678034049a61cd70276813cc09f60efc018100c2c06220515058b01474023c17220592814a00652012b84000000b20074033a801e41d041090234a80a88155204ae155a00ae8219c00cf016800b5c51bc04e8037681bcc21f60501088a81c74063c19220091814900e50092b7be2059022e009d000ea087900410224001222a95085701ad0017204bc016700b3c91aa2ade026f84b8c0dd000e90278003c401f402fb0380804081a060315028b80460023a0923089205cae3f0114400b02459032e011c404ea0a79044105a4005220695005200ab8117210bc3b6a833580dbc10df117180ba40de008f1047d003fc020203020f81814240a280717018c00c746e4609240093814a8be573740ca20258033882a0801062e90024f80a90157204bb015e012f8098a52d50f6b0037805be0ee3027302bc415f404fd017f80c042e061b09038a014647e461724009300c9c0e54712b8b8007304419024009300099034f81280097406bb035f01b140daa0ad6046f01b980dfa2f030e84834301a2807190c92084980254c6c04e6007d0541932400d302099035001ae8017c04cb02688135815bc04f2007c8c40c0210030907860143c1e280119098f0cc981254012c6b4005e013e81210653202be006501b2c0da206d600740a3ac0de400f3107c813ec1a0a0308028501c3c02280118018c854780242052206920bc981654032c772025e034206264194a00a600630232801b400e604740abac09de0cf104798cbe40df6010307828442806280318008e01c7806420722069187c90824ce6018d404a1075280a98017804c1016302b289db400e3017302ba00dd606ef077882bcc09e818f9018180c28021a0510098909c4c06381f230b9213499cb839a800e2009d035080af00d8252da066f8838c01de06f4068001430061a07100a890b44c2e46192409962960231009c4053a049e006704b4409aa04d9036d07b7c49c602ef147a03c000202070c028701c482a265f231c962b50220001180cc40067094c81a7801480ca7025400320199602ce0a68813500daa06d9006d02b7c25c42af4067c003ec01f809010d8701c4c0236832302928149c3a58fd) <<< 16384 ||| 0x2080024600248219c293202a40f5381aa0095a00b6016403b2c099e06d1036a0036405b414e20075803b401de06f4097b8ebe001f208fb017e05c043a1c031b028e014740a406123029201c94224e032c9a6024001248299c08fa0091034c80270093c00a00553802a0215a00ae015b03300019606cf006800b640dc408eb047680bbc01e812f5117bab3e011f20afb0c808140c1a0e010c0487014500a2e051b038e044740e406923089200494124e0d29b64004b022f011e00cfa0291014e01a78054004a3015400ab4055c00b70f6000b2c05a004dd057582bb411e814f5077bb1be015f205010d818ec1c12180b0e038a014580e2e111b018e8148c06480325059383ca6788092c20bc06780042812640d4602b7056001b7425be0af40d7a803dc81f004fc0380814083a066507058611458022e031b008f004840e4605251494814a9d80097801020285034c8031809a800d9026d03374e9be1cf5017b983e021f81102018180418320e4b16018b89c6c063c092108928049ca252072a6de007e004000a04251c12b2006000b180da802d9036d03b74d9be00e00077003bc01e402f5347c00bf009fe0302008280c180a14010e078b11c6c6e42032501938cca5f7009f81100008b114700244094200a40a5904adc017008c002638036819ba1cdf017000bb805de04f10179013f40dfe0504018281c28061c0514288d814807e4201240c94c0d002902a0005160e8e014881a84054810b2065a852dc05700ac0006281b1c05b40edd016f81bc401ec10fd0382004282228251b028e01c800648db004a40482004309a70094a00af005880ac81d6a06b704628037405ec04fa067e00bf40614010b028900c500236071c596047a034100a18593806a51e5300abc05620ac506650133805ba00e90079003cc0df41efc027f8242c0a1c130f03890144c0636271e00910348db5041e800f60082004785270013c00a500538130c018c1eca036700ba405e402f3057e013f40dfe0101028302c2c0e1c230f03899f47806443b2302933890230001e004f4027b01410223c012c049b034e02278014602a51e5300a9c0d8602c605650034891b000da097486bf40602070607878044d223c43230d933a80330001c810f00a8f024a00a580130069b004e02a78054604a409638032005a454d8016d0039801ce14e90075073f40206050500830342812265b1e019187499e3809c814f00489004681a501130029c0d520531c059000d30a6c0039405cc02e7037480ba809d804ee277e80c0c0e0a09060f8502c4c02360b1e0193386001e04224051a0a980e5201b1c259002d3086c00b9421d806ee007e203f4160c0b0a028681448063601210295aa5011e011dc0512008f024f00a90014e00c50a640236009ca08ec0077003d009ec12fa017e3dbf40e1a050e03890248402501b2b6080677014780264213c02a7025a80b14219012c90b6c013780dca12e9057600bb819de04f2017a06bd845f4f8fd08870046c1642132301940a4a86a56e0c08ea047a003f002401132029e025a01ad4059014c900688134809a618d8096d01b7829d20eef03790d3d809f20efa027e03bf4020001070187014582632031b00910548c0a5005291595214ae41049340cea067a103f00a401532009d005181ad0017c00bf03648034005a206d203698536801bc06e9007905bd80df206fc067e80c011e0efb10038b0546406440723069281ca02252072a4395c810a26891f80902029d0151802dc017208be015f80318098e0cc9026680b4009a206da016f0037c25ce04ec0179063d801f028fc1d7ea241c021efd10038c8ec940652012a0395c20000064d023f81a04056e02b9055f00b180d8e0ec9036681b4401b402df117381bb025e802f8157e10bf42a0e030f4a8800464ca4a032a029635f033f8028c019a00d1066c80b681dce04f00078853d001ea00fa037e00bf40e0e130d318804c4c0a2a0117018c8048c324a072c63c046101518233405a20ed9006d8138401da06f00178803cc0de820f5047d003f02a1a050e16880544c0a281b15018b804680a3603230094b5d03308025c013e04b605668134425aa20db0370813ac11da02f3127a82be805f8070d038705440222611140e8a80c680e360329099633c092a011cc01100297014f802c0016a06b6036888b5465b606eb057684c2c921a071000890244c12280315098d1d4b16d8895034e60288015800ad4018812cd076a8636c01f601010081814282a16770d028700c4816261714008b054692e58b681ca80057002c0497838e600740053032a8058804cc0a66803bc4dec08fb028000c0406060108038501c2dfe1a070e0988064500a2a0316038d00474ca58ee440ae0258092c8897804e60274003f81258054c0eaa0256012f0098606cc03668034025c000eb007600bbc59ec0afb038000c22021a1510038a80c74023e29220095014ac5e590e064ae2259072f009fc09021096005501ab00d7806c3006680b4009a204de117000bac05d814f6097d004100a121d0d0388034541a30051b018f8ac880a52032a08958c4b20b8615c1cb20c5e034080a58094002aa065897300018604c6016681b440dbc0ee00071003bc0dec14fa048201c24061a1f15078c01c6c523c131f03910a4900e52092b7ec0448092e839780d4000a60758802c819748ac0016181b1809a600d701710039c05de04f9037d05c10020c0512058a8145c563c391f1592014a81656e540c90145d093c00224014002a6005800ac83d7454c008698135005ae02e7007a81be409fc05032f8200c180e240717008d06c786a3e11240395374021f0197400e42278004100a2401380) <<< 16384 ||| 0x2a00158032d4256e0aba005e002f8298000c800670234c0da800d8006d023d421fc0703388201444022e031a1a8f05c7c0648fcc0c7c005d0139039e005040088014e03ad4096c14b7045e00af80d8002c8106702b4c05b002da0273003bc01e80af5047f004100a0c0107008486c44062e051d058f0647e09030b0187c004b012e801a408d80075003f80a20094a04a9035b042dc2d7800c0006381320019424ce0373003a001d800ee017780bd009f40afe027f80c10220c0307018483430b2220512008a81c740a3c05270294d1107160e8f8049602690336009d404fe06a51e5301aa4116e2ebc005e82300418e06c801650033809a400d6006e00ba005d802ee037d01bfc060c0f0c2d8881c48062a071e02918449c0a5007290095cb0211f001ec4d5616b7205e00af4158000c3126380b380da402d6016e013a0260a0b1100890145c0a340723029300c9e065001292795b2f011f0118400e8027b024c0b2ac25642eb7095d932f0118600c70673043a009de04f2007b033ec0a041505148480c48222e111a028e004800e4d0528049494cade70494420c20274034c00278093e00a30a55802b4015c14b2185b88aec6d8608c700678337409be04e2077300ba00dde44f2017b07bec3604070515848245c0232031a038e08480024f0728059486cae568514404c20086004c80a780d3e02a3085580ab4055c10b2075d95b0c2d8e02cf076e81b7c0dc400e60275003ac95e404f3057d80404b2040108038482c5c063225200493c24a03a571300ca20072023b011e8050c0091014c81284115602b218618631c099600da017301ba811d60ef20379813d409fe0500048096c08020803080084804280a1e051002898046c024405230b939e4a006572ac04e41076083d00a44214284ab025e01b2c05b404db0072003a815d604f11479033cc0dea04fc037f81c0016020b02048200c240614070f03880444c0636092208918649c66510a810ec0477013d00240092c009a0450a1aac096e06bc02670436c09c602e40175033b00de22af20779803ec0df800ff1b820342026160313008e82c88124619287920a76033b80a40252a0696014d02a840d5606b70062003300d9c08db0371803ac1dd810f2017d803f005fe3f04008307c200214150b148b04c60423a0b237503895005100b1005980adb0475803c005e408fc008200414060c0b08018501c2c0a1c0d0f158b054604a3a05240292ac7002c04998392a08a2065c01300098e0aeb0276023c015f8030401828042c0e1c0f0f138981c582230011a008e01c90224a0d270096326012c05198052a0aa20054012d4757006c008638135001ae00d9006d8139809d606ec0578013dc0a00050901858b44c02280116018c0846806380523109283c9c1258f940ccc006d003f0024c05500cb30d5a992e0058e06d4046b8236405b600e30d7301bac19e410f7067f01c000e121513048a00c584a34112319928049c2e58e9010da027e004600a4c01340eb30e5a862e001840ad7026c05b6425be02e30e73003a001d60ef2047b87bf802001113058a034680a3603230c928249c3258e8c007a0a6d004300a300920029a024d812bc096802b501610032c019c06d80c6cafb7c01c202e6017400bac01e416f7007d02bf84200130900868844c3e34071b009102c9c1a53088047a045b014301a402136009c065601abc216812ba006380b2c059cc0df01708138c25c800ea0179013cc31ee08fa198005424061a3313058d00c88024c0f29782065b024200a6c05380eac0057002c0056814ba026001304058e12d6006b9e37c09c210e30a7200ba80de616fa2f8001c256226271a0493004a5b0000003981a10015a02ae0158042e8097c06c003608131801a238d6016b8136049be06e1107181b9009d200f3027a863e8e200010902858143e16262d1a028f05c981252ffc08d60273094a822b4057406be066001b18018e0cc80168873580db000df127184b940dd208f3037a8140402040309038581c3e1a2605150a8d044780a4419260594bfe0032819ac00fa1495024f04ab02d5a12b0025a012ec3d8000c6016387b2005ac00da016f88b9401da0af3088080c080206010400859243cd2260715068c004642234031e039109c8c02511f404ca006b013e811f819280695034f052b0315a14b0035a01aec158002c6056400b6809c80ee5017680c040606210401859dc3c1e300319018d0b48c4250ef004d6067e074a0025409321aac0358012e4197604bf00620135025c206e4128200425021e01133a918cca01a58aec18540469014a81a6439580cb60d5c87aec097a1abf016200320519a04d2036a0538409d80cfd048495c3c02220313028b004740a426d232f94014a47658ee81c5404350334811dc193204a7045607ad839720abb035e872fc11902acd0869033600dc206ec097987bf425fc0b0900858c43c12220716008c80c740e421d2302931c4a02252432c8b20635033b811f41d3200a0035382ab04d600ab6065b832e0057202bf056406b3405a40ed8066c813ac29e604f8067d05bf429fc1305018589c3416220919028f00c8c0e4c0d28049480cb23c011d420fa009901500b2c009620eb7075c0d3341db200e70875843cc21f00efa0c7e81bf82a0a0508168682c640e3c2926079402ca59b819d404fa08990053052c0216204bb006202b3425a400d5006c8137c09ca02e70175823cc09ec02f8007f01c140e10150d00898146c023c0524159309cb1db0118009080a99105304aa0015204ac035800ac4097206bb016204b3445a402d5016c81b7c01c006e5057981bd809f004f9047f01c340a1e0313028d0446c063c0724) <<< 16384 ||| 0x3931f4b21a8198001020684004701260014224a60a5400aa40d5806b90264853341da402e0027981be00df200fd057f004040212010a2287814640e34031b0093814a89658f5000e40281044701a60013a02a10854002e4219206cd006901bcc11fa0301018480c28f21e1b19009000c9c0e540f2c5a60272054700a74055000b5025b00ae411920ccc01690136009be16fd1987874640a34011d008f80c800a4a05290295ad2061b001f0015802b5035b0030c15920ecc036c0137021be04e1177e8140c321e0110018c81c68063a211f029201c94265007290395814b1a8800d41c6c00560636809f0091800960156002d8098402c300620333001a226db036e00b7c0dc212fc187e81c0c12200517128f81c90024a05270a9406cb1d8020d4248802560236039b400fe0089034600a58056c00bd005f0430805883acc026800b448db600dc096e88bf009fc010300858143c2e200717098d024940e4e07280e9640f051a889100cd80c6d0037809fc051200bc015e822f8118404c5216601b40a1b608dc0a6e8038c09dc26f3077e01bf80a04090300830242c0e1e1910118d01488264817250093004a012591b83c8804650736809bc095202bc055f02b080d8a00c9016604b4c25b232db056e06b7405c604e503770b3cc09fa00fe028001c0816060906008382c2c021e0519078d00480264207220a9206494124c03280b964ed0b2201994012e009c03548031c059214d3026c0536401b418db0e6e8439409d814f3007d81bf411fc1100058300c1c061e0719019005484224817260c963ac06158611001040297014e012e8017c02c7006701b4c0db006d9276d00b7405ca06ec0379883ec15fc0300028104c2c0a1e0520039084c880a4603240c93014a00254fac1c560481014101274015e44ba015f13b3801a480da006f003b001da24fb03810542c221e0720249088c88224605270394024a985011f00d02008300460026c0d3a04ac015792ae8a59c08d21f6d0237801c200e8017600bb42216030f008b9246c1a40a52107910248c0e4e172a0096389033e00a0c0518029b0255842b001700eba03670033c15a40cd6056f0238425c408e802848242c422e771b068e004741e40bb210b91804945e54032c710006e003e0027c015206ab0156002d4417000be046783b582dc274e20574013d009fc0503028406c242e16050d06878cc5c0a34531b078e00c74d642192301928c4a80a56052c84e026e013e01254053e02a9045a892e0057c00c6026380330019a0acf02680134c31c296e20073013a80de812f9007e86bf8220607080e8497c2c0e1a0f0f028a8bc5c0e34071b01908148c024c01280295044ac22594184cfe0092034a8026c013a36b5095b8a300058c10c7016608334099e06d003698136a1dc402e6067381ba809e00cf5027b88be411fa1cfe007f8140012061307008400c24e216010f028981c54622e052102910448c124c0127019406ca81256032cb8a0456163f80a48092c029b044e80278094456b50a5b8ab00098a20c739668433c01a800d7036d0037025bb10e2077386bc001e404f4077a81bdc1df20afd017f00bfc0e000b03118380c20121e0713008c834780e420722049182c98064e1d2a0595dc402230195808dc007a003d851fc0d2c169d044f06a88616a06b7025f002fc0d8006c5126380328d59a02cf016a0835c01b408dc0a6e8138065c41cf0017901bd001f61f070984804282e1e1315008b04c600632011d078f004881646032ab0610460337009e804f6067f004a86274153c1ca2025d01af8417e00c004650233419a024d7016d02b700dba06e01771003a405e00cf1017d84c04160e1509048501438321e01110a8a884582a30031d10910148c0251408048c0295015101ae8657e02c00b6502b343da000d8066e8c38809c812e6017483bc409e40cf81180844241614050b0887024440e2a3316038c09c844a4407230194014ae00801c008fc008a0957012f8317e18ca0b680236001b61edd03720539819e21af2007a003d41df00cfd07808140c02084f09088580c382e220112008a864580236011f1690804900e5710000021c00cfc088a0248852b80d7c12c50c6802b6051b202db056e86b981de21cf2017a023d409f80efd038180c10020c530901858043032220312018a89c580636011d028f0247c2a4203240093c9f0629029c015140691024f812ac0d5c14c500660ab6469cc04f0017905bd421f82704018301c2406182d16008c80c740e3c0b1f039080c9c0252052c73c0e52023c0122c0d3e06ab005704314059806d90573043c009e22ef5007b80bf00a0001012382004240a142316068c00c6426362129039635d002a819e00d160096004e832b0055c02c50277823c00de230f5017b81c0006020502288200c243614010c098a07c581e30151b098e8cca45258df024760255024008258053a1eac026c013a801d610ef0578013c825ea12fe03811cc103a14030c008685450162c0d17038d8547402462f293d9637b111d84200e52c009e065482ab0016e04bc095e8135c0db006ea047580bbc0de414f5027c08bf9560801050185024340e280f17088e84c840646a129009510cb1ed038ec05006a96014f0027c1d5208b7005d81af0297a10d70b75803c80dea1af8007c83bf88208030500830142c2e1a0510008a80458522e2718018e854840a460128519480ca812591640874003d004100a580138029f055b80aec0d7a00be00688235c01b400de00710038c5dd60cf0017904bdc69f008f9007f18410060c070b0c8681c400a240315048b0ac5c5a3007210391884a016592e00c74023d003f82208053812ba005) <<< 16384 ||| 0xe822f8099402d1056b8136405b402de00700238805c640eb0f78053dc15f016f9047f324100a1c0712058b0445c2a30051989943f7013f82a08014612b2025c052e8057a0abe0365013540db208e00b71133ac15e010f70c7c85bfa2e08010a028684438422e0718038c804681a3a01200692014962a50012b82c003c064480a8c456406b8035d01b5415c02ee2007300bdc31fccb04028400c280e1a030e128b8046006341f1d019007c900e4a0f280195b55011e011741d12048a004b81284014c0eb2025a832ec09b004dc187100b9819cf19040d840344806300b1d009185c90024abd00cba068a014b81a84054c0cab085a83aec017a04ca036c0437025c81ee70077964203e240d1f019186490424a0d275a6005d00458124009221eab015a822f4098a10ca06668034c05b814e4027302b9c09d200eb0477813c801f60cfc097f013fc0a0f1b08008882c481a300f1f199284c981e4f04810ba0068014581a4021220096005182aac157a00c2036280b281d9a04cf14690834c01ae00df03720439809d006e901758a3b415de1af2017d87bf029fc06ff068081418220f1d08018883c60324a15260093cf1052e809a000ee0c8f014880a5805460cb20461003340d9e04d13d690934c01a802d7016fa738451c628e4017301ba055da1cf20b7e013f40dfc00ff078084418060e1908008b04c6426340523039300c9c02513c008d60277003f83a3c253600a8025503ac8096a0ac2046681b44c9a420d4026b2538455c650e40376833bc05e404f62f7e043f401fc02ff028002418022403161c8c8546802440723019446f0024819ac10fe149b015401aa80d6a0acd17690cb500dac62e108718939009d204ec1d77813d421ec82fc017e80bf80e0001021b83004240a1409122c8c81c680644fb804920c6b003c829fc0910069b0651002a8198440d20c6a0037859c204e2017181ba40dd842ef007a01bd411ec4cfc007f824080a063f06018481c2816247f19008d004700a3a051e008f814ae46839ac04f200850344002643d4402aa025683b08098c04cd30690237829c210e20274003a401d802ef017a02bd809fa08ff0b8101c0c260e0d0a0988004543232031a018e01c740e3c091f0895c8c014280220091c0098014c82a880d5a04bb036301b34099e68d2006b8136425b40ade03708238821d002e90176013ec0dfa16ff17810040c2a0e1f0a008685440062a01160b8f80cae258018018f80888034700a60013c0ca50253002cc217606cf016b81b6429b404e00b71023a001da06fb027e003f431fe410201818441c2e14030d038800c585e3e05267d402600032801e41cf81688044f07a94214c02b3015d81b680dc018e2057400bb421f802fd268100c1c5e14050c068b84c6c023c411f0393004a40258e2418520265103c801f031100a9e055280a98095400d5006e0037419c200e60279003e811f801030083104282218050f028880454022c0f17028c0546c123c611f029000488024c2129019646807149c9e404f8048e0355002f0019602d5046e00b7409be0ee104730139c09d006f2007b80be815f800fd007f8240c120c0509308500c300e1e0711018a80c58022e0718038d82c798a3e0720009088488124c2529a0e6a79034701274015404ab025b04adc057808cb02688036415b806df057301b9c0dd008f7007c80bf411fe0b0305830442592140111048b8046002371f1f009000c84664437260695834b233009e409180499034e802a0115406ab035b052dc159604d0086880b6409ca00e70077033d815ee02f9057f82426421409110b8b80c600a34031b138e81479963e03200c91014947e4c0527099483cac1e59314009a0083034601a6405500aaa005b01adc097204ce03680234409a400d6026f01b9405ce04e80177013c401e80ef605849242816221917038d0146c5a3a071e918f80484364a01260393854a41a59290006c024d003580a0c116c00b7035c803100d9c36d1036900b580dbc06e8027806bc401e608f4027b803e009f405063b85004600e36051c0a8ec947c124201230e92824980e520f2c886023600200115804d6007d09428121c092a00a10956012c82d6c08b72e5f80b10098c3ed1006f0037c0de034f1017985bd021ee02f8037d013f002000505088314c280a1e0110048c0046c0e38071d0b908248c124a0b26a440240082b009f4290a0687034a83274054214ac0359062d8156e62bf03630034405bc02df05788bbd005ee06fc027f00c0002061105018301c280e1e03100089814542e30011a048d8648416460b25942025603428021c1d3a04a903560b2fc41a204df0079903d001f806fe018180c14122607150c8c1746412340b1b2492014a970000003b031e409040287094d04a70193a12a20052042a401580cad0a5f8cb4401ae06df0071003c405e64cf4007a813e405f80d08008705c4cc632171a2a9206ca80256ffc00ba0276073c81a082934149c074e81284294402a4015480ab03d5a0cb1035f8634411ae00df0471013a405e202f5087c814083e10010a008600c3832262d190c8d0148c2a4827251a9500cae4f0116404ba0495094b842680d3806a1085105ab4756204b2005a8034015ae02df027005b8809cc06e9027980be419f401010d8105c200614030c0089014500a2e1519098d01c8c0e484725029385caa5e801600cb204620040002240d2a1497014d00a88194a00a60254802b0315aacb1035900ad4099408d008700bb8801c644e60379813d81df404fe0480874081a0a0d070c8401434062411140d8b81c642a34051e00908048ca24a1b270694864a80a577700854043b012c001640cc40467014) <<< 16384 ||| 0x2200512008d034b802741d4a02a6035480ab18d620cb2025e01b282da000d202698035409b402e0207100b8d21cc48e8007989bd40dec04f8007d01bf8160203021d8283c1c0e1a03140e8b81c680238071e049080c8c664a1d27339481caf4d868a82466063b042c801980cce0075014400a34053a129f185883ac8217818d0016901b4c05aa06da307116b98a9d004ea007880bcc59ea06f8017d123f8ca0a0107108b8146c12380d1e0590864940a4c09273794d1a0e15088cc00760a590133009d41900149f005900af0099a04e034710db9829d006ea0178853d401ee12fc2a7f06414060e0113128b81c6c2e380f1e4c9302c9c1e52fe404540e33011d811bc1d00009b084f81284095402b2005d01b3401a206e002720fb980dd000ea037a80bdc29f814fe0080034300a1c0313008c0346c5e389b260694bf808378226c113e06a1005301aa8096208ba00608031405a200d3026d01b9005d400eb02780a3ec0df810fe278001404020e0f0c03870045806301f1b188e01490564c1f2982e045d0437899c800f20085024d05a6c153e02a6005481ac4157400bb016082314018c02d3006c81b6805d600ec137701bc055f600fc017f204002202010601838a4301a1c0514018b02c6c4e381124039302ca67b0417408dc0a6f4639009e409040285004a81a68313604a80454832b0016212b6015d82b14118c00c7006600b6401ba00de0973023b059dc10fb047e24c00060203060085144301e1c0714008a804685a38032402928a49a9a8013c00b4025d0236819b8d8e40682014a802684d3e12a2035405aa401561eac0458852d8158c02c700640233009b602dd016f0038829cc36ec0a77013e005f616fc097eacc000a0c050701850cc300a240114018a824682a38051f029081c94f64d7500890024f012d019b438e40475093c801fc05342c9f0a51062a405560aac0558812c8216c28b8026002320159800d8036d823880dcc92ec0d77003cc01ec06f8027d063f045fa04fe268003404220c07070285064300e240914008b82c680e38051e038f814800e42ad26ca606480139041d428f2027f094a88a7c0d4406b2015b0aae00d800ac800668035419ae02d8026f85b8979d81cee017980bd80df40efd037f03c04060c110a0b8a00c5c0a34071e039012485864d24800dc0275003b819e4292a0e9f035c012ec018000c609660233405aa1ed7096d803780dbe2ee20176023b801ee48fd007f003fc0210030a0c8a014580a321b1a028ea94840a4a0b260095004ae48809b804ee06950057012e80d7604bf016002318299816cd0b6b88b6c05bc00df207102bb801de02f7027d803f0a9fa02fe277f824201a160716088c87468223aa721029101c941254032b8e00034023800ab8217410bf0563003280d9818cd006a0635c75b602df3071003a411de04f4067d01bec05f814fd297f8141416100f0b008a00c641234031d028f874840e440d24009285ca80a5723c04680670023f8321c013800b0015d00afc059404d0016a10b6cd1c408e9057781bd01df428fb037e81bfc02080705018a0a4602e34011b228f824841e4809250c9501cae07010d40cfe0e87004580a70056004c90d6800b6c2dd20cea06760abec02060904158c064680636011c3c8f82c8402480b250095b0d031a801a800f2007f024480a2c013404a903648133469a000e50c7499ba81dd800f9037d813f812060b040084044600a32091c128f80c900a54032b71800490135011e004f2027f034480a68093c10a9025f032fc098c06cd1b6800b94ddd412f3017c81bf81a020b0301840142812300719058e04c840246072a7560249002c019e0213c02a9035f03afc258206c61f680035425bc00e1027403ba809d814f30f80804080e140112028a02c600a361521049180499b502160053c00bf0a6080308198800c6006800b5445bc02e10374003a889d810f305808240802080912038a0446c0a3c4521059181490064cd2400860a58002c80afc0d8202c2076200b1811a004d2006d07b7805d44aec0277813c805e600f7007f02c0806081712008a0246c1a38071e009012c840e48292902953e801218096409060098024f002ac018204c90b680434811b436de077601bbc0de402f7017f0040c0a141912018a05c6c1e38051d049003c840244512903953a7002101a0c1130069e045580b04018600c608648bb4005a400d6056d0036cadbc00e40677803c8120605090385004543236111d028f82c80024209220992094a5e30090808ee1698004f02aac058600c5016302324019400ce206800b5805b630de1072013a41dde02f2007b02c0c0e120513018a82474223e0921059108c915250052b7ca00680235819dc5d30029e025d00304118a04c6056482328059c00cf26680cb904dcc10e9007780bd801ee12fe098506c4c022e851d028f00c7c2e420f244f94004a8225701040d0066b00448122c613004ad0257012e00d7400c0016085b140d8c04c9056500b3c09b218e4237300ba405de02f70a7f004182a14010f02880d44c022a0917068ca1c74223c192100920b4a04254032b9862468014481a2c012e049e0255842b4215c06b8025f08300098418c503648132c01a006d91573013a409de1afe148080408120c0107038500c3c22201713018a814582e2e0f19038e80c78023e0523049208ca066545d2ba440067023b00234052e069e025181aac055a02ae035f093000d8406cb146600b400dcc44e90877803c439fc2b01018102c18060e010a008683438062001120c8984458322e011a008e80c7c52420122039182c903e50192a3195d41e23564e9aaecb16a06b31a4468953e0088)
               else
                 if i < 6 then
                   (((((0xa80016c06be2f6901b9801d802ed007a08bdc29f40b02028400458063033253fe02b641690135801c80ce6017600bd01dee06fa088401428062c051b098e8048c324a052747c04b1005b8032499a406d6026b80b903dcc04ed007d004080610110a038d85474263c03230893a5d005081ac4056e04c0016481b5c15cc06ed017d00c080614010e0989004700e3a151e0193a3c003a00a840d8000c3007200c384624031c038f004a4ad809d0090002c313648038411c800fe028503c48024c03292f4045703400b32409b008e10b7200bf80202070a0285834380a1e03263720657004c81278018e14c90d6c0036415c218e4018081c2c3e1c070f3700057004b80a640d3c02c703648d36005b204fa007e02c38bb8215c052e04cb1b6c0139821f402fc028a116052b8020c016800be03658fb6009b606e6017d0141036285d424662083015a00af821b604e4067701c103a284d02866046502330920c012c08db0872033b41ddc12f4018a0049cc9818cc20ca0666093500a58093200c9006a82b6c05c804e90776853d001f00117009100c9d190099444d40094034c80b2405aa06e9087a00be151fa04fe008103450062e032202922110735011c8112800ba0267003a411e8defd037f024080a120f14008b004740a4001210291044901a569c00ce40a94005800ae8098810ce02698136401cc02e9007502bd001ec88fd058101c240a240113048b00c740e400321 <<< 16384 ||| 0x391024901e56cbc091c02b0006181b10059c06d3006a01b6405cc02ea017b013e029fa0712018982c581a3e17240294804b14701a38097002c3006980b5025aa06f8037e8ec7c32480729049618d001f002300d7004c701698535401f0050c028e9947c16585b0107c028c004a01288095010c7026481b544dd402f80386004680e3a2f1f3960a3e003000a500d4406a8025f80b1c0d922cea007880c68623e62804c00cbe035f853a805e204fd02800142c024a4a4010e049a075f0136021d404ec037e81c0022160113008b00c94c400a1c091a0490034d002b001a404d4036c00ba80dd828ee067e80c2c0a180510018980c58023691c0d1a069001560133c05a406d4136b0138c09d62aee007907bf409fe070c0388014640636131d0690004904e4c052958c0c8d024904a8c0d9e46d60371843ac09da06ee017902bf40dfe0505008701c64463a0f20029080c905a4c05270d94ac5024403a34212414a3156b00bac0dda04f50281004100e0a090e028803460763a07210091854980e4e35295080688014901a8c0dac04e20078843d409f607020182004142e1c1110008903c60863a032303930049c2e52a0c015c0caf005c832f425be1ae2017880bd421f60500008100c140a16010c178713c400624031d0193864a541001a4094c08ae075780ae43d7a14df0e7100bec0e000902038580c31421c010f29880044c022a05214c20269003e812680d4c0aae055e81310259a06df0171013f402000b02518700c3c0e200913048a814702242132300922c0000027d084d012780d8822cd037e80c001a1c0d110b898dc5422380d1d04908548c064887c08a2006b0046802481134069e07668033c01b400e5097383c381e2219132b8a814580236031c0f8e82c840e46af820a2026b044680a48153400b6006080b3c25a602da01728539c01de04f0007c00444622a0716018d85c754e80944151a02b601608534c09b806e7017781bc009e402f801888bc740a4201270295a1c005081b4c0db800e1007281bc80a1a0511028a104741a3c0721019381caced80254054204a402690035801b802e1017280408221a0711038a184741e3c05230095a1a014a81a900da402d6016e02408121a0111348e81c8c0250032b3320468004501254012c00e5007a02c08161a0311008e024a0bc019a005141a95014b0034409ba00e00472803b811e828fd02840145c1238011d009205ca11b801e0392a00bc025f0a34011a200db006e01b7405c00ae5027504bac05dc0af4157e804040e100717028d05c70063a03240c9431602240019004f00295065280298015a02bc035f0ab4015a202db046e01ba829d600f3037e824040a0e1310088d064700240052a62a06480132002281d4a02a6025600ab4098406d01b6e043ac09e402f3007e803fc160201050383804282a200116018d0046c0640072a668028a035601b0801a03edc097200bac21e402fd027f00bfc060a210a0388084581a30031b0991253022c811ac099c08d00a7200bc835fc05081985004404a2c0f1811911b2032c819ac013c06ce0b680035801b006e40e7f0141c0e10190a00868244002360f224220c31003404a68053c04a90258812f4098a00c606670bb4005ac02d8097c033f411fc0707018682c400a2e031b00910149d78038c4008e02680a4d042a40d6206bd026001b14058c1ece18680036c09d204ef0679853e01dfa0afe098281c5c0a3c03220393814a5978091c0110109a0454802c40d800ace046d86ba40dde0ef3087c054140236111e028f8048c22529384c7a0053023c80a20053400a0055480ac42db634e9017c01c140636031e0d8f8248c06528b5c07a0253083c80a80015c0cbb025f0bb6c15d20114008b804703a3e17233980432571e8011c04f202ae075d842f8098204cc02689036c09da0914048b834640638051d018f8648c0a52a2c3464e23d0123811d4091a0495065300af8257e06c1036601b4499b610ed0080004402e280b17078c844740e52aa83864e43d002a801900cea068d034a83a98015600b60a5f80304099604e91076803f00600091002890144c32280d16108e8047c0250ca404645a3d012a80990014c08ab0657822d80d7e02c103658138c0dd224ed017e00408520c0b10038901c4c1e2c251d018f89c8c0650ca008660a3d094f80a9815561eaf145902ad8019404cc0d71803a401d400ed04810ac180a142d2348e10330a4f84aa8095816af285900b280d9828d100700738c05d202ea0176813d4160407060885014500242152354c0233024d81a7c295406ac0c57892c8097a2ad1017000b8c0dea04f7027f0142406140512088a0248422460d2754a069b0355002b0217a04cb03688134801b410f7037f01c240e2403140b9080c8c1e4e012a4481256023f80ab0057a06cb03690236801b800f2017b813e40a000507068486484125480c008a1456023d019fc01120ccd1b6d00b7019c604e50276003c005e406f90380014140e0e0f0900858a464023e0d2605952e20122819580cf40289024b802e025740ecd2b6d03b8c0dca00e90376013b805e000f7007e81c1412162b19008e00c7c1e4cb840d2e02b80a5d0133c81b412db0174833ac0ddc20f7017e8041416160719018e004a1000000259002d00d740cc4026301b3c99b414db0775893dc060a032800949bf021f811c0014006b2015a03b10218c06db0271003dc0206032933c063f002e0018c0ce0008e0150002f4118c06e20275013bc05ee0303008e01490fe8097004c612790147032a8057a0ac609670334809d006ea2e77043bc06380122089221c0a3c801f03d5414ce076901ba0c5dc08ef028d80c88064) <<< 16384 ||| 0x85ec008c126f033c809f0094a0aaa03670037409bc46ee057780418022c071b008e014840a448e8048c226f024781a94794c00ce016e81b7855dc2106008580c58063811210391014b10c8013c3cde068f00610233809cc06ee1378803d019ec33060185814400a2a051e019081cb11c0093c14de127a025400b082d9c12d4007281b9859e200f2017a19bd802001906008781c400e2a111e00952970033051e80d5004a90c670535005ca22f101791bbd812000509008580c3c0a240d17018f024a92b0219824e6067a0354812a8095a04c8086a0136c1de21ef605800341c0e12030b038903c5c6e5495414cc1473035501ab40d9008d4036d8137401d804ef007882bd809fc0502008303c1c021e051b068e804987e54ad000d8046e033984b3815a806dd047601bbc11e200fd037f04408020803060187804400a2e071b078e81488064cacc08a8026c03370533809a612ea0b7605bc405fa00ff018100c100a0c0310038b8346c0e4401230292a72022981950096600c5026301b380da600e70a75063b009e018f1007a00bfc0e0c0119078d8147802442123039281499688194c0910049c035980b140d8c04ca006f80b9c0dd406f0047a04c44022c0319008e81c7802400322129186c995801a200d3812ac006301b2801b808df007582bd009f004fc1c8880c580a38091d138f80c80024635264de0085024f08ab0118c02dc0b6f823ac21f006fc008584c383a22071c058e9f47c06460b2645c0078023e00a140d3c0eac05630035409ae5edf057580be001fa090b0a8700c44963e0d2545a0073043c011e40cf8009c095a012dc05aa06d7416f8039801ec02fd068002c2c0e1c011d078f814804e421f255580873053c019e400f8048f024d80a70296806b706689337c05cc28ee047b013fc1e00031d008f81c80fa42172555604550539809f008fa008303478426c095a04ae035a03b4409a404d3096c0136809c050ee057b06bfc02000103068a80c7c964219250295b4a032a801a80cfa0283014d8027c194410ad03570033809a010d2036988b600db406e00070893b869fe03000181804301e2a0f210091814940e56da404d4009a044f83a88055a04c4016701b4011a400d4076c0038005c200f2057f80c30022a051c019181c940256aa00534169f025c01b1001980ad2046a0035401b202e0027680bc802140315028c01c70065689c2496008c094e80278313e12b5035c00b302da802d5016c8038421da04f2027d80c281a160113148b01c600250a9844960459093d80a30293a029e0a5a8635005c204e5017681bc801ea06fb028483c2c06262b16068c00ca1428392c20b2147b034e81ad401b406e50274023d4020a0709088b0ec600a4271004b2067b005a80b6809c206e8007982bd4120a0513048b10c600a38072138604a5025300ad4016c04c20870803a801d800ed017985c140e260b16018c01c701a4480808ec06a5035300ad80d840cd9017080ba91dd802ed007b0bc1402260f22382006d033b01290099e04d3076ca23b005ec31050189814500a36012134000004da047c035201b3c0da614ec088a004540e360321099617f0027019f0016404d6096f843b009e212f2028902450122a011e0a961be001e0093824da00b00159012e821ac0cd80a6f80bb021e214f2007a004180a160712058a0dc540a2e051b048f04c900e58bf40478146d094980ac0217404d2016b03b600dbe04f00178843c805e80906088583430ae2a0717088d85c780246232400962fc083681218292604ab015d002f80da41af0017901414160c010a018583c30622a0117018d8647806460f2401962bb0136842180d2606ab015f0038009c400e90e78003f40e0a030a00860245c0a3c7e8008a044c002881194110c02e00d7100ba405e000f6007d00bf406183717008c83474223c8e4048a064c012884194150c1ce2027380bd811f40107008b15c5c06321f1d018f004940a568e004ca0467004280b880dce0afa027f81418060e0916188b85c74064a072b3ae045e033380a14257200e70974043fc0e0c010d058b0bc74024265800b6065e0a5c8031405ce14e8247880bfc020a050c018683440823a032100939f5012d80230016e10b90162803600dd054f1007c00c140e181f10268e81480124e01280295234023600a30056e02b9046c053c405f00b10039003484164e032803951b30336002d4097600ce056c003bc0de20509079089c8802545c808620064063b83200013c02b5035d80b3809cc02ef03848b4880654052c3a21a3102228099024e41e77074001260053c04b1006504b30019a44e6027d854880e58840386206450a39029dc010006980358812c8119414cc01668033801a026dc02722439801f206fb027e00408021a1310098b004680e440d2969e02310933841c8050000a6035902b280d9802ce01680135059b812e1037216b9809ec02f9037e00c080208090d008785440722c031a0091004940a4e1f2975c1467013901210010c008b0153003300da814dc0a7082b9809d406f6018202c34421e07100e8b0145c06441323019281c9c1652c3434ce0684014300a2c092402cc006d81b700dc200e80875003d801fa0cfe00811cc3c062c1b170a91a6c1a3381a48257a04d5016d80ba005d420f6047e83bf806040d0800869ac3c0a281d17028d01c8c0a509ac00aa0a67025588af40daa24f6067c02bf401fc0f08018680c3c0a2205120089914501a2c0317088d01ca1450095400c406ab075e8133801a200d20672033d83df004fd017f0342022220712048992c501e2c091a068e804780250052c5d20262024684b1c0d9c02d1046903b9051ca0ef60b7c) <<< 16384 ||| 0x4bf021fa1f08048882c4c1e280b1a008e0ec74063c011f019401cb174011f80910068d0a638db4855ca00ee0279863e029f802fd00810041816101711028c80c70863a031f0090014900a50012c5ce067e034400234255412bc086395b480dca04ea027680bb821e606fc027e82408120c05090c8881c64063a0320009181c903650092c64c028d0a55002d4017614bc01638c34801b400e5087501bb411e600fc037e82c08160c07090491874a01658a14094a06aa015a882ec0d7800d4016d00b9405d400ef0579803d011f80b2301941e403528f298257424bb016a0136001b208ef047a013e415f804ff02858043c02200112028b814700a4001225060472003b0125c29740cbb096581b6005b200e6007582bbc15e806f9037f814100e16030f018800c48222e071c039000c880248012b6440672013b01a5c21740ebb0a658036025c402e60175803b009ec0704098300c5c024603240195a41003580224096002ba036580b6029c408ec087b004102a0c050a008a8a46c06460d2840000004d6028903580132801960ccc087102bb005ec00fc018201c185210070a008780444062a2b1b079427f0257002c0016200c0036500b2c1d9802e20977033d405f82b08018780c4402280515248b86c6c02489f800b41262063d01ab8056008b101600039829dc0ef5028001c20062811152a8b8746c263a09244ba025a1131079e8093e0ab1006900b980ddc00ef027e91400122a1517028d00c6c0a38151d008f804801648052b5780e62053d0427c018008d2006f0138811de06fd258001424162a0717038d01c700e3a091f01900049c0e56a6c01220496014f84a9805800ad2016f01b8809ce00ea097702bbc1e001109028d804742e3e01240193834ad4d000ec08a6005b023380a440d2c14a6005d012fc09c00ce2037380ba829dc05040184814480e36031d0c8f8148006480f2b5f2083b03298096c0cce04a40353022e8017c06bf037003b8801da06ee027b003f40e080712008c844813c028ec0d4800a60b5d082f8019400d2026980bb409e404f4037b00bf409fe0511018c804740a3c03204ee0475004100210011c02a62f5d092f8018802ca01690434c09c606f2037a01bfc0e220115008d80c740e3ca580cea0080014102210051c82ba016200b4c0dc60ce406778143c02220315008c00c6d0a811d005000a84004e932e8097604be0062803401dc80eef007e84bfc0a16070f018883458262e0318028d01484024413295e80c30033a00208011a0497014e842ec0d7c00c4016280320019c02d0017e853fc0a0e070b008787c582a2e111a028e81c84064415296660e300939001d000f40282014681a5c057600be016200b20059c04d8007e043fc220e030f058b01c5c0634071d009081ca5790493c70e40274013d032dc057c04c3086c00bf005fe0503008280c1c124201230293804a1188893c38e400a7075b86b0c098802d80073013c009e807030182834584e3a0b21019186c9c12509401c9e0454013900a9c016004c01a6181b1005cc06f0037a003e40206130d078b11c743a4e0b280094a6f032a00280094a02b0036002b0c25b000e8007800be4060601050084814282a1a050e008b8ac74024603270494aae002f811ec114006a51e530030029b004da047400bc001f600ff0182824240e14070d038700c5c0e3a0520049189ca01652bb418a6025f033d82a80095204b70160013540db006da0574003b805f600fd017f804000a0a1709028a0347c0e4017232394014a80258cb01ca6006c0938812780d5206b7036a8035811dc02fd018001c1402101909038a03c7c1a4001220c91974945650072a01962eb0136089c40910069e0055832c8258602d6027302bb80610050c068e8047c1e4003224592834980e509a8089a1e71023b01a20012e20ab07590530c09a210e60278003fc0e180116078e80c7cee4a0f26492104d0538841d8052e32ab086181320019200cb0368823980de002ff028200430262203165b92a480126809d8315600c2016181b20059202cb0573033f82208030c0a889ac94e3811b4093c00c101610038401d800f5007b013e81dfc09040388804500a3603253cc006b033681a78094404af10608333805c204e2017600bd405ec10fa027e82c100a1c0914028c81c6c0a38012654a086b00470025c013806a20857893043d9c04e0037104bc405f406fd03870143c16280719038e00c980a52a1014d60476044700a5c053800a2025600abc916400c1026381324159c06e00275053c409e40104028281c3c1a3401230d94ae30235019d809040486054700a88094c06ac2a5900b040d8e10c9026a81ba80de206f2097e0040406081105338d0146c064613241a94b220022001800cd40682034304298296400b7016486b5401c600f20a7e00c04120a010a5a8d01c6c0a461524069402ca5608211004c0007c0153042c8016a02b702680134c69aa08e30179013d419f206fc027e82c140614050e00898fc68023c0723039203ca1900000522009f0195e02b2015a812ec0da006d3056a8036801c416e3087a87be40dfa110e018980468063c01240994abf075781aec198208da01710638c05ea04f6057c803f4061c0514018d00c902a527f819625cb41d608034815b404f3037b13bf402101114008b014640e526f408ac0474024783ac4c56842c1026400b4801ac04db027081bcc01ec04f8297e80c201a140110018a04c54062c0719008f814998e049240cac046e033a01a3c094046b4016081b2011ac06db0370803cc05ec10f8037e87c2806201515018f81c98024eb6c4492066e0245802680d4004aa155a04adc15ac00e8067500b) <<< 16384 ||| 0xcc11f000fd068402c280e2a03274b40e49002d8317418d4068b244b00a680d5406b4115b812e409c202e8077509bc815f002fd0f84004613c8096c1cba1e6a023d0020401267696005603adc0d7206e100710039419ce2cf2058400c60ba32051d4f00a6a003c819e80502008c0149a0258192e20ac006c80b8805ca1ee70a7901414020e0514028b98c640e3a132a00962d7043c801e80904028c1f4b03a5c014424ac02608133005b20ae70879003f80e0a030700878144c0e281117238c814900a4c152a01963360037829e404f406820151002e00d8204c303660137009ce00eb017904bd811fc0104008580c3c0e260114008b0245ca2320724039301ca80a58dd404de02b8025d833040d8604da036e013980dce04e8007500bac29ec16fe0182004201216010d018a01454122c0b17198c8046c1a38112c6a804ad0d5d83b04018606da007101b9821d000e9017501bd831fc0106018402c2c9e1a07150b8b0646406360f1c01962d302438127c095206ad0e5d802f0018202c302680134805c408e8017484be0060c530d0c8b0047002529c80d0e048c024801a7c0d5200ad045d80af0118206d008690035409cc0ae80a7c01c34123801210494804a94884a040d180690095080ab4157600c00b6080b4841aa00d8026c8137421cc04f1027b81be002100d12098a02c70023e8f21029402ca40654d402902009c0a5080b00318204d0126a80b600db206dd017301bc401ec10f70484014240a201f12118a00458123e892103942ef034080254053806a103680138c4dce02f6047b8040002040b08038484c3c0e2005110b8903c50062c0519058f854840258bb800fc0492014a8026809c00ce10371813908dce16f71080024081a12150f00880444432240114038c834702242012401962ed013f01a48053400bd00608033c0dc00ee106718439001cc2ae70078063dc01fc25000581014101e12070f018800c4426260914008b03c70023c032101923ac004e812e8057a02c10467803681dc602e401730439c05e020fe03820544c16280115018b0046c063c05225160083014e802b80d7400bc056780b6801c602e7127f0444c062a031b03911ca0141822b8017408bc136900b8c19d6010d02890244c0a3401223120059024f82ab8016802ba055e0133c59a41eeb007e80c34021c0712058981c68124405234500259003181a7c014e00b0015a06b3c29a40aeb0076003c401e400f3107e80408061c011a059106c8d338118804c6048c024a00a9c116000b700600733c01a006d20073003a805d802f1017900bcc09ec32fd007f00c0806341d235cc005f0331042300d2816b0045b82300059e08d0026c0038411cc02ea037b063f405fc0113098e004740a42032354a003a012f80a30012818b0055b812e8158004c3056801b6005c216e6007b04bec020a05070189804644638031d0390804a172020e8052806ba08618336031cc04e7097780bd829f603050d8382464ce3809283c60a3a023f802f4098402c30f6c003840dce14ef027a843ec3a0e011000888045c2e326f1c009302ca00254a080cfe0094145780af4218400d3056c0238409c80ce8037781bd401ec02fb10838042006200311018b8bc641e380524019300ca980811a80528009e1557812d8058400d0016982b840dc81ee8047b013f40a0a250704840c464023805210d92280000066a024300a780d5e06b6026180b4015d00af6037e8140c0e0a0b08048e044846a48052b47e068600440027c0d8600c5026b04bcc01f20703008781468163803210592004980a52072b47c0288014f80b14098e00d5036b003b829e602f90187804500e34011f099000c983652874087e00b508638133011aa04d8017701bcc260e0111048a0046c123e15202c949fc031f80ad4058e10cc056a81b6009b400e20079803e809fe13000a838044006220b14028c0246c163e1b202d94814ad6d81234018402cc036d00b8805e602fa037f85400020c07070188044600a340b1b008f07480024e17290395a9a004080228211a009d0161013742200050301830041c021a0318038d00c781240092702940bca40a54012b5320070003e00a041114028d014e84ac0017a00cd0068803500dba04e9097f00c000e060307018685c800244172708940c4a40e54032b6700270003d809f0151400970a5800af4019002cd046880b5009c406e90277053f80206051b0c9000c885e4e032809962d7013d80a5c093a00a103580232015a200d3026c01b8801ca00e9087701bf806061319038d80490624e152c52c0476034e80a842d9002d3036c0a37001c402e5047480bb809f200fc028b854640236011c049204c941a4c112c56a0448033b012ac096218c8156e00b8809ca0ae9037c80bf00214010f038b86c640636031c138f804802e482325079300cb17a0192000de1273004b812a4015406ab0858843700dca04fd01850142c061e05110e8c8b47c124019240792814a959821bc70e602970354822a8255e02b1146300b7001c410fd038584444022603190a8f85c80024a0526009381ca959029bc38e60aaa0a578130ca18c02e20675003dc05fa010b018880c4c023c111f0c9000c94364c09274e20273064181abc016a00ba036180310498c04e8077500bdc0616051a018f00c7c3a4c17274600e83025100ad4057408c4037401c680a36052101930bc9c025063c0d4404af0b6203314019804ee007f004040a0a010a028a81c6c2242312701941ee0230042bc096e00be0c6207b14019402cc146e0039c0ddc04f5017f00c040e0a030a038a8146806429b40cc000a9045781adc057c0ac5026300b2855b802e7007701bd4020a0115) <<< 16384 ||| 0x8c01c681a508b005520aaf03630437041dc00f80282024140a1c0315018c014943e50052b39600c602698237019d224ee027980be00e081705038704c400242052408928049c1650112b4540089016301b4c15b80ee9027601bcc02082f050a880047412420123039208494064e032b4520434004400a24913e04bc02690137c25c644ec0182104140210130b0d8800c741642212300920cc9534040d0051000983b4f84ae80d7804bf006481b480dbe14e3027512bb09a0a03080a8587440664603241792804a553808d000e60298294f802b4297406bf006000b2419a804d80371813980dd40eec007d8442c0620051f1791904944252b1808c60273004201a7c015402ad0059842e8058004cc1d6a01b600dcc00ec0278003dc01f000fa017d8140806160114008c01474223e05221891934946652e940cc60066014200aa8056602ba0263013240d9842d4027100bb00de002f7047c003e405f41102018a024600e3a031f0391064a5820114440cc0493005601b180d920ccc016a01b8815f002f9048104c480a2e1718069020303288919800ce1093015607b3009ce00f5007d813f41604010e0288054480e2e1918079022202238012c10ce0293004d8131c159800cf0373823d425f402fb037e803fc0a08030e038801c48022e9840072064701258299c053600a0036380b3c01c600e400738dbd409f014fa007e80bfc22080113018ba600000239024680a80094a04aa065e802f8098008e301720239cadea06f8037d00bf40608010b098700c4c023e012857e005e003b81218211a009a024e012780d4a3ca6035503af4057c04bf03600038815c60ae7187a803e001f4030b0a87014480a2e031f009080ca1bf010f004bc0461043b81a18051a029a034e01a78015404b3035f8038405c412e7017c023e8260c110e038901c5c0642052b5fa063c0330829dc01180493024d80278094c02aa085980b8429ce00e90b7d05418020e090e00890045c0e56a7000ae00650638002240518048d034981a6c053c10a601598036c09c004e2037380ba431f40706018385c3812240317008c014700a480127009637b012b809941ce00289034684a60114c00af09588032c09a404d8006d00b6c21c010e20272003a001dc190e0b8900c600e380724049380cb1ad001b4012a1498055300abc296202cb0067043480db002da026d80b8005c406e401742a3ac05dc191202900048402440b27009531901368124c052a0698024d802840d6208ce106901b6c19ce9eeb097e8340c4e0e1b20019080c880654052b5300693034d80a84014400a8005d00310159c00d1196903b9c01d02ceb027b053f41e062d07028f874800a480127069401cad7b811e4012602a20154022e8058808d10c69023a029d600ed027981bd80dfa01020082014182a0e050a038f80c800e48032707940a4ad9b019e4112604b3055d02b442dd006eb017686bcc01fe0302018201c180e0e070a068b0047d725695400a8048a054984a744d6006b302678035019c018e81a7980bfc1e2c0519048f804840a54bb2b4a80254034501234453a46b0036780b5009be0ee0067602bcc09e804f8028981c64163e032103951acad39801fc211a0e9d1558003700dbe12e40776043d00df00105038980cacd9009fc051a06b0006680b7009c638e4017a003dc020403050089814900a4e74400860cca016681b8c69c804e8047b923ec02000302048980470023c0121039201c9d080090c09680eca006f8038c6dc806e80276003d001ea16f72a7d88400020c0b13018e00c780642012402930049c0258b3c00d80098004e81ad0097200c2016f8038401c408e34972013980dd802f4017a8bbdc45f62500068180c180a180d10028d8048806481126019380cb1c70014010d80472024a80a60053a06b9065e00b0805c208e20b71af39021cc30f7077d804003e060d0a038603c400e360322049330d0128029b00ce406950f5e01304019400d205710bb8c11c802e60274003b401f209000581804143e141318099000484164cbb008c80095005c02af0098010c1006280324119402d2187182b900dd002ed0078003cc05f20b00048282c28021e1518028e854800642cac0cc80295004b022e0017206c00160823149d920aca017800bcc25ee0b050487804543630111d0390014954500a58093000b7055c022e4158ab6c90076853dc09f40d04058781448062a5918008d80470123a05240392804a1548017008de0494034c0026c056e0ab9005eaab24019808ed0d7b81be81e08130b028601c48fe30031b018e02c740e4801250194308012e019bc00f40694014d8029c015002bd206480b3001d60aed1a7b84c004616070c0286864600a400124049289cad63809e8512804a5015380aa0098a4cc902660036801b804ea017582bdc09fa1500028503c2c5218070d028801c804e4403240b928b4ad930019809107a9403528f298096e04bd036281b3005b402dc037504bc821fa07000385144300e20011d1691064942a56052c5ca0266034410a50255a06b7035e812fc018200d30a7900bf46618031d0a91004a00254072b0396244004982250193614ad035f80b0405a604e70379003cc020a05060c860144802260d14089100ca00654012b00962a300458124405260a94074d81ab409640cbf006a803580dce02f3007f00c140e0c0712018983c5002380d20019100cac1258b8805160691095781ac83d7e04cb046a80b5809ae00e70076803c401f802fe048e03c80165888400f8047e0048852bc01640abf00618432c15aa06d7026e80b9c05da02f1017e004140a200b1c0092a6097284129dba1ab3fd43ab967505f680088)
                 else
                   ((((0x335029e4050a028d0154822f40d7c08ca0568003941dcc0101048100c2006200711058d04c8c0a4c9fc157a0cbe026402b2805ca0ce6048082c08022201160a91844980a54052b3bc0ebe006381b201dcc04f305808042406220316139001c8c064c112a03959dd003880b1c09bc10f30184814785a40032a23802710056002d0257c00c9036f00bcc0e3c1520009395b015600ad0297c02c902660037801da0720019393a065381af8098c06cc016f00bb401fa00ff02800143c02220d1a3320479075381b1805fa02ff0380014180a1a070f048883c68bc030dc0cf201010d8304434021e0b110092117071b801c0019600d1006b8039001f603010e8300c34061e032432c02700256802 <<< 16384 ||| 0xc0059602d1046b80b9009e800f8017d80c18024465400f206ad015802b5c01ba04de037a00be09e4401230093814a8ca0013410f2127f02470124005ba06de007a003f002405322019180c9c0e5474c049a0a790a3f81a38212000bb006800bd011f805090086014681240072202928049909019fc112004b2015d80b4001ce16fc038480c30021e071a098e02c800e4a03263e2007f0548002680d6404bc006080b9c31f8010701878e4700a3a012702941d0013f80a680d7802c100660036409c404ea0483804300a281d1c038e80c9c0e50052b41e008d0252002f0059804d1016c81b880dd404f7058380c300e28031c028f004801a50072b45c088d0352012a4117800c303688038001c40cf4037b81448223c03200090834983e50834151a06a9055e00b0c05c002e2077a014000e24091e0490814881e4c37283980056006e803d409ec04fb038001458022e0b1e1b9081c887e5062c04ac00b3016e80bd40dec06fb088b00c5c0a383f21294005e0159802e4099204ec028081438062c071c008e949012f00ae4018806c9026a81bb001e404ff0d8081c380230011b018e9a80250802dc098602c400648435405e406ff1a8080c600636051d30e0487024e04284056e06c3016480b5409b204fc05808144c0a36071d09951c6003f81a1c0920069c0150802ac019a00d1026a81b6401c006fc00830043c02240713008c004643636152a50a027f03480125c05560cc7016680b440daa00de0170003ac060c210f01890044c123003190e8d81ca93201a5c1d8e0cdc016f00bac09e4250f018982c60063650c09b40edc067101bc8020c050918410da0771024182212051614204c3026980b6801c204f0007d85c1806121b1624000008aa06c300620434c01bc02e1037800bec320c010700870d458cf81954058802d3046f01414060e030e058b04c9c9f0125015bc0705028b8048c2a4e374212800d90075013cc01f60100038b80c8c364e4f008cc0294016c93ba80de602fb0180004283a4e13292b6066600588130409a052ea018504c600a3203270a9495a022f0019c116200b9036081b400dd41518038c804680a360729332065e01338122409420ab1005980ae419ca00ff008981c600634071b068f04c80fc011f00d12009c085080acc096c12ca006b87b9401d002ff01898345c02361f1e1190014891b841f0053802a1035b0e32841ae00df057280ba001e80cf9028683c5c0a34031b0b8f03c800e4495804f800c50e650935c05be08f4077c84c04221a0117088d06478ca80b14059412d0006882bd02a02010901868245c123413242e8008a005a8534011a200e9007f01c040a0e0309058b82c682a48052609941d3014500ad4097c10d005688035c09b604e10474803f005fc0707029101c900e4c2328424048e005201af805a002d7036d803740dc204e3057480bf0021a05210891004983e508440d1c04970452002e805ba00e10371803e4061a0721049100c9816506c0011c0697055200ae805c202f9148482c888781228051c0093004b8132009a40ce715848043897001500900068a014980a5c513004af036401b481dce04ec0384804280216030e008fa0d00298095000ca0466003b84200553000a00357803104dc206ec027980c280616031f009181499260094c00c620650333009dc05000698024e80a80096002c4026311b8421e60508009000c8c0e4c01294d6005501318919478cc0473084e81ac00d8c50e101798041c0e100320009300ca4f50095400e40673014e8938409ca04ea027d0241c0a4821262d2027206398031c01bc06e50375013d44df206fa097e82c1c0a32072412931c80026039cc014c02c7026600b7809da10f5007c0b3e429fa071930e084c0153002fc0d9810ed017a80be029f244fd027f0149c0256618149800820058002d4097002bf00668036805da06f9027d1e3f40dfc01010283014480e4e032b48a0882045800ad40d7002cd016d0037019cc10fa197e84bfc06020706038900478525881015040093065182ac0019000d9016e07b9801d602fa0c7e853fc022c0519028d80c78a25888c11261ea300630232005b200e00573013a005d600f4037f80c580e32111b008e01488665888815260495004e04a7c154604c5016302b2001b602e0037400bd001fe050f048d80c700e44192c4820695044e0527c095a04c0036280b6c09c004f00278813e001f402ff098381c3c022c0b1b44000001320a9c034f81ab4017006c0037004ba00de006f1037c00be80a0c1507008800c58263c8fc00de08990250022e0099a04cf0a7401c180e0e4f100a8f17e013780240153206a00255832c42d7006cd026701b3c21d004f900818041c0a1053100089014580a30071e02922bd0148042ac3d6218b8036700ba001d200ed037c813f0060621070384014380e200312038b01c601a4607240292abc004080aac095e0ab114660135c01cc02e90176803c821f8250703870145402340f23009201c952d80a04014606af156601b5c01c602e6017900bf002120715048d01474023c03243f40074063b80a8c019206cc026f80b8c19ea09090b8d06c74063c05213720c35013a079dc091e02c9026681b7c01c41ef50b84864683a3a072100931d8071a8112c14ee068f0050002dc0d9a00d8017102bd401fe1909108e804800242032642e064b024701258054000a5015b802ec11b000ec017f804180a2e251d019002484fb01a380d2c02a51e5300aec097a00c00b6c00bb0060c0113038b82c84da832580d7a02c0176c013a409f6051001898045c023801272e80e96186c0339809d010e9037d8040c0e201316018b84c601238092702941d) <<< 16384 ||| 0x30032803501dcc06e80174803ec020221030983054582a30011b058e05c9c36507c810ca00c6016a0039801d004f8017d80c044a061506088b01c601236012200920649cb2508c414ca006a004e012b8058c0ce0047300ba00df004f90383024582e360322019216ca00a528c004d4029c03570033809bc1ee00b730039c25e406f9008402c5832360d1c059401ca402568bc08e20088016701b7815c02ee60473853c81a06010401840146c7638012901959ee0338801d005100491004a8127c195e04e3187302b9c01d806f20781824100220071b218e01474024e092902962ad013a01a44052a069f07578036c0dc600e4027400bb001ee1704028780c400a2a0517008d80c700e3a051f09930249c2e52052b039632c024200b6c05c800e5027381ba005ee1904038781c540e2e091b038f854982e4e19290395a2b08420133005ca06e7007a803ec01fa0115058d91498324e5a808820284005e01b3009ae28ec017a80bec05fa0315028c12c98c48410400b804ab005a012e0117800be00608033c01aa06d7157601c601e4c7200482025c035580ad00d7000bb055e00af8058202cf046a81bb00a10011838e0042064a80aec018684d5007401c200a1e031824c02420f4a812a8418686d5026c00ba001e8050c0387945004882a540d5424c3026601b5421b002f4028201c300250590010c008e0448802c40d9802d8027681c100a320d24009380ca0265668c08e20286014702a44056204d00270843b401f204ff068204c4c0e32011e009003c90064e152b4840671005481b400dc202ed007b00be40dfe1f0413848544c063c09200294804a80e5680400e202a906650039805ec1704238481c4c16401129109516000008710f6502398020419041584804941252252a27e0469053882b28019c00da0b7300c080e120524049282ca426560d2c37c005f033481230059c02da026f0bb9801f205060283814480234131d039202c942a560f2c47a025f0346012b8096806de1873003dc05f20504038301c1c0e24091a0a8e81cacfe04a34012606ae035a0139805ee1104058d06c749d80220291a029300528136425ca06e60182014243a3a01292f40070063d80a200d1a02a51e5301b6419c214e50074803dc01f80709028a00c74125286408de02701d3d8a32c019c00d8077081b9411d200ea027a00bdc19f602fc088a0045816528e00cde647b004f032f4a19602ce016c0039415d202ea087a03bec062803160091014910b861ec053c0ebd00608932c01a600d6026b8138805ca02f40081804300a3009220392216005e80b04098800c9006580b4c05ac06d70270843884dc60303018601c6016447d408ea02bd006181b10098c02c9016581b8405c446e30075814a8ca0018c0cea0482016184318099a2ae30475814100a1c0111028e01ca80a5874c04c60075034100b180d9a04d7037182bac01ea04f7028101c100a1a070e04888046c0e38072c4a40275003d81b5c01c602f5037b81c080e1a010e05888044c06360d1c0291034b0f8809ec015404c20171813c025ec010901870244c1e380722069283cb0d80023801260095045500300098210c20878053d842120b13028b804700a3e01200792a0f014700a4c052a0aaa016001b04058404dd097580bc00dec01001284814480a260717048e01c7c0640132651c04540031849a000fa0094006c81b7429d6030003892644c0a2a171c0a9304ca01a5283408a606540431889a004fa0894025d023640dd604f0007a833e001f29b13088a864700e4c15280794a6c03298015014c61e680035811e815280099035d02b6401dc1af0017a83be005f22b13018a86ca1258014c04a80a680135819e8053200bf006280bb839e001000389874a0d50094c092802bf026080b1405e0030013830044c0a4003282d20041064284250016e04bd03608131009be2d06018984c5c0a361120009180498025682010820e85014a00adc0d7a00c103620033c09a606df097608c18722e071b008f00c8006460124019300cad4382904093800bd04608130c099c02cf006901b4c01d614ec07830745c123c03243cc047d084e012b8057a16c1036181b3805a402eb0876013e002180917008e82c781a408140cfa0080014e01284215c18c109628035c11d810f8018602c5c063a0f2009930a4a00a5689000e808800350822b8298a08d7027382bb005f01308028b01464024001230a930aca0225688c04e80a80024e05ab8257e06c5056b803600dce04ee0078003dc2a100109008681c580a2e0719049000c8c0e4c07280495ae2034e062b8197c14bf00628032405b000e90377023c005ee0708018480c340e2e0119028f82c80025001290595aa1022b811c01d7c06bf046280b24019a08e90578003e809f804ff0084014441a2a0117018c804680e3e0525019400ca560000032b819c0012c00bf0562823342dd200f9017d01bf00dfe0308088887c54122e0518018d01c952f83180052c00ad005e00afc159a04d6026f063a401e002f9027d033f0021603110b8a82c5c2230978247e0e60024f00ab4017208bc036b01b7805e004f5037d03bf006162f15018c1fd111f802700d3c02b9055e0034819aa00d60072843d4622a011e3380c36071f82270094802d2076a80b5801c602e5047a80c780a4801293760e3602340021c091c0499054e01a90017400ca066a80b8c09c80af5027b813fc1a241318028d0146c8a48092957404350334011d8110e068e034c812c4057402ca0f6a81b9009d610f7087f804141e241518038d01c6c96480b295721a35033b02a1c216204cf0b6a8039409d206eb027800bdc01fc08ff018281c6002360120079) <<< 16384 ||| 0x2014993c070d400ae045c003200ac4199c06cf176a80b9421d20cee0378033d001f404fd047f05bfc0220031b019001c995b808d404ae045b032e00990013604c407670c35405d204eb0777003c01de802fa037e82bf831fe010e0188014895b0196c053606c4006984b580dd608f0097c00c38022807222ea04b101698535801bc00eb0b7808be002080314028b154035881b589dbc02eb0c780ebe0060807160294933022f81188097c00d6296f003c809e664f8008f81ca4a90197c24c20662094c012980d7c04d0016b01b7811e406f30c7c0141c063e012a3e2004a0a3083254453004a30353013200da00af2007b8441c0a16050c008a034600654052c460084a0330812501d2a0e980351802e4097610c8006d813c011ee0103018381c2c0e180314078c06cb1378292800c41094004c00ae40d7608c8016d81bc015ee00fb01818042c021801220092874b117009880528029805640036801de02fb008200c2c0618011d049102494125873408b00080024c0236819d402ef108202474164417250294014ac16586b00cb00280024b0426015b41eea027b014084a080111028d05c74324a072803959eb034b0125c05300aea037b013e00e04010e01888345002300119038d0346c323a051e4140096034b802b4016c00f6037c013f41a04030e008803c50022c0318048c87c6c0e3c824052c00a6045680ad8199402f6037e83c0812200114108b02c6416360122390006d045302ab4095c0eca146c8138009ea05090b8800c50662c032214941c7013685a980d5c00ca006a0ab640dc000f2037a814200e121910028884c505e2c01261594226004b80268314c00c2016500b500db202f20080004040e10010e038885450622c052001930149c0e50052b50a0040014b80a68094e12af005b80b0801cc00ec007780c0006020102008500c380e280d18089001c9c0e56a10108006a70a57822dc098e02e60176023bc01fc0302068180c2802180114028a87c60023203200093834ad418290008e20ca7085782adc098010c7006c85bbc05fc0f03018600c500e2a0b18018c80c9c1e569080ce20474003b83a9c055e06c001638032405b22eef02798043c022a6840ce80277005f00314119230ef0379813dc02000102018780c541a3a6800001228093808be016285b24019e06f70480024080a141f1d009099f034501a70157c04bf176480b3c01aa0b00058101c282e3a032100919be035f9032405aa0118178e8248c6e983244230411d0591804905e1a32401de00fc09820cc609a3a09241f60c8902530034c01be04e10177803d801f202fc0a820bc600a360b243741e89005281a98018800c904698837c89c202f6017c81c114230111b00901d9023c85a24054a3ca6016200318059216d3006b0937c01c04ae10082014514630031b0190014880a469e00cf204850c4480b1831a602d6047007b8401e604f901820044c0e280118028d8347c0a4007220391804b14b801840d0a0ae00b7080bcc0df20313018c01c6c1e3e0720009100cb0db0098431c204f00278803c801ee130c02868145c064405242ea008a004801bc00de202f2007a023dc0206230c038681c5c1a4607240294814b0fa00a28052000af006d8139409d804f2017a02bdc06060f0c008b8ec8c024811290396213024100244013a02af025b00334099c02db037286bb001dc06f2027f0140c062e4323019200ca402549c80d04008f014881260053a06b6025e023340d9c1cec017701bf80e06050902888248c06548c40908028f084c002d0017406bc05668333c01ae02ec2481804180e120711029002c8d0804210053002b4015d07b3c05ae00f72a8189c14060c0508008881458023a1b203de08840061803342d9e04d6006f803c405ee1503168281c2006220716028e024740a3e1d2045c0a84024b002c005860ccb01668633c0dac02df0478803cc2206390502838346c0e380b1d088f80c800252a3408c00696015807b2c01b80af1047980c0c3a0a07070f8d80470063e0d2501949ec0330011d009640acb006800b7001bc04e2027482bcc060a0509058d80c701a3a13240792a2b033a01ac8098600cc04680036c05bc06e20374813cc02000709078e80484464801254140074003a80290016406c300620233015a008db00708038801cc06f3018000c841e4803250295a49013a009d4054808b2016202b3019aa0adb017080b8805cc04ec02848042c021c01240395a2800440023c01260099025882ac81daa00dc007406bb03612010a018580c380a3401230192004ad2382220111e0293044c81ac405b802e80e76003bc09f81d090185004480a2a071a009000c8c065691808920a880b4782a64095600b1095b002ec01b202ec017781bf0061205110189034500e2a0517008c82481428192408e6047900458623c0d5602b10a5b022ec09a208d9067501c4426260f14088b80c6416409100ce606790145842d809700abb036882b6475d400f20a898245c0a3a052100939e30039812bc096002b6085c003a485d408f2008181c4c2e2e0118248e01c740e420327404046d0139802540d5e06b0015c04b6405d208ea057900c0c020e01100c8b88461b23801210293a41033688254015814d9057500c1c02120310008a894616a38011f019081c9ce0000003c89254014e02ac036c84b7409ea0309018a95c70123e052533e0473013c8229c095400c70065053740dea0103008684c406238371f009201c940250052a47c006a083980234154e06aa025e80300018202c701650036c35ba04f3018180424121a151000890144c7e3e0324019401ca80a56c740092026a013980a34013428a30252042f40) <<< 16384 ||| 0x58002c1016d873740de60cfe018482c340e200312038981cac0a58af01092029a155181a90057a00ce02690837401d804f8077f004181a28012b03961fb052481a8c059c06d2126e80bb009de06f8027d013ec01fc05050183014243e28032b43410ef037d01bec05fc070503848142802160b14008e81490025001293722892025d0030809be04e20277023bc09e400fb038500c2c063a0724029380ca006528605524009e005181ae8058404cf036f81b8801ce06ee057781bc805f607273ae0692014f00a8c01581acf006f8038811ce00ee007b814440a36052b36c04aa015601314099458cf016f80b882dce08ee017b844440e36112b36a009a024f81aa80d8a06ca2d67803785dce0aee097a80c44023c052801959d4014d012700d3e04b8066502b3c05bc40e70a7a81414063c11283260078004801a700d700eca006a9339c25d600ed037a81c140210011a028f824a0f9021e00520009c00538032c05aa00e60a7580bb401e000f70484024680e3e0b283e2046f053c011f4053802a7025e80b2c05cc06eb017800bdc16100111058d04c70023e84008b6066f023a019f40d7a00ca018885470063e052329e065b033a0325c093404c604650034001ce00f3027a813ec0a24071c0391804a4f703a5c0d3400a7145681b182d9402d0017380bcc0dea06fb0389024a4d680a9c555a18ca06810040c0a440b291d806ad02580032001ae04f4097b03c080606050f028e81c881a4862c089404960858032f0119000d1016b843d029ec04fd028681c3c1a36111d07921ea032501a58094802b0075e05b2005a204d80270823d00dec04fc037e84434022e0f1b018ea29005101a90016218c8026781b6001bc06e10072003bc2de806fc007e80c34062e05220291a28003401214054402b1006601b3c01a002de017200bbc5de802fd097f81454263a07220391a270134002000d0a0087046600b4061e804fc0a7f804184e2611151c8e9a6003b00a00050e0acc007c06bf00dfe0306168980c540a301d1d0290814a4e2809d8010204bc026500be0b1f8010e0a8981c60063a072103949840140812640d7806ca00670134019d404ee3f7e00400061c0713008c1a3023f01a64018602ce0368013541dd400eb037704bd031f80300028580c6002467880890067e046181b5409ac00dc007500bac29e8070b019183490c08192000bc0493005082b0c0dac02dc017501bd0020c011e07921800000c48012f0424c054200a6027d80c18123c47c1c900471003e00a4c093a08a6005b033780df613050b8f17e0338809f00d3a0aa6025980ad8017e0ede02710038c25ca2305148680448022e191e029323d035980afc09a004d3037100b8c29ca050207828ac3406240317009104498ba4e012c43804980659802f40da006d30372813ac01e004f7007d01c08ba08070d019102499164e032c47606980759822f4259e00e9037580bc00dee08fa148080408c608050e028e82c994a4e86818d20abd0a67823a415f47b0101810140c5a08070e038e804854e4edb2b3b20c34022c039a4092e00a00053803040d9e00e4027402ba409f66501038188c100212051b01908749c0252dd2b5700e34032c011ec212e02a0005300a9c015a02c10172003980dd006fb0c8083c1006120512088d80c9c0652952b56e067b02430123c052e02a601568239819f60712018d98cacbb01a180d1e00d00573003d41df6011300938b4ac9a832bc05a026e5027780bd401fa010a028880c4c424e152b2e800620757812c8016e04c41672843bc01e608fd018501c442646332703959d300218014404c40481004801ac8056e06c400648032c01a212de117280bbc05e600f6057e8548c324e9c804860851034082240059208cb016884b7445bc0ee5047b003e00a100112008e8448c0a548c414a2048705480027c01480acb0a6e83b7809be04e4057b00be04e0c0708048902474023c032303952700343812582536029f0152012b8017004ce096c813680dba06df03720b4182e240b1d018f22f034b08a6c014e00ac035700ae00d9c14d9036d0037001c004e80a830043032240d1641c0080074d8829c415800d1036c8237009be02e00374013e0220c030c078b1cd014000250494e32ac016882b700dbe04f0087c00c180232051e0690834a8e6001a80528009e0c56003540de008f8007c804400632071e0f90804881e5472c1864026a014f0132009a002d5027002be005f204fd018805c8406446a81c64048a004e002d4016c06c80368003700dc004e1037e80404022a19213920076023c011f009020487034500a70116a02b6065c0030405b806e10278803f406020111008900c540a34a2004ec0678083e01a040d0e16b5075c00b04019600e3007301bc405fa0911018901c6903831b804f800a80c5a80b2c09bc08e30173003c401fc0501008482c440234011c0090206073701204055000db036f02b8c09d202f1007980bf80e020309018d09c6c0638051f0190225003d01a0405b606e90078023cc01ec010a0285804445a36071f0293814a00a52790009a045f043d0020c257804dd02710039001d220f0057980bd939ee0504048501c2c0a1e03110a8d81478023e0523029281c9c0e501129009536301268197c14f420830255052f0019800d2086e81b8805c804e80174893c129ee0704058501c3c0226071b038f00c7c0a40072303928049c0652032a7042483025001aa80d7802cc046900b7419c406e80075003d4c5ee010206820244c0e400123009280c9d3084280097c16d207710139805d400ed017a8b3dc25f40902078202c4c023003231092a00761eb373558c0895b3309110fc48900088)
             else
               if i < 8 then
                 (((0x29a40d2004c200618137441e00303008607c601a3e0924039319f036100b0c09a606dd0076093c006180b18008c87c7c2e48012933c00d003698a37401c202ec007d004140a180319058f864900652674011c02d000699eb7411c202fa018281c3002504f0051c00b0016990b742dc204eb007e80ca026544ec013804ae015800b7431c210eb017e8149c2a54012b2b4029c035700bac09fc011d039381ca80656464009c008a0049012a009a400d5007781bf8063a01210692804a8cc00938051402920354012d80da402d50177803f806423b250195197035b023f80a14652512c00c9007d02bf80e140510008c0bc947a8328c059204d1017d01c40123031251e800950f5181b44522001130b8c04c7079830e408980089014a82a8c01b6130500878ac40062619180a8e192071c81930051202db027d85414061e0710008a86c700a3c5c401aa04f9037d81c14022003150e8e01c7888002fc099202d5037c80c400638051d1de0078004200afc0d9200f7008181c740a4443808de0278014201218015e04b402660038805ee0303039116d0d3781a18055e10b403660134011c40506099212c002e071bc09060089015a01b4009ae00dd05710039809e60706028d <<< 16384 ||| 0xe490e58217000d0026f034180a240dae02dd017301bcc01f0050e038d0047c3a48052b3d40a5c0134031d0013004a6097a823e009fe110e048f824900a50072b3521e74014c012940d4c00c50068053d415f006ff028482438023a171f009182c900e50052a0095a48021d059d00d4a3ca6025780b1405a006f5038482c382632031d0c8f80c8c0e54032b40e1a3a0c3a002940d5e04d6027f054640a40418387402a51e5301b5801d228f7037f01c6402381b200292965011d0137005d22af7028680c70023c1d200892924036e0038409e406f7088680c7806400523009200c94a180220018002e1087900420061a072301920049c9100a20118002f2018401430024603271c20c92056001c301a4003231400001d2400b5005d0035825bc00ed007703c800a4c4fc095c02b5015d0235829bc08ed0177013d80e4c4f80930129b035702b580dbc16ed037b04c0c26160115029297d034c00264293604e70c768540c2a160111018a804640e4a5f00532069b025b01b9c0e06110b048880c64023605242b60052004201234012610b60265003a8020a090b058880c6c0e4866810a4028403468123c052602b6006101b2805d404f5008080c142e16011600961f9052901a3c05840cd7007981bd4060205060c8580c580246032c33000c4076b80bcc09f4070601918d7094a80b1009ea06fa0283804202614050f22c2295025b80308099000cf037a8140c220e03080a850443c0a50012936a0e95085b80b080d9002cf027901c0c060e070a09870243c0228072804949d4024e812c4016a02b7025f803c00de4150e0b87824500a36011f02928149816527cc0d3a06b1015a812d80d7e04d9007780bc00e1c190f0b8a01c6c063e0524039281c990900190096806b6036c8136805de0d0a068706450022a0724009284ca4d880990094406b4006b81b6819fc0f0a0f8700444122a1320009200c944652012c3e00074004781a88095e02d70674013cc19ee1efe098282c3806220b15119000c901e52032c45e0274014781abc099c1ee8037983bdc15fc1505079001488b70122c0d9c0ae80281044140a26131d0391014989681a2c012a00fb038100c140e2601140a8e804880e4c012c2d80295017d804080a0c050b018a0146c0e3a0922019614b048101c180e160112008a8446c2e443a8097400cf027a82c0806240315018d97c8884802900d7402cf0074803bc25e806f5008200450e24452005480cc700718039001cc02e90177853d00202090402870043c12280d1d38e0087025f83b1c05c602e40173033c00de80301058204438061e0b14078e81490f300a1c0d7e00c7077802438262a0724009590500460029c016e02c705870143c2a2a0517028f00caca200180051804a6015380adc51bc12ee038781c540e2e0519038f0148cd18098008fa04a50353012ac09642ade0a77004100e32011b0391982083e8120c093006a51e5301aac0d6404b60261013600dbc06ee018200448063678400b6027d034181a600d6c04b903610032c0db00d00008180c48c0000042d81ae4018802cb078000c0c6f8296c012808c4008a09e024600a50015e0ac4007300c5002363f40d1800a7015780300018200c300638034805cc0cea00818145006366f0092602a7016002304058608c7046903ba801e603034c8a0048c0a4805273b61093025702b04158e26ce006882b4809b200ea01798140536280323039201c9cfd011b0052606ae00650b33805a206d9007300ba80e020d0309828044cf62876400d6066c003f002f8059414ce0173003d825f00500078185414062643143b0086b103f00244015400bc015f01b3805ec14f8038006c14062865c14d6247e014880aa8117804c106670035001dc00f1037c074141a266d808d40abc036087b3805a804df0177023c4060a0d110789814700a48012b3aa106a005d803042d9c06df057887c440e380724009500cacba010e404d408bb016080328319c01060084814341622132601951930d1c801f825500abb016501334060c030908868045c023215263241c39013f0323c295012c803668136c061a0317008c00c640e4c052a3620239004203a3c0d5000c40a6401b6c01be03180395150014200288058806c8016f813d40a00010d21e04820151002b801b006f508800141c061a4380d0402ae025b80b6001ba00ed0078003c806000707009596d0047802cc0d6e00c3026e00b7401c602ed0178023c8020e010804959ac023500a3c014400aa015980b0c099606dc0171803a815e403070184004340a28172b416066a0151022a80d9602ea018681c505e56428092e009c0555002d409f4312b1920697014e00ad4019206fa028d814780a44420095602c9007906c6c0e3c072218e04720355803bc05e400fd1a8d814740240012824c0046033900bbc05fa0114058d81c740a3e0320049414504230117c099c00e3018a01c7c1650390148c105f023f802f4019806ce0471813a819f800fe286025f083f80240117a02cc057181ba81df802fe244087f014802af401f820414fe04ca027980bf0021428000001f80d9400de00718139c0de6090a008903468024a57c04fc049e016f0238c0dce00e9058500c481e3409252bc069e0057002ec2dc600e50174803d409fc0b2527a0495025580ab805760cd90c7180b9405ea10fe027f8040c021c6700d2a06ab006187b6409de00fd017f06bfc0606030e0088804800a506ec012a02c3056c813980dde00f4017e873fc02000311008f00c800e506e800a80460023500a5401a604db087300bd005fe0300028b00c780a526e4009c0053012a019800cd400cd016981b6c05cc04e7038b004702252) <<< 16384 ||| 0x6e00892024e0129801c0014804bc016681b9c01d0091c049497708248014404e002a4025301af0019e00e00174003d01638172932c02490128801e00d4c04c701678034405c012f2017a004500a48192936a02780057013080d8e00ce0168813c445e40914008e86c90ba001fc093e08ae036100b3819a004dd007001bc41de404f6058a00c741a42352400930149c0a5694c10fe069f055701300019e0ed0086e80b800dec04fe008983c84164809260893844ad09099d014fe049d0950012f40d8008cf016e803bc0dfc01050489814646e4c03270195a11463a002100d3a14a0035e81330159e02ef27828041c16260516038c8fc98e81b1d0110810a0005381b3001a400ff40828241c0e2c0522029618f0e3a02a10054008a701690036801ec02ff498282c1c0a1e011608910149c0e587b804e80aa7016d00bd9660a070f018b00c880e4e012929a048a024e002ac9a0a050e0087824a40a58430088c0476034501a70055600b8096181c38061e0b29089616b0323011780cec20b80a618033c09a200da027a84c5406585a80cbc0486125c01b0c119e10d1016d0139c19d804f3087a804302a2a0d25392005a0343002f401800acf016881b9c3dd810f3047a80c300e2a0d2207929c8012d00af4097c02c002700139015d802f3057a803d8020a011607911a70034802d80d7c00dd037001b9001d604f3017b00c1402140316068e9a6013480ad819a402dd0070023ac0de6030a0f8e81498025859400a2007e07690238015d600f3028100468163a072601961640128821f809660ae0017984408123438c14fc06b30279024081a0a171a09908e2003d813000de40b020782814283234011e0a90921013d81b000996070a018f01c840a5038000002d40d9600f5027b844a00a52012a1fe00aa045a803b005ea10f7008580ca02252032a27c00a6015505ad4198402ec047b803e812160116029380ca4be822985d6a1ec2027082bdc05f4010a058581430122c07270095004acde00250154c00b4185a8db0809a406e10271803940614070c008685c581254032b3f60894015a012e0ad8406d2037180b94061a2f16028e82ca8bd00114091e1694035c002f8018240c2006f803b00a183116038e9990422801dc0d1e1894025e80af805824cc200618136c05be02ec008281c300a1c0515008ea380522809dc0d7a02c3006281b6c02000305088701c54423a5dc00e202c5048001408061c010f0288804544a3a01232ac0871006d013bc01e40b0003810040c0216030f038880c5406466542ce204a1095600b6801da12ee0377823c809f200fd10818141c06166d030e206a10a56012cc097404cb0176853b815e404f5037c823f44a06110700860047c02408cc091200a1035601acc0d7404bd08658033c21dc00f0007881bd415fa09070486004453a34031f0190272002681a24054206bd006480b2c119e00d50071003ac05dc08f00178803c801ea0b07058602445ae34011b522024d026180b24159e08d50171023ac6de002f2017a82c453e34031b029183494f801b0c098c0ad5057595bc001f8050600838142c021a0115168d01c8c1e4a73c0d8c04ef2078023f00e0c0307038582434062a151a0092014a8c70028c0dde4cf0007d82bf02e1a071a0192044a89680a8c259c02fb068286434125433018fa00c60a67013e802061f05008a004780a400523059516b0f3e81200058c10ce0272003b40df403031b828042c1a180314018f044800e467a814fa0680004a012e0098202ce0372023b4b9ea00fa2b8280c2c1e18050f019009cad0480a500d7006c1066e0339015da04f3457a823e8820a070f0289004885a5672000b20edc006f803841dc806f32a7a82be8c20a0712008c024882a5669c04b2005a016f8238429ea6905008480c60164401230395966012d001e8095a00c2057081bd409fc03090191925013d01ab4016a08c20671803d409f206fe0089834680244052700951a4003d80ad4158412cc026c07b8c05ea10f902860043412260114078d00c880e4e032a406027b00550533021b016e3017c81c30061a0b13018a00464024e608055406cc016c0bb8c01c8031901938e1063f8c38c11c800f3008e8049060000003b039fc0100048f026102b9005e604fc048e80c90af809d80500068f0056032d40d8406fc058e91e00380023c11580eb500780045c6e8116c04e0028f055604bbc11e004ff048b91c022c0416c01c614ef0578043fc2e2e011d2360658012d812b405c606ef017f8042c022a1917008c00c74bd01228093406ad0057812c401c200e2018580434062a0318008e00498dc801a80912108a034d00abc096006b1005b8238405c400f2018680c70064c76004d4046f084480a28216000b1015b8031401b60ae10179003f402486dc20de0889004d802b4056002b1016280b6c01f808fd008a8147406486d804de0a89014d80ab409d202fc057e824540e3a4d401cc10e9028081450162a0d271a8047c005c0239811d20701038a0047c1e4e012b266067c0053822e015cc16e90276803cc0202031f019595200280016008e208a7055c063a40dda02f3027c824040a2e01253220850012c019c4154e00ef037c82c040e2e051a01929500528001a0093a00dd007480bbc01f2111a009512f013401a74096200b200668034405ba00de027080ba411f20504018d00ca8e701210094c06b1015900b3411a208de026f81b8401e816f9007e01c10021a73418700684035305b4415bc06df017a033d831f202fc01868044002226b01c700ccc0c68813841dec031001888eb093a802201d9806e100710146465051d4111000af0171033d4022211191d2107) <<< 16384 ||| 0x5054400230055e00b8005f81320099204d3007683bd4020e0311018c8a47c0a4082010ea028c005000ae0257202bf036401b2421a600de01768241c563e072038e16750150012c8016600b5115c802f805a600da016f0140c160e01080289814540e3e81830ea048e0655802b8095e06b2015980ad4016c1eb9015f00b6801b604ff038180c200e260715008fa65034707aac055c06af045b02ae4258000d5016d803f80dfe0103008c0247c02427902d560ab60a600033005aa00f1017f0840c0630011a058f80c84c1811b0315606c0046600bc44a06091a009190203360330015980109058d0248c024e38409640ec0018482c8c064e28000011b80d6404c4026f013f00a0c290e098d91f0337003080d8806de0270803e40df8070615870143c2a365f8058400c4006a003780dc202f9038701c3c0a34071b2ba0454004381300058802d4026c00b780204010f088d00480be01950110e06c0036c00c080212010a018780c68064056c150e009c0253003f80612030a028b8fa004a80a70093c06a60054012fc01f608fe138801c5c1a30012b3321292014a84278055000ab035f84bc005f616fe00850b4403e30012601959d8003005248053c02ab026a88bc025fa18fe0185004302a200513058c00c98eb8098008ce0692036a803a01de014fd00820041c1218071003898346c02447580cce00d50174013b001e004f9037e80c10120e170c068787c6c064405273aa0085006a00b5409d610ec047801be4160e190c078782c6c024a07273680285005c80310099002d4037580bb015e005180192953003700ae4058810c80065003ac0a2a0718224086e016400b2801b204e90175813c025e20100038a814780a5064414dc02d900708039421d206f0117880c000a1e0115008e01c7822506c00138009d026b80b8405ca02e90778813c80e1e0915008d00c700650052b39e006f044e00a74014006d7006f803a80de413000283004341a1e0b15068b0045c0634072b45c086f024b85a70114000c400648335c05be12e60973803a005d415000383084341e1e1f16048b814b136829bc0d2e189c0550002cc058802c9076b8e39829ce02e8038009434162c1717039620c01598133c39cc06e70275003b4322e011f009612b036780b980dd402ed007e00430063e032c214044c005a802e8019e04df017e0042806180127029494908260015c00d6006f003801264056a08ba016781b7c06140d1c019381ca4e400930009e02570135809bc04e00076004080254213200b40b5d0037c02320f1c009083489138093c24d2027601408322c052a0299015a0bae8097e08df02870246406421f223cc2269003d83a2c014c30ba085f82b7c01ca00ef028083418221c01150b8c82c880a46012b44a12630734809ec011e02a60058822fc01c402e50477813d40e020f06018700c543232051d0891824ad320518c051e02b1065b02afc11c404e70b77803c40dea0d01088e8248c165670c18b61a63005283ad809ba0ae20373803acbdde02f107808040c063a0b233840e5b0e31811ac08e4048c024a80a94794c04b8006d01b7401d202eb417780404120680404c6106b0036069c80d180695025281ae0018600cc016d023a499de090105818144d000000233809ac04d81c72095201a94014c04ad01618233015d20b01098481c4c0a2c0d1e43e1067013908a90114c12a9035682b3009d600fe0a8481c5802341f1e02961de0133812803d480aa60a548035c0dd608fe03848143c022a031a0b8f044b0ee84280154810a9005d80b5c01dc0afe038780c54023a2f1e019619c062700a80055202bb0263003b005dc0114018e8c4780a440127336664e024281b18099400da0176004400628131903910249c0a56668dc9c0462023a01a140d9408da028580c40022201120a8c82c9c0e566e41c9c0662083a0030001840ada03858143806220312038c978013a002fc118002c202680139009dc04f4028481c380220012532e009a015f82b000da006e4027401bb80de80100008081c241220032536c045f014d01ba04200030100848dc400a564540cbe00db02738940006123f10028e844ac8a0131405b61ae7007d814300e3a01250495913036280364b1ce02fb028001c30021c03250b95932024a012b8018a02d92d73813d00e000d06008600c3832565c40d2806ae005b012f8058a0ae7037a03c18061805152a0043c004a00ad80d7c00e20083044540242292225e103c004380a50017a02e20072803c80a0a0306018a80c845644638047804620143802b0057a02e5007600bc801fa0705008781c8802566b40cc402ac005b81310019004ca0176003c011fa030f019596c002d01210056e06c401640432801b604e50178003e415fa050a00871ab012d0017c08f80684016500b6c01c806e5047c81c28061c0d2c314085f033e0032011c804f20b7c804400a500f2c2520a5f003080b20019e0ae40879063e406200728250026104678038005e40108028c8c70b678238001e60308038c8a6003683234013600b3005f01304099818cf057000bcc0a2059400ba086d074680a6c253e00ad015980af80d820cc403660143c0e2069024aa205d0034029b4090c149f005600ab41d8804c502838443c022001193861455122e809a00d0c069f095480ab0218a04dd0076813d40e0e030f018803448023009190095242032a8017424d40079024480268013814a9025e80b1401a006dd017681bd409fe0107078900c6016320d1a01952a1012e851a810f200850344802340534029c0854842f4097c00ca0468033980dfe0102018380420022005110f8d2a05bb0a754d0d0c6c12282d8e0e8365e0088)
               else
                 if i < 9 then
                   ((0x1c8c06d6027301bd40e000504008400c3c062e1318028c80c94cf8120c090806e6007a81c104210010a068a854600e325780d06068400548039805ea25080185004341e2a11182ba00a0015480b98061a010f0088024600238470114004cc027c80c3c06200511058c00c700a424ec010e0aa003660136401be00e3037c804340e2207212b40287004c01b6411be02e3007e80c34264046411300adf017e854804c02a600e40052a0ee0cfd0395056004b803d801f20efd008301428024e3d418e60297005b012ec11ec02f9018301c28124e4d000ae0e73015b042ec01d016f609888044c164e4cc04ae02bb0174063d80218151101898f2094080404061807110095814b0688e204093c04a10054003ac1202092b08961100e4081a780d4202a8065a023ac16020b2b049612f061e801a800e60281075a02bac0a420128059612e071e821a810e612e6039080ca066829a808dc0a7302510539801e80501028d90c033700200214404d20373003ac05e80701038d92b014000a88094a04b2025e81b4805d600f9008092a022581a94794c06b2035e8132019a600d6006e00be406020118312064b0043002f40d901ed3016b00b70021e0112048c148014301224057a00c8056980c3c06240b1820e068901640140c0a382180e06010d028a0046c0e38012018a2861026e80420061a010f038a00c6c12400523248043e00258017054c2287a036e80c20061e05100b9001c8c0a4c012a3461a3e01258097020c22a7a025f0335409d200eb027801c403240072601951c20e1f0218420f406be006307b5425b01ae90175843c00a26011500931a1011f0298404f40ca8016302b5429b034e9017801c4c122a032600959a0000047b025083aa0195e04d6036c0338009c40ae9007f82c54125667c0cf606a1075781b5801b00ee0037100bfc16564f800e408d80070003b00a542f404e404d2056c00b8011d800ef03950fc025e01b4815d808ef0281014540a443ec0d7800d70577813dc0e040108028701c540a3e11222b402d70072013980dee030803870a4540e3e21222720490024881260015000c40172043980a202b15008f89488bc01a40212206980154012b8098202c4017301c400e2a031f00911970148802540d5c06c1066f8045c0a3c01210191136003480a54016400c7076f8038001da04fb048b81c7812425d404d20496015900b1c01be02e0017681bec021e0b17059081490ca0122c0d2c00b6006980b7c061e051b0392113034580ad811a600ea038d8b20059013042da602ea008d8b10159012d8017606c10c698042406363c00d6c02bb0060813c806122bc01102695004e80b040de42b800e00888164a80a74019a2b400ba0270054405254018c08cd026b8043c022a011f029516c012e801e40d2a02c6056681b5c01c826f301878044c122a0116018f844a8e5809e405c812e502778b3cc0a2203130b8a80c580654528019004de1172803a00dde04f00a79804380e2219152920073016401b7809c40ee5017401bc00de600f9018714801398120021c400ee007980be4020439c0d00048e017100bb805e600fe0181014288301a3805fc0505038500480528034401f00705008500c80520334011a208f8008080424061430c08e43ad005688037815f004fb018082424023a48820e4048800618132c85a002de037d82c24123a0126282006b013904220058606cb01680038c01f60b1d0193004a4b0000013580a20018800ce026f80b8c11f604fd028f00ca4af811a0092802c4046701b7c15f606fd038f014a09f019a00d280ace007501ca05e802c005d4170093802b0026184b3401c026ff028f0fb034e01b0c018814cd026700b8009f42cff038f13a023000b100d9a06ce006981be829fe0105008b00478ac84180017000cd0169803b80dfe0305028480c58063c13242f0026 <<< 16384 ||| 0x15c00b3401a820ee0384854907b80b5049dc29090086014580e4835809a62b09018601c580248052b1aa00c5006601b4c0e120d0f019201cac7a001e4191c04b6016280b3009ce01050787913043c812101d1c04a0035b01b9c060a050e0289932053c81a10012006a00271014280e1c071322204770148002dc0dc4010003850344c1a50440087a0677004d80adc01e00300078983ca087868f4053600cc01780344c02321320009190e0e1e812e805980500078980c642a40032321a023d035d002fc0e00072009940cc004c80afc09b401000a940ab062f801e8053204b7036d0339806000728069612a072f809e80d6e00bc006b07b981e583a400ac02bc016b02b9801e8011e1900856003b80bd009f40107018f0c7052b009dc25be04e2037d00c1c630131c099214df0371003e809fc31400f0008803638432421be08fa037f00410820318804f00288066180b2409ba02df007485be8420850c1cc40ec3036e823a431f4330406888e20243812e0018204c905748bc107622051f2021087004e802940d7000bf016081b2401c4310421888045c0a3c071f02929c00001269014380a74094802a51e5300afc05c40311018b84c680e3c072537e2269024b842904634011e17c0e69224b80a9001f405040f8d02478025447409129097047d033f00e080510058d02c780244032a2b806893f4b80330019e0afa077e004100e200322009395b0c4b80b30059e00d20073033f00608011d009280c9c0a545e8019002d2006f00b9801d60efc028902474064a072a2b2047810640034005bc02eb027f81c48163a46020f004c202630932005a000f3027e81bfc020a010602889770025009e0092404a70361013140d8c02f3037e80c14060c071102931b6042501a480d4e10c50073013b401ee072622a0a4a024d8127c058a02e6037680bdc26000107028980498ba0122c0d36069f11800241c0e26491a019311303458327c015e00dd007303c00160e551a2240e9f01578134001ae02dd017305468023e0129262048603680235c01e800fb067f04468063e03292600686065802b5c11e802fb077f004400634052825e048d07580039c2de804f5008380c400a421b2825c068d024c812d005ce18f4087a8841c0224011d0390874a0b681a640d6804e3047a81408660e0912048e80ca096002d009a806e3057a86c08320e0b12028e02c74024652c05685cd3086a0136009b41d02038e0248c0250052b294048e0250a2b4c11a806d80d6d003b40604011d0591824a022566240d1c06a100539534c15a81cda0476803f40210050a018e82ca006566a0089202a70a698236815da02fd018401c288381924253e1ad3056d013a80214051600930a4ac930527c39a600e6007401ba801e8030a028984458064c2b2b0296185084f802e405a602e60174003a805e80101038980c580230072b03961a4044f812b8057208ea097d00c04063001192060467054f842b801800aea117d00c64710419c1924049c01570230009f00efa028f101022c0099c1d24109c05600039409e406f8038f1200001058003100a7005ca00e903790342c0218051f27e0258013100ba41e16030c038f8de023f8023001d004eb0276813e409f8050823a067f01460127419b202e8037581bb40df206fc038415c0239801fc0d3a04bf0f6c803b40210051b0091004980a545ec20e6027f0046002a80d7e0ad9017680c2022360322019301ca8cd009cc051802aa066680c6c0a4005281f200a01d66813cc1a100720009281ca07c08280859a04ed0879813d401ee0f080192917195001290059a00db037680bcc0dea04f6017b9360c5001a9011b600ed037b014340a1e3d4094400da056d8039c05da070d0387834508a04288099408da0173803f41e2805190295113002f80a88095406ca056d003cc11fa0719028f01ca8a90097c0d5400c60074013b405e616fd088f1110249002a8196402c602678136005d006ed0c7e80c780a505c00d2402aa005887ac8097e10cf036c0042c022c0522039416f094d022c42d6410bf006580b3c01d8030b018b014680e44052400941ae061e00250293400ae0558862c8057e02cb0271803a005d804fb038d01c90024c032841a0e3c014a01a68055c00b9037180ba025e406fb0082834200a1c0511068b81480064c012945800b2015c8136019c614f2007d80c141e10070e038883c5c0e40052201949cb022e80ac8019406d8026d03b8c01d410f2027d00bec02400722314105d0054802ac197402ca036d00ba805e406fa008200c80b48097408cc0077015480aac1d7404c400688137c060805072d00666013b802f4218802d1036f803bc09e612fa038381498b380194251602bd006180b10018c00eb047781bcc09f214fa0085804900e4c71804ca148b016180b1805d600ee0b7781be40df4030b019200498c281a2c41dc18ef068e00c9852093b81a0013090f8e083025b813cc09ee0f000a8482c7061002a0196010b7037981bdc0e120112008c101024c022a01d6008b702700139c0a220312048c1200000495034c0029c15500ab708700138c21ce0711058c15f034a80a9c017e00c5006f00b800dc602e7008181470af03218057e02c5026600b7801d40303038e11d074301b3001b604e40175003c00a12050c23802db037200bc022121b0c00930db006b803b406121d0c008980c986d0322c015002d7017680c300a2003131f20089074580aa0097412f4008181c407c00a240d7414f4048180410022835c016800d5037a02c0c06080314028b8f6003380ad011aa00d9006f8338009ca05010282004540e2e5d410ce0ad5046c80b7c1dc006e5038080408220801) <<< 16384 ||| 0x6048a804a4ca0299c2db20302018200c18021c0b1501949130631802e44d9618d9007f034002612090e028e132073180ae48d9602fe078005424021a0b0e088e131004880314559604e5038480c3412383c000f20891046281b2c19a206e5027801414021201130b8e0147c02486bc04f20a91025d02b141da206f003828141c421203130c8e01c7c264203240293804a107001780d740106038389424023e152100918449c125053410bc047a008180c180232031f03908248c064e17282980a5e033d0128c09f003030089024642e462f28009494b035183298095000d5037c00c482e321923189400ca4a50ea98215002d5007c0bc640a3605281d20ca5215300aa0096004bf017c00428021e3119038d844a0b4001a81d4a02a6085801afc018004cc048500c3c1a3603282ce026a0458012d8017e02c0036601384020e0b0a028583c6cb301268156006b6015f8131009ba06e1027680c1c221605122ca0089034d012b0016c10c4086e81bb401f60100018586c480a3061005120498225600ad8058800dc016e803c405f603001a8901c600a36012438610982556002ec05b802f1058901c6c124840800de0298075600aec09f800ff008d82c90025048404de06fc017f80c6c1250052a18000090ea00ee007e04c58023a0524059401ca88f951d401c802ee017e004142a2c031d0d92014a49f051d409060487005d0136009c408e401828142c0a2007160e9201ca4de841d40d060687004b81288057406d8007081b8815c80507038581c400a2e0d190492004b11e009d4012a029703510036005c204e5067a81c1c0e2e3b190b9200cb0dd8024c112a04cc046c01b943dea4319008f01484324856805260a95036605b6009de0af502890044c0632051b018f0147c22426e401340ca70059012dc31b006ef027801c480626111b038f8248402526e005341ea7015901adc0de000fb018d82c8406524dc090c0aa7026900bec024e052a1ac0c3b034301b480224032703950d5071d8042c1a1e0312008a004686a011d4016400bf096e003800616010c0f8780c500634051b2e60464033a81234095402b2005c022fc019204d0006a8537011c0030c0b8781c6c0252052b4640c5d0332001bc0d1a06aa015c002e8157e02c90d6800b540db80ae0008081410020a190f00920049c12521b2b5620e5d103780ae839a000d9018081c10120a0d22019200c9c16521d2b360726f024e002d811a002d9006d813d401ec0104058283c88065663cd4de069c015b012fc15a000d2016d81bd405ec090429c026f0057812f40d7e20d20272003f01608050d029314d045781af4019424d20d7200bf00a061304038681c98a602abc017a02ca02710739001fc07030a8210b0024002a4057a06e20172003bc01f804fd017f01c1002545a804900472003b00aa4099804ee0177803c005f806fd00800147042546a40ce402760252802a80d9804ec037700bc04200071c129516803528f298055406ec027a0940063830e808f200bd037a123e019f600fd0281014380230011a0093814a8d3038e800a80679024d8128c057a04c7006600334a9f03afb017e81c080a06070e048c00c68064e072a4ca0053012a01a6c214604ab036380b30059a14f8217d81c0c02260b180294004a8f20094c054606ab00678037409d800f6037c00bec261609130394084a8d1802ac059e08dd007381bb005ec150b0589814800250252a099598201558035c15ba02e70885804400e4003280a95921003e0132409a802d7007980c2c0620072b20000004f806c9036a003a005e600ff02828049c02544fc016602e8007b023fc02060705049380ca88f00acc05ec0aff0181834240a3037271fa00ba006e813f01e1207182b938dc02340320c057408dd027b843f00a040105068a80474624e5ec0cd01e83004b0126c099400ce0b6e8139c0dee02fc0381024143e2a031d3b40443003f82a0c052c069b025a04328059c5edd037385c14162a6640c86027f024001288216812c901651c37401cc00ea02790bc14cc01a00010a10a2045a032f8299200dd017300ba801e206f21882814480238012c3ee2085015102ad01d7c06c9006d00b7405e200f20389084704258658490a00d3016d0037805e40114008b894704e3c732c2aa00b1006700b4c05bc0314018b91c78d658450056202ce006801414563c032c1a6005c0040812b4096600c2026380b4009b20705038f0047cb90097008f80281005001ab40d6602c2036384364063e01210696191033e0023c054000c7006600b6409f00103028f80c8402520f2c320028f0163823300df00303008c80470023c111f019494f0566003c8020a0107008a80c640638031e018f804a0a701284096e00d2027384bb805e404fb028200c14420e0315019418d035081adc05a406e71c7701bec0e08250700858043ca60131c39dc090b0187804645581b1c09a802ee007d014101616010c018c90a023280208099406d4017d033f80e08030c21206650441002a8018212c603650032c01e804fd0f7f0140c02080d1d3500a8200490127c055400b3025d80b04298c00ca04658034811e804fb037e82bf80e060304028a03c75338122809160292034f822cc0d7606c6016502b2c05a40ce1057a01bec0e28011e0295a06002d011c40d14068b05598031809bc0ee1028401430123c112b30a025a033880304118c06de0272813f022100109038602c780a4c092b34808c1056301b940df80308018480464224c0b2b2460ac1018c824980a5420800d204da02748147c164c072a1820869024801b680dd200f00081834600e3e012402931404bfc2127ce6005d10236e0c6142fba0088)
                 else
                   ((0x7304bcc0df8011913e02e60a798141c0632011a17c0497027281bcc0a0a0707008c00c680a5247408840697005401b9409ec010003828143c06300729029597c0d210325c055006f6018000404221e072b2361c42074b81264015203010187814687d00908213202a90060004200e3436401000299016000c20022e01281b00280028300c5c065025c0e0c0d800e000d1026d8137409cc0cea02860f5013800b440db606dd037303ba809e4070c00931340038801e4015000cd03790044c0a3e03262260871103c80aa0059a00ec027e80c4c023c071f2640a71193c802ac05d806fd008000c780a4244430f208ab027a803e4120007211a0048b055581bd405f2170015e108b0259813 <<< 16384 ||| 0x6c01bcb10015c028b005281acc0db602de0970354000a3a434094402a51e530036c29c026fe0380004580e3a4b00d4404a7106d81b8009ea2cfe018b0eb022403288214e00a8126d803800dea14fe008101460a50192000e00ea2015380aa0016c02e0007a81bf806040512038c1890138022d8018a04e5017a833f80e243a009460ab60162843941dfc011218e06a3096d023940204031202918c600688536801c40ae50181014280a3a072320a02d1036d00b8809f6070a0d8e8348072013e00df6351d0790083025e01be0163a01240292814a06101224015406bc028c80c900e4a07281c2068904550133c01d000ee038c81484024a40000002302d5406cf017400bb80a080d0e0390824940a5057c051818aa0068044101e1c0d11008d82c940e504f8017800c60168024101e221318018d8fd015e00b1801d00cf40b82004442a300521238007600410137c11d00ef4097b0bc1006220515038c014700e4266c04ec0282006b81b7c15d000f4117b0c4100e2a071c068f0047c1a506e8018202d7007100bd01dec12fa027e814041e3c031f0794179046080b8801d614fa037e81c04020605252300ac1107581be80202030303928d70620011c0099824eb0180804946b039000ce012b60366024945a831d4456c0cd20592894073a83ad81da4050f028f0148469801e40e1e071e0390834a059009e4018204d0027b0045c023c1f281e202c1036801bd8122e031e05940d0005480308099c00e8028682c5c02583bc055202c2036704b4405d000f2097e01c3406584b8088222d1006c823c829f82b434820ed1106c82bc80df8010000928ec0e208936409dc030001928ab0120813b00ddc010b1140488024f0128c016c04d9037600418020e05080185949023f01a200d3c06a3045b01b64060c03070884128033f012cc156c00d201840a7005781acc05a404f810c08af1462013800df00111028b8c5005182abc01682ac4026601b80062207170291924015180ad00d8804ca0866013400a3c07232060050036500b300da000fb038f0c204280035409b202fb02938a10528002d411aa06d913910148c024a0727200000056a00c0056a8037802362d22039180c948f8230005bc00fd008109c58063615221fc0ac0006c00bf406040513168b01c880a504740110009d046c013880e262316029381ca08e02220053a0ad80371013cc02100f16039391b0b440026c09ac00db007101bcc01fc030823400800c4400a6c0dac02db0171013f005fc010e27202800243813cc09e806fc028080c387c01a1c0de606f403808970265803cc264c1d808d206cb0179854984a819a401f80508068501c985a083f00e100f0a0e604ce197e004380a4e248012c06ce00750bbf0121c07271a20c8f004a80a5805d440fc0b87014647807a3c09280295307e064380a3007191de0a8f034a1a3f00e302380a28052309a00a9006d034342228112315808a9005580b6809dc0f0d018a0248c0a52052b256047f025082aa4115604ac025a812e00ddc052105918149c0e52072b354067f0350812a0155606ac035a81ae009d604f7089081c9cb481aa00dd606f70190814a854003c80e5411c05e4098015000f40080865015400330019c02f4007b00c04022c390059802ce02708038c05ec03160091814900a5448c09a606e1017180c8c0e48112a18400a0005d81b4c01c20102028500484125440424f4009b015000aec05c20302068206c28021c0321009182ca8c00000a3d0226c19e200f507820d428061c212323e067a054d802d409d81ef1047a813e009f80b0a199195e0048802a8056a04ca0376003bc15e20af5037c01bf0021c131c0c919bd024380a44055406ca006680bbc01f0030e0288804682a38052333806870166813b809e202f8008681c4406341b1c039195b02330021c0ddc06f101868747002563e808ca06660443812dc02020117018e01488024e05290195979033282a1c0d6e04c702648036c09f40301008900c5c0e44092708949b80220002dc0d8e06c9026800b6c01ea06fa028500c480a3a172701949b70d2000adc0da002f5038501c74324e3d8388004b5025e003d00202010e028a00474023c4d4048006b5085e00bd006020108018701c50063a091e2a81287005c80af0019a03080b8f0148c798521c057204bd04668133801b604f6027f064780e4613272e40064034381af4159a06ce016d843d80dfc0507028d88c9cb880990010400bd00670137811ec0707038d83c9c98001fc050402bd046701b7801d036f6008d90f0037809fc159c02e80974803b07dec091b21c086f023d8035829d202ec027a803d8163643414de067b016b01ba40dea02f600818ec0266013a001d800f9048184c2865802640d9804d7037400bb005f20b030a85004680242528053206d7008004c200e140518018d00c84848036406001508088c088004a023640e10050c018c0a700408225009600ad903860a6014082a50216000b210a02b004590033c32001a418e60ab20167814500a5030c04d21e73038a01ca041029cc09ca1040dca08000002ac1f80aac017800f60fc00ac015e003a405ec0517008d8dd002b802a8055800ce01748445c123601222380257024b80aa8059c00fc018b82c6c064446c0d2e02fc0b40115138c0590263013f4062a2d1813006c60066803540dfa151816e0466004d80b3405aa04f1038c0d603330226c097200e7027481bc46a82a6c0d7204be017381ba40a0a05191e8049c035f01c140e3224c0d3800be0096072023c802dc057c04d80291804a806583c40cf200ad015b81b6009bc04fb008f81c8c06544c0055a06de027104bac21f60119018f804) <<< 16384 ||| 0x8c87812ec0dc414eb017d81414063203231dc04a6035d81bac0e0a2340d4c04b709806b7006400394023422c00c8048d006380b2005ca031a00960ea013201a34251c02c70074004a812583a4291c04b2017423ca816582a00d1c06b20285224a8025629c18a20cb20059812e401ee070a028b804942a54032b28c0e51075900acc217200e1017b834300e2e09250395145064300ae401c002e1007e83c30164a3901d0c08e00274003d805fa28c15c000e2087400bd80a2a28811c408e8008904454024005240293804b08084a1815c40ae801890245406400724089380cb0900000027001b4290c04fe058a81460124e3fc049c086d003a81a1809a004d3027d81bf822300b272bc166d103a802180da006d3037d803f8063047430da3275044300bf80a0e2f030ea0a86007901c1c4d84bc405e4011b099409a02508028829e2031b0a940b9022501a84054404b90378814980e503e020940461024d01ae401ac00fe02808145c0e4c4dc187e024a083081a6805ac04df017f044040e2e01262ac0e3f0130803340dbe04e7018080448064c454095402cd03738042406242d00d5400b0006600c24021a2cc056004bd0466013d02614030d008c0f2023b01af4159810f4027a8542806303c40cec00e3017a01bd40e142c0013000ab0171804004782260055600e7048008e054c00b9c1600010e008a0045466834100a18030e048a00c54023801251d804fb008083c100e180b14018e00c94758031809ec06fb01808042455001b0058c10f60184889013603230094c04cb017b0a8024387a300d4c00c403658138025da011a20e0687054600b10019406e00a76813c801fe0108008700c68b300134059406ed0379023fc0610030e1ca024d057f834983200164012212d4007c0140c0a0a0f260295103042c80a44093214d4017c01c0c0e0a072a0296122052c81a64016006d4007d014980e58384056000cc017d0040402040726180000096c02cc0075803c806020902008f0ff025a01ad805d602f2058100c786f011700d6805260fa065c028d004900e4c27008b204d5008084c3c0e34092402938fb032c81b5401c600f5048084c142a1e0b24039393a006a8238c05ea17010a8281c3c1a24052223204a8005480b5409b40ae3097f064040a08070507890345c0e4466008fe06a80154802ac097204d9036d013a809da00f0117f044100a260f17008d004881a588dc00d2067f0155802b80d7206d90875043b405e00efe0182004340e26031a0191004901e588d804d2007a005380ab805d402ed01868145406484d404f402a7005b803ec262607151a800af015b812e8019202fb1189834681a4844c115e06ba0164803a409f612ff338984c5c1e34051d0792172024f84a98155e04b4017481bec29fe05083789814582a2e011a038e9b1034f81294294c06b4027781bfc0e101f13088b01c5c0634012c32010a50353013480dde0b13018b00cb07781284054a3ca6006501b480a1201291dc10a1025300b2809f2010108848146c2644092925a049e015081a98197400e4087c80c040612111b0a9102ca40a566300d3c00a60f5d00b9005f20503018d81c880a48072b29602a6025c02ae801b40703028d804880e480127254005e035c0032009ae02da008906c6c06440927252025e023e002e0059000d4036b8139412241d1b1b939480224819f0252e04ac015c00b500dca04fd0b890046406363f2730e1049022b8525c0d580ce0037e8644806320d1a24c0249032b81a5c01680ee0007207c6872822d0018a02e40074813e4163405231c80484055a002f0118a02e9037c814104e0c01110d91804a0b1830f818d60684015e02b1409c604e8007701c105a0c0311008f814803a4603283c40e3e073580210098a00c6037181ba005dc00f400820e418063e072001919c1044204314058c00e3007580bd001fe03040e830142426285800002a10013402c5017180bac09e800fc017f80c18221215142fe029a037a003dc05f80309028881c507f002c005ee00ff0388804500a2a05221fa02b0005f013b001e408ff018a044540e44470057c00c2006484b5801b204e2087600bc815fe0315008b17b0643802bc118402c90a6b023640dc402ec027b02458ad03a1c0916009e015782b0801a010d6056c833880dec0b16008e00474dc81a2c053c02d0016b0036c1dc400f0007b00c70063a05262f008db0478083d80e4c25c012a00c9066705b6c15e024f600810047c8b011f0090202950053802f805921ece176d8040406040507018f995033e01a0409100097015380af8159c30db018081c1caa0118c211002970050802b0096e04b9027381474998198c051002a1015601adc0d7206e7028c044749900240017204c0027d04460063a01250095111023680a40057206c00071003e40df40508108c0146c064a032a320066d026a00b8809ea02f90384094600e3643c0da804f1037a8042c0a4c2b801a806f1018581c9846811d024fc02d4027f804080a123300ce8147e02628131c09f606ff048101c2402584ac00980074083f003040d8a06c7027201bec2e04032c294084c043a011ec04fc02c10062803440dc800e80677813c009f8190202939c905260119c14e8067b004900b14099002d1017403bbc0de010fc03939a8083380a48094606c8017e004040a12011820e0267004481a8c015600c8026c80c040a040709018c00484b300a24055602c8036c8037009d004f9038100c8492812b405b806e8037c8840356814402181240222005250c41246003581a4009e603100d928c11123009ac09ac06f3027a81400021e01170e929203c1d19e24b146469e1c7d8a74427e40088)
           else
             if i < 13 then
               if i < 11 then
                 (0xdc802e5008982c5806362fc096c04d50189814804f01ad80daa00de028001c80024601281fa0489006200b7801dc0700008580c8c06500d2b27806890162023b8061605100f958db023c82bb80e200b2b13406790071803c03c802f805c602f00286098015f01c302b8120c1b01a0c1a8143c1a012e001cc070f0296093035c0031411cc0cff0294844b06900b1419b00ae60f7f81ca4125834408d004ac076c003e86dfe0b2c1a006680356012f805f43eff02828cf035f0037001fe070511c02dc017f8142002362340a080708018d86c0049003a80e081ac05240499005a00ba84501a640568010a008b8146454802fc09cc0104018500430122e11191d002bf0373013f40608030c0b8b80c64738031401bc04e8037e8645c0244318013c02c5016f01ba00214052001910048c82801b0113c030a008b01c801246052a1c8026c054f00c581646072a14600a404408a40277004703082a9021dc0d15018e08000008ee078a814803f831c415dc04ff039009e0029801501ce204c7087f8bd0429809500d8e02ff1380a530039013500a4826c04e400b8086a0141c0e4801251b402b8046a013b425fa110701928d9025b82b500dda14fd01838b8035b802e40dfa050812e0060023a00ae4221025810c00674005e0136c0a0c03081aa0a60003400af00db60706028d014887a009a0197a0106038d01c885983af401de0306008581434590139005de0509018581c3458801e801bc06e403848046458001ac04f400db016f0140c1232051c029410f013580b6c0e060b19038e01ca0670021c1680a1c092205030d80691095f8137c0e06010815604690056012c4297e06df01840ca083480ab00d6206bf00918a90928809a409a805120191814a064089440da800f3008881c480e5031c1ca204b20271013a005e6091118c10b2026a01b880dd000ee05888c5062181110092c08b2036a00bb8022c3901c861a44034b02ac801a80504018b0e30e220235009aa11041040244056a01b540608204000130409a817c015810c1036a07e023581278055802c1066a84b94024e3f420d6069e025603b5429ca00ed008700c9c8e009ac215800d5037280bb409fc0100008680c389d80ab0098200d2016a813f021fc0300018680444023a568014e10c101690136425b800fb037e00bf80622091d2b2006a015380b0409a806d90a6e00bec02160113058e958043501b500db800f9018580c4c6b829a805f2012a0ec092a06a047f005c02ca83a019fc057014c018804e70a208c40373833f43802b1009c600f7077e814285783244097606e3017b803f40e143381d2206bb026a00bf44e082b40da82d0409800b40a8204c883581254015402b402680139c220805200a9110a084a80aa80da006e701820147c0e400722212029500520036401be00fd038f804887400250054802d9016f8038041fa01140191107014a0026c095202e0127e80c506300a6c0d5204b1005f013c05281ac4117c04da0878084065882af8099606da0178003f46183ac40d9604ee0679023f40a4430808ba00ca037707bc815fa07220095014b0808197405940af2029200ca80e5830000002e80e4817c096202ba0289804904f012280d62010c038980480024403241fa068a00618033801e4030c049000c88264c470017a02c3016700bc82e4015261b60093015e81384021c19200091044987d0824c21c2030e008780c88064c364492600bc01708038801f8010701878f8015e00b8805f8210712e2507008584c500258258018e130201858545006582d4058e04ed0a810144c0e282d00dda110203898047c02582cc00da009d00650135009f82102028180440063e092c2a4026d014e80b280da806fc198101c0c122005290596151024480254098a1902058801ca46801a24052a06c5026984ba801d60cf900900348c97803040da622ea047583be406401f2300930149c9700b0401a604d6007203ba815d60b23019306c9c9680b4c0dac02e40078013e8023059271d804cc02680038005e006f <<< 16384 ||| 0xa018c01474fe4e42c019010cc036800b8009fe071d0c938ea016400b300dfe1a401b600fd007f804440a462a0018002db097880bf405fe0311008981c8c838024c058000e60a788042c062631808860293026d80b980de200fc04858e50d2184b640db612e7017e05c2c263e390388622d91c738642c2a3e28c048600a5006883b6439ce071f184008d01528f298016a04b6046880b9c0a06010a008f141064380a34013802b5035b02b440e0613050485014440a34031e3000001d0e048f044e0035002061505058501c440e34051b008f97f08478126c153802d4027100c0c0e0a0d1a038d80c7caf00a3c0d3606e2008c03c68023637409640cce018c004680636132000910fc03590030c1d9c00d10079003ec06341520019113b01618033805a200d3017900bec0e403e8059c02d30080879004e0338019cc09010082814a402563e000b80462044e03b801dcc0b010182834300e52032b0296177012e041882d3800c8007307c300a2c072c22c02620c4e00b2009bc02e6028582c300e2c052926a007f036f033b40a0c070b0289804580e5245000ca027f026d83bb4220c0713048b014880a564cc04ca06db108302c580236112203958f2128300c6c06441c4018600ca006c81450480230c059408d9007386c505782b0c15b202e70e8a0046c524033808fa0314018d8047056402b40cfa031c089006c0076804740640012711604aa007400bb4063a032715406aa0174033e834813a409f00efa028108806630034009a200e7027401ba40df007020091927004703b18019e02d0036880b9c0dd000eb0277003e00646052430c028e146300b3c05d606ee007900be00e48414558c00df027280bc80a02290218c02df0372844044180230095a02c60180882002f00200051800ab0356812c0099804da202085e014000aac216000b3036601b6870000052f01210056002b3006d0137c6f81a10018602da036f814385f00300058612c7067e01c385e80b00298e1efc0289004b05e01b1c15f80105098601c48065836c09e603050a86004744d0137021e6070c018e8047c0a4e364018806dc0179813e80a3a031f03938f80162013940df4071d02910b703728039c01f405040082804180e443d824ec04d4017380be82208030501830345c0a4e4d444ec10d404820143c1e2e11271a80e76016a05c10221e0114009100c9c798026c01741904048780c500644348053600b4015d02c3c4880ad0017e00ee0089090025c80afc25b402ee0189004780a543bc0d7238da028980c780e542b8019434da007201c4c468114805940ada017208c0329012c001a2050602840143c6581ac011a204d4008081c180e10110f008b84c60950120415a206d401808040c061e0113018b854609481a04019004df04818142006261118008c908024d812ec059006df027402c0c0e100318018c8047ca3802100d3604ae085d81ba0063e318110810ae015d814102624294150808ae0382054484202ab801c4290503890044c024430c014400a304710ac141226032218402a2015182b8801ec00fd038285c4c7080218b9b204e8017b00bf43226051d1c0000050c048c316c81ba001d20111008d01c748f81a3001922cd9047480c44063401231fc0098024c80b2429b216e9007a80400064647405300699036c863a405ea03001b80c42004f04be4020605281760e42014f003c029f203030085804480244072827400a3027680bc021f2030b0489004640644464054604e80376813d805f20b12018c8046c8c01ba00dec010b018d8148c5b813dc061607230295896037b804140240112b12a0305008b824800a42092b16804ca00678040c062e0b20039082cac79802e00d9400ce01678038009d803031e404540039011e4057002ce017001bb00a564440ca80272033c813fc0204010f03958f0037f80c08061e1bc0a180b419fa070c009286c007983bf40a1a032511602f3028401c34025622809c200f70384014700a42032b19212a8065801b8411ee071c08908c80037811c429500eb0007805bdc0232032106959270137819c40d5000b700668036801d002f00c7b80c640a4e1f2b30c007a005400adc059a02da0071023a00a3e11270595814b0b2809e8055008e205740141402100114038f80c9c0e5851015c40705018400c50418129811012540d4c00cd0c20481064901a54197e02cd0082014a870000034087a481d7e0304028501ca86f8021c15240498004c802fc0e14050d009511e014381a60053208bf038680ca86e81214157e00f2008689c03428130819ba04e90179024340a24012b236009503610135c75ba00df037480430161a1112008f80cac0258668052a10d7216e80b7c09f8030c02870043c1224031f0196179006200b5c01b402dd037e04438061e0b1223008c4016d003c4020a030e00948d7064282b1001c202f10182804180230032922c0e85025280b8401e80306018c014a87a81a94794c04da0272003b005e81b2a1e80ca5095301b680dc802ec0277814443a5444c00e81ea50a53002b40dde05060888804780654012b2a40274055281a98055a04e2007501c180622031e0195951037100ba826541c02a54052c09e04a0039501cb037011e00d40134188206780074803c0460390400f008e901780046455809e015d204f90283024640a34328097a06f9038302c6436342a40d7a050f0e8d068038780458123419c09e80109018b02c684301bd009f603090ca04e40078043ec0226011c14806e40478023ec0a100313018e01478024c40c018e0af0057d81c20223c032618400a1026080b1c063c204054206c1027e060314215a9893b43a391565871b41cde0088)
               else
                 if i < 12 then
                   (0x2f41592072c0fe04a2015e803a802582780d4402ea019607d005703c0157003940a361ec05ca04e6038d804744d01b98063a164016404b5007d078005600ac80d6a02fa12e02ac02788042c0252258096006f1027980c2c06522d40d6004ea03798044c4a00258093c06ea0189804a05980a580d3c03280e400570071003b0022c24410ae0071024f8035405c402ec008580434062c4c014ae0271034f8235409f2030b01868ef0256002d015aa06f911c06ac015a04d008a804a42601294014c0315019488b035280a98250149c14802dc018e00e30893888015b80b1c05c600f301938a700428026c05e6050002930a6014280a6c01d4070003930a50175004b022013c8065810c09ca06f208404df03728139c30812000dbe00e303738800000680004880b8c0a08050f028b0df0148812980e08070f088b0be025281a98062c1f400cc06a51e53002d001a600d400828146c8e00998116802d3046a0140c060a071b1f616b4056a003d40e06268316800c8017a879003d01278016408c8008b0b8043d04278056416c8006f80c586b829e8053c18c8046f814505b0127c15be04eb038a004545a81a7c094604e3037580c540a3c35008a4009f035181b8c19f4071e02938f3032900a7c094400a3006d03be80a4007272240095035100a8c05b407201620295026e8046c02502400dba00e5048d80ca047823941636138097a16e5007c0044446812e80d7a0ce40c72813b005f004fd018890c085d07b900dd806fd00860047065812d8117400bb06610132015c804ed0079003f40200030c018e18a035b02ae805761ec2036401bb405e402fd018000478a482b0809f2031e0d004d0087c8044833812cc0da008f9028800c485301acc01a00af903880850168024005001404022218c091802a0027e01c0442220116184068c0262803b40df80101198880c5870812bc0d8a02ed0180864445000003578031402501fc058a04d30074084a04f001900da602e8007b014684a5037410c804c4027380bd80e342f014c806c4037387b025603a03560145802581e40a120716028c824b04c04b4409ce00f20384804580e320b2c1ee00881c6881b9c05e40109018b004707b01164051012c00e68833a80612031c1ea06590a6000b441dd4051e16806c000690143c0a2c111e16602d2038781c58063c24801f201120a204dc0276023e40624011b160 <<< 16384 ||| 0x6dc087602be40214091b15e00ab0176004000614171b00960ce0155813fc0600191b01960ad0071803a009ea06ff098481474024e3b001bc08e30073023a009e806f50a8484474064e4ac4dba02de057180b982dd006f4038480c74850b37431d012429ba00ff0901add017f80440338737409d805000188086046e81bb009ea070000958a5023f0027415ba06f501958a4033f01214053a012410606850257024903101274014806ae0262003740a18011b0592101063e01a74054806c4016e81380020e070c018d9200000e7c006201b8001e8030702880df01620032801c402f4097d814140a18071023c0cbc006000b2805c414fb0382844300220474091a1ebc016001bec0a08090c008700c40024a4f00d1a00a6005602af001f60704058600c38064a4ec00ea0079004e00a98055804fa017d8145c02524e8188e0275013c80a70258a06fa038b80ca48c8391c4d0404ad0a6284c605c049dc590406ad0362804382a3035c28ee1482027e00c380e302d80cee0682005201bf04a80a901a0038819802a811c404e40090092045502b8821c804f6008e824806882aa805c810f6008580c74164013221e00cb80075023d80616152215e04a3075c00ba815ec072215c06a305a00a3026604c015181b3001ac1ac00ac12a1025d0033005ac00ff19402560a5081ae805980cfd017f804807481a84098600e9077e804580640012b1d006c3017483410020e0316009100cac738120c01c00f04018380c885301a0c05c011409de0d1f088048d03778142c1e3e20c0d1a04f208858620379013e40616051a0292804a060812140df20512028a01c68224a09281c0000210a0712038a00c9416502fc050a00b90084804a84f00ae409e60909028e024a85e81bcc1612071c0b9509c0237813fc02385f2a136446f064b013b80dfe0511018e1c4a87d129bc1d2c06ee008101c4402463643cde03020491814ac4c031182cde0b2303958970723011a030de04be026d013780a4c3d820d006be026401b680dbc010603930f501340432001b40306098e0b4016400b682a381cc518a0101028981c7049001e0558a03010389891013c01b140a12051112004cc007401c240e2223c0d9802e8027906e026901bc82681b480a0213022020ac0602010b094030b0994804ac348041c0a3a15290195888005500c1c0e3a072910e048b004f13aa83301a2c053c52aa0075804705281aa8016e02eb027800c70023a051e1c800aa015b81bc0063a111e14602aa018f0148831013280a20011f0391014985081b2802180710018f80490224c300000126c06180523049200c98025637c0d3612e3028881c8c1648052604958fe025e8331029c60d0a0888844982e563f40104049b035e87b1001a606e3078500c44064c192b2b802820244012380d360ac40169803a87d81a200d1c02ea008c89a026680c642c802600d9a00dd0082804285c00a6005ba03050185097098383611838048c2a8027409d61f070191804b05a001540914029d00580035809b204e4037582c1c0a18032c2e60255024001a28093c02b0006700b580db206e40076813cc09fe070c02961d2034001a78059c02ed037981bfc264e072c222152706012890270803d00200050403938cf1144802500dc208f4018001c106703a2405280af4028308d027d81c180a320d2511806fb038c83c94358133009a804d8007d8049455043300da806d8017d80410064a324092c02cc0182014704401a580e3811c099a011c08c0492086680c703281a48019402cd0c800aa005d80b28524820c055402bb0074003f45648288016c02e8017e81c900254284056c0103019506000000af027600c0c0208010b00860df024080abc016810ec028080c109e16090c23c006d034080ad0017a04d2017601c04a616170c27a026d015e81b4801ee010a038586430021c0124099395c0237049dc019e02f701850243806481527236066e0a3b8233c01fc170e0393804ac7d019dc019c0acf017f064380254032b1f202ce0078803f00a0a092a17002f1017e01c142e5425c020a192a0ac0c45018285507228031409c600fa008e0b4016281b8c05f4031c14920b3026d013dc56481c80db400f3037b8046c0e482c4019826e404798145c0636012800958f0016611b902de600f9088b80ca006563bc017650e40c7980be409fa0317008c804b08700aec49c804f8037e804440632032c1da00ce037c014000622230419c0700028206b004e01308659c04e203820041c2610011f214029c0361063380dc40104048385420022e091f25203040b8381c20122e171f15000db02800641c162e011e0c8f8c7046d81c0002040504018f0a6056d824080e08194160409001f808c08ee0499017e013fc02262880cee0699037f80c4c0a4428401ec0d1e039106000000bc047b07c783f80af015ec00fb098000468163c37805f61500008a80c684e803700e000315068e89c016e014141e3a1ec08ac006103828043c4d0195804c205090187814745c802640a080709038e898014c813f40e080109008e8b70d7e824240232031d12c34fd058480c643a8032015fa150059005020a607020291014a039003a8224407280e2048d01750044806442400d1a00b6018906f015b02e0257013c802381ac0d5c06f2048e014a045003c40226171c0394089017880c4c32381a01a2209c01c000f607888660170003ac09d802f6028a004946280bac0dd80506088a00c945203110016204d503830041c022203141c60e440158803040daa00fe008300c1c0622408058200d5007e00bf8060c011618202d502720039405f80916008d8c02914115cc73582d19115305ab013880088)
                 else
                   (0x6120fc26440f80a0601070085854884e8133c09dc00f403818241c061607221f800b5036781bb811e80b071760080025880ad409ca00ef057a004407d02200356206e5017780c400a3a36415001cb1025e81c744c00ac40d7a011d0295097018e8147c36541d80e3e1d2a0aa0cf30195054025f83bcc2981afc021214809f00909028c071037c02c240a2e071812000a9097f81c5c0a4223c055204e70a7f81c8447012f00dce06ff0da10bc069304c062d80af019d20f2609960ab072d802441dd204f90a960aa014881be4024e072c11204be007400c9c3401af805d011c09380980d38094195a04fb007f004804207ab409a806fb017f01428064030c08940aad036a01c284106928019404d9026d00484024e304389402ca036c81b6809b80321029180c9c0a50480000092801b606dc039181ca05f8129405b600e8009409e004b01a94794c04c90474014100650052a23a089603648137415d00704008301ca87e02a58019206dd007081408060c01131f60c97016480b840e04050404898da074b803d80e08010a0b898149c6c8039409d002f601850644c0e4e36009a004e2017281ba025d600f000900f7005a01b4009aa10e20074053ac05e001070190136015a003400daa08e2017401bac060e010f008893502488031805a00ae20487824446a011780d2208c6006b003cc1a120b0f0588913032f00244158c02d6006b80bcc3e12012c2240291016b82c24065824425760c045760bc1d760b802520b0013800c2019486b014e00b0801b2052011402d9007181c8034802f805c601200d002be01900348c3383c8c13012d4097a04f90287085085a86af419b606f903870a4015a872f41db60506028a8a3015e803 <<< 16384 ||| 0x9409f20706038a8a2026280b940df205010686004886081b140e020f0c0191080000044b006985f082580b4c2f0092c095605290fa007f0355803e00a200729178027f00448031c09b808f8038801464024c46c111202c7086e02be00e3203261b40c49054481284098200d0016e004140a4001232720e490350802b00d8202d0018281c801246460055804ba007285c8c4b842e809b400db01728648c5b00ae80db408db0285804545a82b6c22160113018a89402448029806160313126068901530045439003e8062a01230e202fa009000c8c3800248124013c052400e2138c02c80470136c05c42d180da06db0089854603601360062607180d60074036c04a013a02906438140c0a181a01d0e00ec038181c301a34051e18e02ec007e004641e34071e14c00cc047e00c643284a60019002cc057e0841c4c01318059018c00c21c980363034684100984053000f9027d03c680a4630409c008f9037d0045c0e46052a180000013200cb087002be4062e491f009181ca88f81204053202cb026a00b8001e60d052a8f8248c9f01a040da802f3078280434723e17231fa030d008d0747c32462700230031a108f87b006680c600a32251f13402cd038c859007f838003f002c405fe051312e027e015881c4c3b0039c09ec15005ce10f60a604e5017b0144839002d80dca07120e202b606000be027304f015f0439802061b808f002e6007d00c0c021a2b408e21078017d013f0121a2b00ce202781374043f0161a2ac00e604b3167400bf045021cc0d6614e802788890539812640dd006f1007b004046401a6405ec030102958870265014140a1c072b10c06ca0382814180e1c011d14a0480038300c743201a0001ba0503028c883016e81c0c0e321881890007302520036c1a0e011900960e107240019c04e606a4005d8236c1e0e0518048c804701258580000099c05760adb027a803e80e300b19108e02cb09f812880dea02fa0087894705f001a8013a06a2048781474023c37404d4029d02598034809f20108058781c74063c4f00d6604cc01690034c0df203081b6044903660234c3d0692408f600b00569803dc5c8712420f602b0017b8980124809ec198400fa007e804446b83b0805f402fd01888960063035064200b1809be1d01d0806df008507301850046829002b801c20508018d014705880ab805c20708038e09000788047027823c40208031c0dc0af1007c00c1036802c441f0130116224f8008186b005382ac41206010f008f0aa023300a9c1606010e018780c78648199800d6010501870880135833d8060a19c01ca1ef608c04bd047285bd802542140d7a0ae50c7b024a8420141402420b2a0c604f40382814300224032114400ca037a034140e18050f01890144c70823281e0a070f088981484500000565014380626072113e04f3038705e0379804380a321f401a0090e038c87c0168014142e1c051b008f804a06d80164019001040382864380e36031f019411a042c8021c05900cf3018200434022801212320a590143813481de6030d018a014780642460014400aa0369014480e3c2dc054402aa0666803d00e242d8089c0ecd007680bd002242d40c9c02ed028880c484a0124001a6050e0388893034800b4c0e1c1c801280c405280c001fc0bc011a00b8047f06e094000a34057004bf026c82bf86688a00217e10d90d80e800252022fc05b20cf502940cb035202afc1dea052003940aa0659013780e401a409220493075901b7844011f80d2206930680004a453841f8012604a7025783c00065231800c8027e044981a9c0d5e130118a02640549802bc09da150102948c4064f80abc0dda070103948a3022403a7c09fc011d1041a48037f00c743087120012800fe0c000004900294017f07f006983e00390234c0a4a1f440e416d30071013cc0a1a072502938fc12390634c05c400f1037981c340a22072723602f1038885a0283004442c812480e0c03110f006920050013f43b80a800dfa15801a400fd02890045c4a8016005a402fd038900c5c5a009600218010f0290893005f82430121e112112402bf058602c3c0642012c16204b40196050024881ad0278424419340ce2007e80464570121805220e9a0771003cc05fa0319008f0149c9681a1811e6050c018f034880e4e33008d416f3038603c8845819a809302ef30288004784e4e05291d40698187981c40063c472703948c90273813f80238512711000d10373803f421fc031c12938c7025700b4401ec02fd017f0a6024181ab84de602f602858a50341833648de6070b02940a4006803b6455e60509008901ca0618021805a004e4007681bcc0e1203120092902014301b9005da04fc008480c940a5038401a210fc0184804740e50280000834409b802fc068280c745f8025c65a206dc078289e014b86344020a052a13a04e80182804240e542700dd00309009507b004f00ca82d00a781c8132401dc00fb0f00097026201b2409d802ee017d8142c7b80a5c218806ec008381c2c5b012dc058803070ea06b70077814743a01298015004bb006c00bbc01e2071d1e610a6015401aec099402d80178804b07900a980d9404ea0196091023e032d40dd41c00cf800b1075a812ec097e2bc056206bb035f834a447001981e5213400ca0266006706c0132812f4059c1ac09601abd0693814b04501ac0397a0f2703960890233822f4097e1a020ce007b055e81afc01c400f218e0267043d80b8805e4012214c0a7b006180c88328230c09b6011e0c804c10b6181b6c063c20c0d8218c3006d86200648032c09aa02db007e8a1046480b2c0daa02fd02960a025290fbf0699a2aba10238568414c40088)
             else
               if i < 15 then
                 if i < 14 then
                   (0xa280d7e00e20fe04ac005c80b883f01ab0057200c8098f89d016404b980a2c151f13814e6038b01c7c3d8439809d60116008f89a017301bac062c051c018f8b9007f01c702c0037005fc01200ee02dc0089804500640012c16c04d9018980c500a4e032c16a06d90393854009003301900320036004ac28821b00156032b0e00a6c015584f024802e003c8424009ea010811a02790448043d40610230152002f509604910540c4d034880264098600f200898c90726822640d8602f201898a8054c827006f004040 <<< 16384 ||| 0xa0c19805bc03010883065025b00c1822012740d6c10c0d3a00f902938620248803d811f201070393814b06081a4405ec0af9018381cb050000065d8030c01e0012c13e1ebb046180bc00244032c17c0abb056180c883e813cc0218131d0f806f30186054743d81c741d04c10022601270f200e60a820244c064e26005cc0704028482c4c4b80178096607090ec025e08598550159833c01a0c1d01de00f060a600d60279052016b013ac0de40114008d0b1007001bac1228031a1200c4c017005c503783930015204d7178a08e015481b5c01c8311411a04ad026500b9001fa050e02890cc035681b2805fa070e03890ab098d82a06420137809de151b1120e84086f003980dde00fb008381c6c7400b7805cc02fb028180c1c023631c0e060110018d866007700c400242012c10a02ee109080cb032002e8021a33210c604b8015d01420061a011b008f864840a564080d700501038400c6c063e012703958e1027a01c040210032710000021e80308028707f0073823d00e1c1f805ce0af40ba00f6008985c026480bd812261ec094010c9058987a03500232401dc011b1320ac9026d80bb802120513018d8d80053803480db60309008601c4c6b80a9c05a40506018609603830350264813440a1e1d00d9206d103878a4681a442cc09f82b1a0791072003f03260514206fc028181c6868809f81d3050a1026881c0c0236340494206d1018d86f063e8138427079f40dc213414fa00d8098008f025a8034409ae02d8156028f035a80b4421ae22800f00cb5016b8046044821e0090a0eb5008300c6054029e00d0a03060ce050104c070104a01010281044024e80c040e04011d106109d008380c743100a74060e104099a00f50800000d9a00f0017a87f0178003c401e41f805e202f20ba010d0781266027100c343d8e1980dc416838cc01230b20266008600c8c3c01210061815c0d080d8015600c102818740455802f0058204e00381804800a543cc155602bc0370084800e542c8023233200a2044c02588133c01c803190c900d00d2601ac40d9e00d40172003d86787130016202d4026b00bd85700930116206d60da0ab10271003b80a3c2300dc402ee038f06b006402a005c00b20248120c057004fa028b8880341802c00df40717008f8a70158004101a2a0117018f8a6003580c101e2a031710a086b0262803340a0c21014d606c5016681c1841812181081a181000000430135c09b204fb0285004646f80a180dae10d90277013c40df6070a018c91e004c80b6409d006ee03788bd014c802e00dd000ee00788040c6e00ae005dc02f1007b013e41206010b009011b0243823d80df20b03018580c806d01a1c09ce0cf2057b099003b802e00dce0ef21300877015c0335401da00f216e0a770046802d81daa02ed01790043c0a26458111a02b6007800c3c0e262d4151a009c0178074014e0034001b81cc05a002dc0a400ef027c851027180bbc0df21c00dc60bc098804e20073004744701b100dc408e6018e88d005b8136c15cc0ce811802b7086d83ba001e422c08f802db0179033e445019f01df212408ce0a020ce00e408e026701720460078004282280bc006141100a5608c0a2c01260395862038b00c98208000094004ac2f8033c01d80328019589e0167883b00a4c1f449d804f6039307c037b004a02d803540650168096e02d5008e804884c81adc063a09220f00b22029200498024e25c18960510039200c98064e2d81c9604fe03880044402562d400f406fe018880cac4a009e809a404e40e606d20372003e03900be0024e132a0e204ef008500c9c2a5424000ec008602580037409c206ef007e80c281a42072a29e0876014301ac0099802dd037080bf40a1e051a0790804a0b7029d80d98070f038d0048806503341a0803220980f040286004383584aa00988070c018708a004f852a00d8800e10085814800a503a408c0029f03540031011c200fc027e80c2c0e4011282900660016202b8401e602fc037e80ca0738133801c802f30cc06ce006a8036405c821405aa02d9088006904608690279842053481bcc2606184249e0c96004d013802a06280000893c1d2c029a005f81b800e0637c1c9e08bf0bc0abf0075814083e8038005d607020f808e0009205b057000c902d0040c025416001a803030195077016a014842b01c841a80170013c05200e8085c014f003a81a2c07201660a5c0175014043e2c24822020b160a20069025380338120201211600269035380b382e02011d01908049877811dc3202031d019308e033b813a002501b421d00120019406c01740146c06401ac0e360a809d204f0027a8045844043a40de006f5018b087006a80ba423011d4017202d50ca1075015c844013a802fc2180afc19b004f5027e8040c0a2630818940ed8037a81bf4060607131820e4a066c0400000094025b03b60023027c052806b6025f00c6002522f8010404b8035f00ca44e80a080d70012c0f826c30669013c4065826c59861ed20378814684d0530c15a4071a0f200be0361804ac3c00af8065615c015c0d8415c0d4655c00bc09660135c020a050b028e0f40c5700af0299806d7027b00c140e16071c00919330366013580dec092300948b2036b02c8c06521c409b00c021b004e5028d06f016c01b9409fe071a008e8ae005e0039401d010ff018e8ad015e00b9405d002ff11800b6007304b023f00ad805cc04fe02838147465019f809a206fe038381c740258324013812a90368803c00222032c190029c0a54823c00622052114e06a9057801c8433011c012819c0120048c110146812461040212071a05918601f218d2b4589224830db78447812b00088)
                 else
                   0x1ab01f802501e811441128010d099189c082882a5009f6030d0a918bb012881bec0e461e8094c0e00d4c0dc01bc0d805bc0d409f601080a80095037d80c203980a5401f6148199808fb008c071076602bec123001291200b18019484f009202e00388027c0154032411a0271014f80aa801b804ea02800042c7600b7001c206ea007601c000616010f1d62684047080bb0061e22919080ae10096069364200cb02407210023005220ce0284006500c600e44052b14c04bd006480b280218072b14a06bd016480c30024021018a009200860e50059004200380043c20881c00962010c018788000024700358803e8061827c01b808fa008a0149c4f0022805b80afa018a01c9c5e801f40112088a0f8087d104482a2801da26c24bc0a7d194480bb44d08978311200c40096099072f00238058800f101960b8014700bc402381dc06380d809f801050aa0453037e00c143a0414c01be14c04a6049e016f872034f004582880184013c00ee018b09004308227805dc1bc14c20a9e006e0148c47023700a1c07230da0adc027d01c3836032d801f206fa029388b075b00be40228011f03938aa007180c50123e1a4254200ab006800b8c2e3e2a0092438a101558130405a02f1f18e06920e5081b0401dc311f0092004a87300a84017008ee0077824900654314015002b8057700bbc1648052618800a7015401c983180a9c11001d80a5410404ec04f9009301ca840000087c80c982f823e4020e1782df203070ba00cf0c7c85c025e80b3c2d81af401f001250f402f8027c81480064a2640df207200b000e20093057017101400124c1d80e000523059307500748145c0e461d0097004be0174803d40e2e2cc217010be017a8344c4900ae0057c00da0789804605880b6801e80500048c090017a01c000a240b1811e04ce0268004000e24051815c06ce086800c000e3023411a00b015a00ac011804f4094028c037a049028500458240129c0e1403160ce06a704c00a704a045002388229c016421034a00671095002a9c116428c38a038a005590620128072802080a8001be100000028841be04e90fe02a2196f81ba43f001c8012618df0fa027201498036801fc010517802da047f00c143d8032c15fc16805960509028f879038481c7c2c002dc01c2050f008f897015b80b840e1e031f12c0470007505503380135c11d41d00dae0aea0a60cd10620ed1060012305e0521019184e0078003f40e42052411a02f0017e81c903600248023e01280d60292068780c7c0650052915400dc0f8781ca43480b7002140b0f0d0030a008a047018a026006f013e02280b7821f0132a0c802f80084054a8318031001a003080395082016200b4020800028603f0083844302f00c1c06181740a0201110b600c1038080c443d00b041c802501c011cc052804ea0ee10730375014343b009cc09fc070d0ea06fe068045f0078853032f8018009e002f1124026000588135c0de0244056206d70982070066b854102783b5c19de00f303820348c024e3381dde04f2017983c8c064e2b40de400f609812bd017b00428358021c016814bd006980c285501214110e0488015a01af405a604f3008f909034282a1c0d1004dc037980c7c6401b7001ce011d0090887017380c740642198264e094464e09009c404f50793863005a81b880dea188013802b5026700470024c284053806ce0073804100a1c091c009100c9880000006700b9c01ec03040d8705c7006443fc059c02f61a87064704f01220161c1740d1000910061803a002020509008c0fc014880b0c05d00301038480c606d812b009aa051d0f406ac036a81c743c8141c0a1016001f00707088407700540133009c602f801840049c6b00aa0219800e0037180c9c5a80b3041c015001080c851270073014203a14095801111240c4f0356003a006222441c9e00990174070014c80488278144812441380e240b2209a048b006a014903601a2c05a80724009388b0053003b8064e012c11408a6017700cb03482a9801a605090d0006e004580b4c0e12011d14e026e014580c7433003681280b68025611002000120029380cac4181280060003200393882024f81a80098c00fb00858a1084f81b1811f6030b100000053e00da057d804304f8236806181782db404f2097c87d0c6d01bc829f21f035f2010a0b61cf9018505a017c839003d0026c2b009e8053600c8007e804285a80b2009e608fd0185014985a01bcc15fa07260e604fc0094052005f01bf05248032812202be006c0ac903801190012a02d8039208f033200250052a1b805280b4017804e70980490015e013100dce22c0d2006c4008c86a048c829025e8044016321a00d7a0910008b0146043802f416200316038c086015e803902280b9012003441180b4411002b81080ab810000063f813642f839fc0db2051e0fc011a038f05d018d03c098883a0079013e82a22052713200d2007180bc80df4071103938d8002f8031405a402e3007d0b7042f80b1411f41d814be04a9057d0750354834005a0140c020e010c1260086015a01c0c060e090c16402861b860145038831387e1807140e00e4e005d80410024023c057600ee01820043812402b800da02ee018702c8046809b4160139815802b021cc128055800e501730690172813bc2401bbc0a0a11c25920705008881470430532401d604f7018881c70528432401bc02eb0078843dc01f6310059202de0178823dc05f628c01ac0af7027e862004d00b580dfa1840114029a025f8601bb60b8ac4d8c1fff0bfd83bb410f60088
               else
                 if i < 16 then
                   0x72107e00ae008f85e0157002c0063e1f411600f0156000d1009507b024d00b4419fa032a134069a077e85900898380235812dc06261dc0cd604b6035b876062901ad82a8394808e81500ce80cc01aa0c805aa0c402300bc06300b80a120b409b00709009386c0062843600a4c032711602c5046c013680e4c22815b006da09204dc0270847005501b7021c2198055402e1028306503830240088822026b00c442081b58100000047013442f80a380da20d040fc04da027b83c103e81b680dee01210f804df007701444064226c0dbe08ee038887a006f8dbb80222051a1320482005f00b7c7ddc0311088d0d8034100af806341dc016a01250ac0468015a813a8064a2540cd004b90375013f84a01ae40dfc14c017204c80282072015c81b200e08012912204d0029200ca43801b4009b812fe039208f036e053f802361b8019e06fe018d86d016782c029282b0075044942500ba80a2003250d2071005004e104c06e104a00ca0081844016500c0c024e012810604b6006b0136001b800fb049380ca071042d805ac06d8016e00bec021c0b271c202b601870048830000007280c882f80b941f004941e80364023603250f804ce016c80c6c3d81b381d003381c84adc059c04f90f000ae0a5b813940df225c08a402ae035b81b9402462d834a40469025900c8c4a871480cd206b20e8025200730530173013e829013cc0df404ff028c891025701bcc0dfe0719120008e035704f01470043c0a381b8015404c00187814640e38052a19a02aa0360013440e32072a15806d1028d84b038d82a02778046c248125c0dde031b0291888034b8145c0a42072300938a700320128401ba0717039080c9c63009900d4202dd0ca011504800d1018a843024102344210420815a2104050404ef0800000dde0fc01de010d029207e006b80bbc061a112413a02d7027180c903e01b8c1d814b01d01cb01c803b01c0037805d8010a0ee02de018505602898350889834005200c4c2980200054804aa0093092014001aa8064c1c409d804f3028d06e026701bb00de6071a11a00ac005f01b3809f000fd00938cc0156032dc057c04eb037c00bf40a0603272160eb7037581c0c35003b0148036c09c602ec0d002db03718046033813e4022603180cc00ec037c81410062621405d80503038204c5802482900e0601080a8b00c904180414061007160c403050085004483080c284224011d0c0000012e00b0026d89448123a2fc052e02b0036d85c744f06474024a174021603250b800ce007f00c2c1a1826c059c02fe078607a00608044c2c80b04062616002540d406540d2b0a800d00f95814b039802ac05a0051c059581cb05900aac021a071c0e2030d028a804703801c54063813c095000b509c06a8015a813743681b740226130091a0313096068d027804a0378004042482404022a120011e00a10b8080c544380a3c05422f010cc0467026d8c404328199c095406db0c806aa02598037431802a80d6604c0016e882045501b0002401841554011c01900600001285048e004a03f88a1401e00b1c019409e003f83a14098e02f0007f0bd013f81b1c11fc1f015fc0ec093004c70b40698005b81b1c09c204ed17202b7037081bb4020a260015804fe01828770156043f82b00bf81a8144c1981c4c1904b3818853381801b3817811c809f013820e406f809a0872023c002cc023823014e4067801598042006382ac1a040308008d06a003f83c0812341a404fe171a0090868007a06468064219c05e80980112094051200bb0066003d8021e290057602cc0073823d80206030f028a8e3017382bd8060607151040510008a841008781c40122a18000003d4121e0b150fe0095017a82c3c3f00a541e813d81e01bd81d813e80a2e1640df4050d038b814904c003c00e1a07240094097047801410021a032812c0af0038200c343a814280a4615009fc110a028901c8c498031001b406fe0185044480246348058804cc046d003c801fa031201918f1036602b6801e008f2027c00bf40a4a3c018a202f0057901be00e4a2bc1ca200840259013c802140115098b8ee014201ac80de4030a048a8545c66812d809b200f1008482c54222e01291d806b6096101b6405e20909018b814680a48032925604ae0a6102c240e34072415406ae03610046834802540a32031a0d00295027e81c643381bf413003d8128126c05ec0d020c8069b007a87c08024420c11ea0b0201910620b7a8210c7a82000000bd00778147c3f80af401dc02ef088f89e026e00bb8021e031f13a06dc018785c0071014202d8037811c407080f402de0571014143c811bc09c000f5038289803378029409a406e0047a8b701528f298016612c5036902bd40a06011122c04930159853140e06031116a06930362813c03a01bc0021614c01a8030b02870145402422c805a8050903870445442422c40e12010e018a80464023625211a004690255812f409c80500028100c380632031b25e0669035581af40dc8070003810ce024e804342601a74061a12c01860a8058604e70920062087383430340218805ce0f0c0ce0a6204c051d048007d028981c7431809f401f41113008b082017d004040626031610204ac01808401b1d8b9ec4e0a1fe90c80047a811f00088
                 else
                   0x4b8026f85f062a912e021be1f81caa78b8016f87d095a892e02e052d40a3416c0d6a04cf088d07a022d01b3c12341e420b40b1a0295078012d044a82b80ca81b012a01a01aa019803341880b34180035c0a2813405ae04ec038a0047c4601bb0063e12c01ae04e209402d70371003fc3480bfc14013b4264811801b006ed1192065016c03c9022004701180c7011003c8022810405e40508018a0600000086038405f0443003180a161f8150c00a0016301c2c4e80a801e002e01c822e01c02ae01b814901b01c901a80490024c150064803260a604ed0092852027201bb4064a1c40dc80c009ac0bc0dac0b8099e010609806cf01830346c35802c01e3612805600104092009e0182048014f02700610041c2280b08060e11001da00fb08402ed017d8044830813d8062405150c00000dec07150be047f028485d033f81c242e012f00a101680d780708008a879018a838007b014402b80bd80a1a07100ec070d028d055038d0340280804ac298031401ae1b01028e00cac5900b1405ae1d01038e0910180830025682f035682e003380434268219c061a13014ce04c509604bb08628039c3501aec118a02e70291089023982b1409e0072200940a8083981bc0125019c04e60b2808c00ee04602ee00850420185014582080274020207160c0000113a03010be0a9d027d804100a3e27835f60304008b81c7c02582f469f604fc067e80c5c06582f015f606fc077e87b006a837004c0130005aa1d8053004b10360013d84a81ac421ec150016202f60a608b1007e013fc0a4a248094c0ab1017e01bfc0e4a2c40d4c01210692870028d80c841e4a1bc0e360b802360b409ba091b09800a7036e82c6c3580a9c15014481484448140032c01de00f80189087016580bbc05f00104008a0a6008080c10122819406020b1408800d2147104301691438821093880a481040e480800000434265017c1914090d0a9407e074505c340e501f40980190d0b806c007600ea007c85a017500be42c8027025ea158113814f50aa0a9c037a8540042033044204b0001c61c8150814c001718710360030027d0140026803900df40700028f08c0172003fc0e3c1ac098602ff099206a03618549024812f40e481200d7a09c01f809805f8094025409008d8032a086066c02708420370821006d803e020000016d823e002561fc15f0032b0bc052a07a072a07804ff07404be087f859035f023fc0a541e015fe072a0ae04cd06806cd007a853017a8320657804742803abc063a13c18a80b41ca800e0099206c0629802ac05c015241160e53015584490350033c01ca04e90192089016780b940dd21a0193600e80082867074d80ba0060a19801e409405e40108028a864006c0038825f20308038a8045c024c052820602d80171003a8e9f20317019301ca07104ae001d002ea697c8810048052e005d05af9027f0a00000078044801ae015f206fe17e0278054805e008c83d0041824642e0220c092017190f60a830348064643d0141802221640e0c03110b000bd06e049b015e8035802162580d3604cb016b003e012162d40d9602f80585874007c833017c80404290120c097409010e20683005601ae81602240055800ba0089814584780ae8062607160dc00fe05a00fc047f04c024780bf015fc1ac0d1e0a801de01010088869026300bbc0602010d01888a80363003e8061a19c017802fa0089066015e003a80624011c10a04a00175004080638052a148047c035000c080e5420c0cf808809ec0502008f061027a01bd80e04031e100000016606f4008107f0459803dc0604051013c0ab3017b81c403e803c01e00bc01d811b80a3e1600cdc00f7088f877017b80c7c2b01298022605180ea0097005281a98062607181680297024c82294014c24c0d320aa50153012ec0988050a02870f2003281aec0d88070a03870b10132804282800c2817812fc02461380d7e032309a051b0580cbe027f81c6c3583af80dfe12809b20a4193c06d9090009d074f047014e8034c0a3e19805a6111f08a00cc008a80c7c3200b300a2403150c6071204400b404202b402908401512096343ffa19960a4f839c00dd20088
         else
           if i < 23 then
             if i < 20 then
               if i < 18 then
                 0x1a9c019e011e0fe02cf006f80c783f00b7c01ec17411ec0f015ec0ec02420e8022603210b203130995058007f054a82b8035411fc072a0ec02d5057f004a83a8046c06541500230031b0a60318028c852005d81c640a361c4012c02bb038d870014b02f0051004082680a88060413018ae0a41cae00b009004ae01580033c3381ab8059e04de0cc06de04a00dc0282044016e01c1021813581101b5810800003503f04350120c01f81f814d40683005100bf00a202f4414407100b832a20271014743d862880dc4071d0f401120090059018900c802c014081b81c081b0330802181543d8404dc0186074056101b70021c1cc093e030e0a4069f062010d05c030d05a04830540683052009a0500089014d047014482609870250067004182a1c190059c04df007304bcc060c070e18606df0173053cc0a142080de6070a08200008e404990be0672034c80394024e27811ca03270ba16e507818e5009205b067000c902d03b8002041640604011a0b00505018d0570382814202b002bc09dc07080ea04a701578035009d006ee16806a7016a01ba0398143c1881c3c180120c0a1613c00d20683027a0442c47009a421e801020185804b0568137405e80902008200cb056012d80dba0b0201820046c5581ad8063612801e00a009de02f008e04ec03778140802402180dd800ef038100c804280bbc12004841180398064210805cc0116082009d048b040000029d058b05f024a8128c2f042540d46174091002950b80688005d85b015d813040202051400908ba005801b04098c0301038a0047c06423e4056006c6018f878006d834042a8130009a208db0780804885a01b000da20adb007d00c88598027005f401120e40c56014e00c483883958019c01280e002ce019404f005a02e015a02d004402701440260060004202280b000610110096c01050290062035b03300060a07201021ec0028c0400000ac0038c05f0264814ac2f01b240994072b0fa06ca007705c003400bb82d809a01d003080a3e16008d602c2028b0145c0e3e2dc20d60716038b8047c024a2d804d6031f0192875006d033016d013a809d81c8092e06ea0376071084b813f42800a5c01e406fd0de0495006500bc83701a54119400fa0da0aca026580be83601b2c158036c1a0e12805b60f07028e869004d81c742400a6c13814b0130037c0e5811405be051f088071f04604d904206d90270003c00a002000001b8005e007000fe011307804ba0070803e4122626c0d7402e1047c82c4c02322e801400af9018c8790150038028e037027b804540e381d801401af7018a804704a80a8039ee031c0e802f706604560055802d43906958115602b50078803f001fc01011e21c56055580bc411f802fe01808d0012b02bf027802a81700aa8099201110da06c90275813f806222300dd606fe0960cc30540ec3007104901710280056813bc2380ab40dde0d130cc00f30789845026e00bcc2201b70022010c122008801ac05080b88061023e00b580e102f101000000cf831100be01190760319074011a070031a06e051f06a071f068050006207000293050005d0039401d0072611e02ba0172823a03702ba025ee13409cc38f709810e60e7b84b017300bdc25033f81303bf8128127c016800e00c6009e034f812a4056802e0027a8048c7100a78215200d0037a8248c5080aa411a00ce2007b02c8c50000056803b8801ca02f613e00c1017285e016083d0061803d40a4e1f0118602f5039387b056183a06610380761037006a836016a835003c00378023a05231280878004e00b78063a07231660a78014e0027c390227c1885a7c097c04e9028f8900c4f80284357c06e9038f8af01508d2f82702af816803f40a1013005fa070809612f605400f4117b004543480bd01dec0315008e088018e027004c02500440122805301900510068a024906303490220075821017582013d388a64387016d40883029840c7e0088
               else
                 if i < 19 then
                   0x716805c802f60fe025a07c0127078032707604c807406c807200b20064813f00a34260116402c9027201bf00e342dc156406e400928760192835025d002f82a01ae8057c0cc6028e0930239002e81d8c071c1241072015d0039038809c805c81400a3e0b40e3e052909811290560494025201340020a03291540694035201b4019c40305152049b0771048034d8127423801f8213a11810fc029d08a0a7e04805080400000e1001280be0cfd028280ca03f03bf40e0a010d0fa030d07800dd07402dd07200ea07004e10175004103b8029c0dc203040ec08a70057855055380abc2a003001900b00024414406440c009f6051309e06fb038984e008082d066c024040a1a1b01db00b01088686b018682a00920290192028062c81278098419c1cb2069e025081b0801f82980d4202fc0294865004d01ca42200a6809ec10c0dec0116008b8148841003f8062c03170891081006900bf80a1c092210000005a40509038702c884f81c241f003e81e002cc05f4052b0f602b30273004440e5626824d806e6018887911360142c2c039b00e1615c09460d40d460d00a3c0cc223c0c8063c0c402240b806240b409ce0a00dce00f508e02f504c00e1028d0450170804240226071a00908a4018480c4c064218c0174011d08402ba018e84100828200000305008305f007a80c182f002c001e402f5009609d0158023c806581f001d00af2028787b0174003b80e1e1e805dc0e401c0011200908780170003940624092112e006c004600b94164225804d8088c02480136009e405021aa0a8c084801b6001e206f20381004347a00a40093200d8017881414061a34c0d3200d0016c01c14023a2c805a0010d018e871062c03430061a05261200e58078601c9837814040a5413408fa1b010d9506c083e803d86a021d2a116027d005580bd801fa0b0101950ca015580bf42481164098c12034b206c602818670e2c81c0c0a4019804b212bb03900048c42852ec1a1e03230c810bb027903c3c31822ec0de41082d76050808218bb0384040000010807e030807c0105028405c0182844202d803f4121016805fa17080b22f08070310806e00bd06a02bd06800cc06602cc06400fe06202fe060051205c0712028c84d038c8149426002e80e4a12c057400e80940460017401420348198009a00708029608803680138801fe052303960a7026781b8805fe072310c06cf04a052b046072b04400a6040000054c0fc01c60f405c60f001f00e8197402f80b20eba026b804643c01b5c063215c095600e90278074035580ba40de01cc08b0007c025781454488696010f806af038a8900e2c029f0278096017002bc09ce05060da00a4045781b9c01de070615804780250022902d5e00e701778cb033c01a80154818af01738aa027b804182481bdc01f60906028b0046c540033401e002fb058301c58063631c093020cd1078003e44301a60098c32cd197800be40a0401241ca10c60c668bbc00e04051b01920c401630c3c00a26071b10611130095042027d034380626032a10204f6037d07c3830000087b003f0161c1fc09be02f6017e07e036f83d009283c007000c942d80b801d013fc0a1005240f204c4037f81c200228072417006c4018a057006f803802b00b7c05c0011b0ea031b06800b9028d053015c81c6829013dc024414421ee03220a002f70084804503780c24122813802000b1409a0300008e04c005180c70258120005461280d0004d60279069036b01bc801f0052a11002f8039504700800250180024007182101718048820000028f80c882f803e40a1e071f0fc08f9038780450023e27415f20314008f00c7c4e00c781d81250015200b80ee0694015480ae03b04b382642154459c15210a80489076701c843981a24190133016001ec0d9812c04f601270940327052011304e006b0489804a033009ac0148010d058980ca05280a90061a11025b200ec08614d90176013b80a102080db206ee03840610253820142888a243cd0162008e682a7c0a6e0088
                 else
                   0x99e0fc0d9e04f40bc0091037a05d04488140802541f0152204e9027a01c0812542ec0dd206f4059507a027e837007c81bf42b00be40a481540e480d009c20cc0dc200fc0a402fc06204d306006d305e131f0580081027c88c7c3580a04013e06f9078f88a00388227c24821c4153e12014e209c09ae011608c06d7018b04500848240184823024d014942101a680e4a10402560800000cac1f813601e01b601d804a41b00270065215405380d00a280cc0e280c8018400d90a0045c016100b64024c23c34b8032609c1c5c007d81458368097009dc02fb038b08c037702b0055003a025022a811d01242d540ae809830680c55012f42a0c010910e06bd026f81c1806120d2614c06df008883c983280374062211005ba08c01820800000b041f804741e81454063a1700e2a0ec017400cb0ae02ba0165813e4022025809c61af901880750371873e42a002a809ec08f90e602aa037b02be439012d025a41440d6822d20a00ed205e12c105c14c105a06c10580070056027005400d40087849016a00c3c240047013811e402240515018e086033c802040624071510a02810262813303201b140d98050c0c6070c044052b0400000222072b0be031107c00ca07802ca026c8a49c3d803040db22b270f402c10d938590271003fc3a4e1e0019810e2007f023fc1a3803271ae02cc017100bf815fe1f1c16c04f0058e05508780340077823c02980bbc15e014801aa0c411aa05180a00ad5008401c603780c201704b64168536402361300db2031b09600c005202c009910480a91027023c012f40e441980cf010bd08a02bd04804ff04606ff04404e7028b0410373833d40e2c1800003bd4022c17c019604ef048b004604f00b2c21de1716018c09d0052023bc322c1f005480aef029387b027281c9c2d01b941c813b41b01bb41a813cc1a0029c0de614c054e052a0a400a2008401ca83880a88257c03080e014be05e10be027a004500258238057c06f4048a00cb0468137416281300dba132409623240540f2405200be008e848015f00c74238023c130223c09f201070ca0a8f037c8241c0210011d1481707018402474318316c01d21907058e81498510396c05d20517009081c980a5430401520717049081ca840000015482c8402541fc06540f802560f401ba032b0b802dd07605140720714070126206e2262026c856073101b6402321d4063205290a80729066012005400b7006f80c803480adc05be120024609c124609816460940a2408c01a0071208400980168004a430831680530011e009180ca450000072d00330019a031e01918bf016600b342f014200a18131c0f800860061003880e10070c0a8e0db014300b0809a802e2007781c706d0435005de00fc0f200d2016a023f00a4a26005a40afc03928770251035004e01a882a00a70023614c06360c809900c421900cf2028c870016403bc80e321bc02320b806320b4095c0b00d5c0503028686b005701c0c0e1a1a8055c0509008c86903848044406321a00622011a08e04be018d046035f0250237003bc09e219020dc00c4017781bc441809b8118800ec0c40ac4026c00bb030803480db000ed0c000000de048f0169003a805da04fd1be086f08478032005d406fd17c0a6f0147812b0059027408fe10ac009487c033f80ab001a400da0281024a46d80b4805b40702028d02ca45d01c681c814381c003f40e1c15c05fa0d81a580d43e580d0016a0b2c0a612a6015a8520a53031035303002528029809dc1bc0d4a02a6006581bb84700b2c01b613411b60b015b6052509600e5039284a017282900458128001d81a0051606a00176004904380c9013004300a2e1140618071708800d5044045a016a81460308696801c800f6038c080131b087f83a8a17d208a7836ec0e0a0088
             else
               if i < 21 then
                 0xa3a0f40e3a0f009bc0ec01b806de008287a046e00c142c82b7001f60d030f004a3017d87c0c0a1825c0d460cfe058184430024e2d81dfc030c01938750070034004100b802980a080a1e14801ee070f0a208f70600af705e0cb805c00b6075c04d015b02c00588047c2500ac4063e1240178011d08e08bc008c80c74023e21815780919108f804984282c644a3e03260c80509008e0149c318125c09f01109008800c70224e308212e06f8028100c24062003271820297007681c0830000025900bb4024e1fc0d6404b30193804ac4f01acc065617401d001090b602e8018485a0251038035103702910350391034005d802f80984012212608bb015f01b080644248157604fa0a206fa06000a905e02a9026004e08600342c2680b001e16130098a00f909606c5047c84a057c814081a101a40960070207840680358034a023803841e5011805c209408bc04df0881a5e023e01b7c0a0020c38bc067c006f81c00410097805be10418ba08000039741f811bc1f041bc1e809bc1e013c01d81bc01d013fc1c81bfc1c0038c1b802a409c402e3008a896015481b88062a1d401c40d005c40cc01ea04f70a002f5037b84f004282d014282c02618034025802c00d8602d00d402b005205280440728042000020c05070b60306038385a026a837086a836016a835008303400570241829822b825620b060e40aae0a588034038812540d6208d00e006950b68003d8378128431a012d9017b08e0350853642681b64021413006140521096072105404c404e06c4008e846018e8250091822022e80c8c024a18434ba032508000038ba0fc04ba05210bc00e4039085d017203c028583b024c012780e161e801260698034f079044983805498033c2b80b3c1b003cc024a15005e603250a600e306202e30600cfd05c0efd05a0cfd0580efd05600b904e0072045c814840a4421804e40ab9039081c88428129c1201a9c11804901100c9010800025a83f035a803342f00b341e803881b80b881b0039c01fe15405ce02ff0a800fe06402fe06200f1009304f017881460064c1b80e300b4019a0b0059a0ac096c0a80d6c0a401240981124291708a0a92158b844038b823007e022017e021000009807e02980074004883f0036405d00322009289d02500131405b20513008c00c946e01a80018806c5027a81c4c063036c058806f50b4051507200df007c81c543c00b7c05f215c023e0d8063e0d4099a0c80d9a0c402180b009ee030c009286b0269813bc0dee032511410d3007081bbc020c22405a602e10183004284401338061411c0d9c09809a80940da800e108800ae096b82384022020c055c14d7057080c404101b5c10849c410000113883f073881294094c00f813c10a5035300be00a4a274054a3ca6028481c944e0125c0e1216c0d2e0e80a300e408f007180b006780669814403b83b4c0e2015801c800f30a802e4047985305798141c2901c1c0a521440e520c018b80cfc027f06e072e03bf00dfc1b401cc0b0197a02e6027b06b075e81bd8250049c1404b44064e11c45a2012c08c0ed1028300cb03281c18023411001a00110018d06301680140c062005181041103038c04101818200f5d865082c4a124d074382e300c460088
               else
                 if i < 22 then
                   0x8ff07e04b3057f8142402382780d660709018e07d008103c018103b028303803830370083036006d81374120c130c12a02db036e82c182a1825036180ccb2180c809fc5b0c0a20490037f013fc1618240212000d3007f01bfc4780a4005a602fe0dc0c6005a0e600580088005c84b044400ae40a240d171140a88038903c5c348045c0a3c120122e071e08e0b1704c052204a0722048011804600c0018c04201600138420832fc0dc201260c00001d7e00fc008100c984f80bf001fa03020fc02fd07a0527078072707600fe06e02fe0087814883b00c3c0e441540202050a0a603010385014983901398021407260e200990373013d80614240053206f6007f06f0277023f82701bb815fc134094a0b00d4a3ca609600a5068b04a01528f29819ac0f161121ed6028d848056b0446c2380c6c13013c81081bc810000008403f018403e024f83a034f839008d038018d03700880360188035004b8040c0a301d0052e0cf6007c00c0c0e302cc1dec02f80a400e806200c801740500164004782781180063c012b0dc1a60019584d0e30002c42600980056212c01ea09c05ea09808d20940cd209001540840554051f0800000e3e0fc09fc0f80dfc0f408e40ec08da1072026c07a0336809c821b01e405b00e001f80d405f80d008e6008a0a210730145003a438009cc11d213c15d2011509c031505a04ad005f80340023a22c215a02bf046800c744500ab415a005210d200d40390848016a027009582604958250595824008c823005a003940632188056800e40172861007100b90024a1800000b88064a17c09580f4215801030b802ac018185b006a839016a83802418323c2b8420c1d1e15805060d402280d0020803140a604ab0182052005301aac01921c4054c00ab01648135801d02c0055606d6017406f028702d0387004a02600ca015802b41400ab413803180214114058c0cf90185064077c823028a822007201c54208133005c801030c0000018406cc018187f005380b082f00a9c09801740d800f009480ec0d4804f90b40095026a01be4023c26408fc0295036a00c784c019f81b804241b013d8061201130ea06f60189854007b033017b032028e831005881c742800ac417803c80a4412c05e40511039106a08888290188828005d025015d024008c823028980c642101c4c10800028783f038783e00810390481038058103702668360366804342a813d01a10030d008f894025401bd01e10031f12606a806400dd027c851016e81be40a4c1c0022e072609e00ec018b84e017602d0284029006c01c20240034005b011c05a0098096208c18be04ab0358862072f81aac0a0e05221020707039104000004c8008d04c983f8432025f2031a0a9309e016408be40e4c1f400e80ef90b80874064485b053a03a245190051600928ba156401c58064a1e42190010a0b008c801850570b640037001f21d8016818c8016e023e44a80ad0259e0af90e822cf0660ecf064052206204f8029081c8838013d00df01b210de0484037a004203a422380d08048601840143c06422b40d0c070f098011f05600e600890247c3500b9806240b1f0d201010288047048081c402302c04128317801bc01170c60e5e065f0030005bc03171440ebe01600410ffe86e1c2fba1362078482b8c0e000088
                 else
                   0x3c01e8137005e017001aa06dc0b602d5007a85a017a814102c81c1002161600208030b008f077018200c782b012b01a8318c0d5804d20294094073181b480e501cc25340bc453400d8026f014684703a6805b006de038d08d028e02c038e02b0274813d02481ba40de8012c0d000f40196047017a0261363024005ba33182180adcd98c04f20c41cc6026d81bc80a2e204058c06db038b86000000f107c02f107a051a072071a070010c06c0d0b018605507858340257004742981ab8123a14809b20b1d0a206d906004c3006c84f024581b0c05b21b8211600aa0076014944683188051602aa017601c94560398801c212c098002e109406c00267849036780420240242013801e0011604c90584014b053021e0051606c9029001cb052829e00192072000960840164813f0065818c0df8088000137c260417c0dbe23020bc1f0207a0b0207804cf06e10cf06c02cf0079855017983402648320364831007a014a02800bd00e5013c09420b80d420b409140a00d1409c0a3a0940e3a0900a560880e5608400004a41e8136406521700db201150b60315074050d072070d07004aa06806aa0660d1206000c3028703c483780b0c0e1c05240dc0462039204d0d310138c26071880dc604f7007c08b013101bdc05f01a8016c09c116c052a02958660b5b0148c0e54072b10a18b6007b81c8c3200bdc024610c09a4032308406d2028d041038d0048c20000019183f008a83c025680c540a341ec0d5a071a0b40c610091058073080c882b801dc023e14c24e40277018f8721139002f028839c8057814009840bc21840b805840b401f209805f209402280900628012b086032b04400ce0078041016700bc009f218000043e40a4217c01d802f9008001c844f0038011d82100009089d017002bb04a00032113800c107402c10292059027b01c902c01bd8024815c014803240ac02a4008d055027b00c682a01bd8198048817013601244134011406d8028202c884600a28018407040d602c2027004a004481b802480a2414002d41380ad4130129c120429c0a1410c054e070a0840000a3601250b40461038d80c943c86984021c16038c2030e0ae0261027f856087f835047f834025002bfc023a1cc0d40031d0a40076060087605e0a76028504e088502d0254013f806141b00d5004c1087f06b086080bf825023041482b040a521200e5209c09dc011308a06ee01898440046821014682000004aa07c06aa07a012b0720c9c0195858074e003ac2b80bac1b0043c0a2201260e6030f038880c98390132c148432c1400b2c13803ac1300bac1284ac4019a110456202cd0860eb1044011e04200ff018f0400d00054a825340e7305a501b9406480088
           else
             if i < 26 then
               if i < 24 then
                 0x17e00f5009207e015f823d406481f415ea0f009da01110b610ed018885a0176839026a837036a8042c2b00c2c1a8143402321500e1a03190a6010f062030f028f850038f82f026a813cc2701b540de613401aa052809808d5039404b056a82a005e023015e02200000d707c02d707a00c907802c907604f006e10f002890046c3b00bc00e24031b0ea049b066008e034d813a43902238015606e90e20a8e0155814843801c8417834641503c6414804841400c8413803201300b200a4c11425f6072608800bf117d843015f803981df618805cc0129082032904000001840f405840f018c80ec1cc80e808ca0d820ca009e0aa0265014f054003d033043d013cc29029e80de614409920bc0d920b80a540ac019c072a09402ce05200e304e02e304c050a046070a04400fe04208fe04000001740afe0be08ba07c0aba07a00d307802d307604f407406f400888590240824441a48052a130068102720043816220f2403950d7037200c382b0047c1a01404063e14c22020c806020c409e80b40de80b002200a009640910028c867035905c400e321983220052108a072104800ad0090041045680c8020000055683f008603e048603d023202c30022a1f034c809150b61c64058a85a013203902560370356013c82b01bc81a802141a00a141984c6419054641881c64180a328160ab280a0412c0d941102094030205200e804a08e8008b044057400454062c18c062a088013a084053a00f308000005e60fc09580e00d5804d20ae06d20095856006900cac2a823481a02b4819802e419022e41882ae4024414001e8032209e02f4009084e026c8146806421b40db200ff038d06c017f8045c2581414062e01200d404fd088280c8034843f4120a12005fa0b0508e00019800f001180ec00b6028c07400790700279027d857037d836007a034017a033007383002410034405ce1bc0d0402d109c00b3136b04c01598032c59ac1ac094808cb0a6b06a035202b2c0dac0500112070005000c604c02c604a00f10296044017881cb0218342c1083c2c10000008383e025100c1c2e81a880a0817001fc07040b602fe07400aa06c08aa0060003b809e2254155402c00177043c44a00bc419804ac1880cac18013e016813cc0df001040d806f3048204b007982c102500bcc148036c118236c025210815b60125019486101928200c120521423b20e07054281d1407a60088
               else
                 if i < 25 then
                   0x4883d044883c054883b02418130809d01d8210606c20374013f84a80a0c0dfc15001b000fa008c073016c00be806301c80208052009203040390048008082701808260280022038002102530330809921800001a981d8406c90fe00c2006785e01610833c2e8cb3c0a14170319e070a0b60480070068006e04b00090856035800c842a804481a00c4819812541901a541881468024e13c0e34032709c0114029084b018a01c84250131c1481b1c0204120060409c09c800ff08a04a9037200bfc3201aa411814901101c9010800009503f007980ca82f00bcc1e814041d012f40e02164217a0e0057a0dc099e0c80d9e0c401f00b405f00b009c8012109210e401908480172027027e826037e814102281c10120040c11002fc0606104117e08000002d4157e17c056a0f802160f406160f00a340ec0e340e809e20e40de20e009880dc0d8804f40ac0479037a055083c814a42a009e40e5214c01980b805980b40a000a40e000a00a3e09801da0506038f865017681c18220035002141000000b50061401280fe032807c04c60086058036300c302b804481900c480a3e1440e3e0c001160b405160b0015e09c094008af08c06a00557813703281b7009e4050c0c810f203860430179022000010307e030307c0488008205d034400c102e0142c1d0442c1c8330412161601d820b0b0ae00ff06a00fe017f854017f014480a4e1cc0982071203938720360814702881c7018004b01700cb016804a41600ca415814140a0e128220a070709204f1027e00c143401bc40df805130ce00a003898460150002f02280af0020201140c80301048a043058a0046021024600a3a012a0c20b18038e80ca830000004783f0147814700a541f80e38072a0ba00c807802c807604db07206db07004c206e06c206c011606a00fb018b054017d8330084830018482f02708147026843840e3813005c20ac01ec0a009c402f608e10e204c02e204a04c10678043036083bc0024018801ec0d020190061025b00bd81e041800001ad81f831981e83998191417018ca0e8a005e87b0732822f42d02af401fe16405fe050b0b0070b06e009b0083852003d80a6c060e1c410f604fd0a00a7b037e804a43780ca4170143016814280e18132a0d8070a0a9504b039502a009582901958280668004482303b40062411408ee04ae08606770357042006182101618200c85054cc25240fa2069c0211c09240088
                 else
                   0x8583b018583a027c838004001be42b822001b02a001a84b44188330c29a21401d8610d109e02d105c0125056032505400fb138e048017d8b470238044c2a381180626071c08a04a3008e84000006a3048e85f058e83e028d03d038d03c028b83b038b83a0082037027980c102b01254099806f30ea069508660540166004a82980484065414806420c4096c04d50a006b6036a84f027f82c037f82b007f82a00618031405fe1a4058602c500940680194027027d823037d8220070021017002000000e707c00a6017385d045303c05530038c2d80b8c09fc16809c006fe0284879005a01b8022121e0056809090ae0097007682c243b00a5c05da154023a0cc063a0c801ac09005ac08c015c088055c0840a0c08000013f80e0c011b0fe04f3037f00c6c3f01bcc0a1017436100f03a1001190b600be007f00c200632268057c08fe0284079004982bf822101e0112603080ae0a9300750560175035025c8043c2981ae4061e14802200b806200b425b60a471b60a039b60d0808e02db07840460091024007e80c8821823f4024810801e60afd019206101798145c20000067401c5c0a521fc1dd007290bc012907a007f019485c013f83b067d838077d837004a031014a0045c2800c5c178125801c601130da1096017180c4c3600a5815813e01501be014813c00a0811c0de0070408c051304412e303898411c718200001ce307e02e307c00e007608e0028f05a057001c782c802481b80a481b003201780b20170148c1601c8c15803cc1480bcc14003f01200bf011804681100c681080002628380362814402b81c401b004401a8138c06201500dc60cc00fc04b00a4027e024301ac03881a1818013c81781bc80a2213801e4071109a02f205800f005602f005404ca09738041c3481b2845ce03070d00ee704e012304c032304a00fd0095844017e80cac218145810000026c81c582f81b641f003640a52174094408d9039487c0851012a015b21ec054406a8028707a0387004542c80c54023216012320dc2e320d832320d409700d00d700cc02300b406300b001f409405f409018ce05180860e67038c0420b3c04b5020640bef047401b7c06e60088
             else
               if i < 28 then
                 if i < 27 then
                   0x12640a1e17c0d32070f0bc01240780d11019205b0f8883a05888390277014342881bb80e1a140025809c065809819f20901df205110860711044009c042029c0083840000030707e04ac07a06ac026305c036303b02760390376038028e036038e035008783302528036c061e1c80d4a3ca6016d8710289830028501c4c27831a80208070a0dc0e6a048204d058202c007d029047d0049824031a415f400fc009100c9853839a405f809220cc00ca059104504650240565023008f822028500c7c2081c2810000007083f017083e009503d019503c02638350363814a82a00448225414c0624032a0a4010705200a801838480154027000012807e032807c04d8008805b086c00c402d00b601c803ec021214c05f603090a404ed05e06ed05c011c05a031c05804690501a6904e1c690270046013481b80228025801c001230c80296047000c8c3182b8011000005483d0154812a802541f00d54032a0b600a7027d859015381bec2c004a41b00ca41a804481980c48023214806320c409540a4215404dd09002aa036e804843380c8413004741200c74118046010000025b00c602f812500d6c010c0fc0694018605d007c036017c035026082b036082a029102703910260091025024700c882201a381180408110240810803801604100000034005c017c05a00f801e60f405e60f018d004be0b40e68035f059029403703940360094035006280ca02a023141982b14190043c17802fc061e138057e00f509a02f5008484c018482b008882701888260272824037282300000ca07402ca07212dc07014dc06e06dc06c04c306206c306004ab05e06ab05c05220581321039104b0057802c42a421a8055e02b10390869006202604620250562024025a821035a8200944039cc19e00a4303e1816b805c00088
                 else
                   0x8e83b005d80c742d00aec1c813f41b01bf41a813c01681bc016003d81500bd8148048c12811b0064611034d808c38d808804d8084000043c1f01374121e1740dba050a058787c038503b005604c482d00ab04624011e0f20f12018f058067483607748147402581d40e3a032c0a8010d05a030d0580c9104a66910486e9100758044c3183a4405d600f20189804640a4c30805e4031903930610093020000010d028d80c983f80c340e361780a100ec0e100e80a3a0e40e3a0e00a2e0dc0e2e0d809e405030a006f2038184f02780270378026006502501650240287820000070f07e04de07406de028b059038b038008b037018b0360272014102a81b900e0801150e804ef018a8530377832025d013c42881ae80de205030e0110305e030305c0d2804c0f2804a04e504806e504600fd04202fd0289040000071207e0d0607c00c90783004443e82324062217015920ec024c0d4064c0d002140c80142030a0a202a1060049105e069105c04d6067804d004201b583de01b011080af00960a84008c84a018c8290272028027081b900a3619c0dc2071b08c00009f401180be06fa018c05e006b014102d00b5822081640608010a0b0030a06e00f106402f106204ed0580c6b03768348835839ac1e44128193a098cd3a094dd3a0901d3a0ca90860ea904404f504206f5040000092e00d6029487c034b80b580e521ec09f00e001c406f80ae02e206c05240681124066032406404c105c06c105a04d405206d40500d1a04a0f1a04800970071014783100a5c05c4071e0c200d204000005a40114029587f026400c500e561f8096804b803640142c4e81ad00d7004e4088589c037200c2c2d814180a4e1640e0c07270b000c30077057016180bb82b0124c1a81a4c1a0024c09a614c052606d3027c072037c031004182f01418042c02581b80616092c09a046b0b9604c0d35864b025871ac0a3812804d604e3038e0690371828029002708900260190025028302103830200ac1048f020700d64052e81f040a820088
               else
                 if i < 29 then
                   0xf7b03f057b03e0291835008c81c8c2a003a4063214c05d20c80a3c0c00e3c0bc0a460b00e460ac0a080900e08050d08600ef038684210778211277813f020000087e03f017e03e00438370443812cc01b2051b12c0a87085980b640e36132416a02b30a9205403920330653013c825ea011f11e0ea60379053d4063e238019a06f509a02cd008c04c048c02b008682c60250243414803382e1a05270d002ce026d06434224e21c0db4032708c04e904a06e90088844007480c4421823a40204108019c0ae90181061016701344200000368813a02f812fc0dd01780d7e0f401700f0092c02b80b60696025e85a035e83900958380495837059583602690140429843480e0214805a40c419c00c01dc00bc18de0b81cde0b401b2052509404ac016c81c943481ab014004141300c1412800027a03e007401bd02e80ba01e04a18022e16c450c0317029087a074301c842c804841c00c841b803d01a00bd019831b818839b818013c41601bc415800026383b036383a007e837017e836025f033940a3e1d00d7c66e5007901c7c499bb9405e41481dca0c401360bc11360b815360b402320ac06320a80a000a00e0009c01fc09805fc09400031b41f039b41e814101d81c101d013601b81b601b0334c1703b4c16813a41501ba414803a4140138405d211c0dc20980a220800001c441f804941e80c941e002e40204168057203020b200ad06802ad06604fc05e06fc05c04d805606d805404b105206b1050048604a108602848049432031b0050c070901928830736014542101c541080218097610000011b4110c06bb025e89f0d3682a18092406bd13c346d034905d0536802e401e61f0057202f30b600cc0279814703880b300de6071c0e00cf305e04eb077984e087582d017582c024982a0349829098b83a6c171e09a703ad016d805fc0088
                 else
                   0x8f027b85a014781bdc2c804081a00c08020c14c060c01080a40308062051e05c071e05a00bb05802bb05600a804202a80286840000110d07e030d07c0c71008e85d0738824742e02c741d8147c1d01c7c024616409f203230b006f906e00f906c02f906a04de05c10de05a02de058012605600db019304a016d8290073813e02100b9c0df010400033681f813081db4178011406c20ba088a0780a8a07600ea074008901750590444838054483702840340384033028d8310088804500e361c01222031409e0b1105c04800561080054028005204fa04c10fa04a04f7017d044037b823000010c06a030c068051105a0711008c04c018c02b006382a0163829007e026047e025057e024063802207380123c2081a3c01a210000023441f85b441f063441e814001e01c001d8145c1981c5c19003e00230134014000ed017c00c604600a8005da12c01820a0058209c01d409805d4094195e00d00861eaf0468042055782b4001d618405d6080000144c1f013700e2617421b80f005b80ec023c0e8063c0e4021a0d4061a0d002220c406220c0023a0bc063a0b8015e0a0055e09c09600940d6009000002201d022201c82a2009d41600dd40dc01d40d811d40d415d40d009b40cc098010da0a406c0016d0510249030034902f02538280353827027504c742101ba82a3a051f0c2071d038f840000011d07e031d07c04da076009d025801b683d00a740d6016402460c40a1603230a0070b05e04f305c06f3009584d019582c067b020081c036881570090e03390125804700088
       else
         if i < 43 then
           if i < 36 then
             if i < 33 then
               if i < 31 then
                 0x25d837085d836015d835008b025048b024058b023024d814302081a6c0e1810000002d01f822d01f02ad01e831c81d839c81d004b01580cb015014381401c380a5611c0e560980256094065609002240800000c481f803dc1e80bdc1e014781d81c78024e168124e0e4013c0b270b0029e06e00f806602f806404e504e06e504c000097c04fd0be06be087e85e007680bf4023a1f408e402ed018e87c0d3903b0e39033202d009c81d9016402440e006440dc02360d406360d001d200f409a00bf017480bd03600afc15803a01300ba012800027803c037803b007803a04780390578038028303303830320070030017002f008d82d026800c6c26012c80da012c0d640a80212012908e050304848142806522180e060b090385065024604a842204230714201200c6028c1a5080c803102a8410800026983d026201b4c2e01b101d814501d01c501c804501c024501b812b816281580d5c0d425100c845100c41d100c0093e04e809e109f037404e014f82d0077029006480bb82400b24138048c1280c8c12000006b03d016b03c008d83b018d83a028d037038d03600690350169004802a0147c064014c0a3a071f0a4071d06200c505802c50560cf404a0ef404800d604402d6042012004000001c803200be02e407c012b07004fc0195857037e0360062832016283109830300a8302f038302e028002b038002a07b70379818d209e30365810ec040a0088
               else
                 if i < 32 then
                   0x13dc1d81bdc1d0328c1c03a8c09b015c35b00d839b001270aa02d80193854096a82f1c6a82e0e6a82d016a82c063a0047c25039d001cc031f0d202e60500cc90440ec904200001b00fc11b000fc0bc0ad8017e05d068103b0f8103a058103902648320364831005182f015182e00538131c2580a9c0d8e12802220a00622012908e032904c01170480111018b843004700c442100a3810800007d03f094600be82f08a3009d61741d1804c0037587c036003b025b0390d5b0380e5b037015b003582b00b581a814141781c1417011d00a1c051a0d61a7403870446835071d0123412404e80b1a09000d604a00c8016b0440164004042180c0411012d0017a1000001ad0057a17c08ea0f40cea0f009e20d80de20d409ba0d021ba0cc05ba0c81a020c03e020bc1602011409c031405a0cfe0580efe05600f105400b60178849063980ad824039cc13803d41080bd410000026b03e086b03d016b03c028583b024d81c2c2d01a6c021616406160e002220d006220cc09ee0ac0dee0a802480940648090016608c056608800003581c80b581c004101980c10190131c1881b1c18011cc019c04ef0d21a73016701bbc023022038e6031808e027304c04e304806e304600009de050b0bc06ef038585d0090836019083500918320191831007982f0063823cc2700b1c15e6134023808801ac031c08202d604000009d00f80dd00f409fe0ec0dfe0e80a260e40e260e001b60d405b60d001ca0cc11ca0c82dca00ff00928710c7280bfc023a012401928b0025081370063a032411e06a1025f81b70022e2380d7e091709a0b1705804e705204e603738480373027067e822077e82108b483b4c171c090f039f015f4079a0088
                 else
                   0x507009405f088380ca02f00c1c1e8120c1d8420c1d00a0c1c81338023615c0d9c031b0ac04f506806f5066012506203250600117056031705400e004802e00460000a540f00e540ec09480e821480e405480e009e204f809c06f1037c04d063a803e026039d411f012c15f00a801480a405480a00a24012108e0712019084602660220366021000011f06e0c96048f856074b02c7c2a804141580c1415032ec1283aec120147810000038f03f026a83c036a83b0090830019082f026102e036102d00480230448022054802100004cb006c858036580b642b8332802041481d940302008f871018f830006f02b016f02a00850260185025000052a07c112a07a032a078011d076091d07404a3058e85903518380080036004780c002a80a3c1a013201901b2018814301801c3017813041501b0414803d81380bd8022011809c0031008a04ca03700440365023028e021038e0200000cac0780eac07600fa07002fa06e0d1b0680f1b06604c80065014603881b20059407180e0130405e04f6027c08c10022c238014c00b3037b01be01e08031619a08a6015984c055302b00000fb06e02fb06c048a0264814243a01a280d9207090e604d306006d305e04ec05a06ec007c84c017c82b02818045c02361a80e060317018d8690052027015202606c682d70149e092c03e8013b005300088
             else
               if i < 34 then
                 0x39183f00768044c02461f805da0313019187d025a813b42d81ad40dda168022c0c8062c0c401e00bc05e00b8015200d609a08a9066600b583602aa41d9812c01be0a405be0a0024008c064008800004581e00c581d8048c18003dc064613c05ee0b802400940640090017a00fb007f06000002bd017d80bf83f84c2c1e8542c1e01c2c1d802cc1800acc17831dc17039dc16804041480c0414000008303c018303b0290838039083700670350167034028002b0275044002501ba8060012418ec0a01cec09c0250098019a032808a02cd008f044018f023028c821025d01c6402561800001ae8065617c0a0e0ec220e0e8060e0e40a120c80e120c402280b806280b400012b41f81ab41f002ec0a4616c057607230b4009106408910620a91060051205e04ef028401c483701bbc0e10012c0da0d08019604c078402b008402a023b0242024869d8161012038ec09c04ec09801f609405f60901a2e08c1e2e088000044c1d00c4c1c803ec1c00bec1b804ac1b00cac1a814a019803a4225014805d203280a2052405c072405a012b04a092b0480b2b04600002280e8062801150b2031507004c306c06c306950550795034096582f116582e076582d060102b90133e0752032b00d9803620088
               else
                 if i < 35 then
                   0x110078031007604fc06206fc060051705e071705c01120580312056050d052070d05000009680f021680ec05680e80a580e008f2072c0ae1a79024a8560e3c81a542a809e41a003ec1880bec024a140064a0bc021c0a8061c0a401fa051e08402fd038f04100004e607e10e6028685e017301c342e833840a0c05110f20ee1038301c443c014281401c2813813c810000025301bc82f81a981f0148c1c81c8c1c004341980c341904be8021605240e214fa018581c903801be817812e01684a000d7013045000ac1d000a800013681981b6819012b817842b81700ab8020413406040b0019e0ac059e0a818f000d10920e78016884800004fe06e06fe06c050e068070e06604d005606d005400f005202f000860480256824302381ab41618118097812ce08806bc1c670430e670220167021000050c07e070c07c12830782283007a05b074180bd02d004281780c28170134c02481340da604df019206c036f82b023c01444263a1a834f00711118e8690e3c03c7424009e013802f80a14110117c070a0860abe00778420177821000010a07e030a07c0525072072507000d206e02d206c047e06a067e06804f506406f506204f3027d850037981bec27803901600b9015813f41481bf414003f413823f41302bf412804901202490024e10c16480327084009504202950291840077483350170609a60428019a007100088
                 else
                   0x9320ec0d320e801b00d005b00cc02360c806360c402320b006320ac09fa0a801ee06fd0095869017b824ac2402cac1380354128025811aa110052c0ad5028c863007601c642100bb010800008883b018883a0063838066100b1c2b83b081b012d01681ad016004301580c30150034c1480b4c14013581281b581200002938370393836024a8030801e21c0212a08c2017886f014a82b0827004641480c6414000099503c119503b079503a006a039004a823502c0225415a815c152a0d818f40b01cf40ac1a260a81e260a401ca08c11ca08815ca08400013b01f843b01f00bb01e8040c1b80c0c0a481580e480d401b80d005b80cc0a180c00e180bc0a220b009901b1109606c81a8884a058882902810280381027008102604810250581024026e82000006dd07e00f405602f405404970521a97050047c0e4b847033e00a5c23002b41100ab410800026f83f036f83e027703a0377039008c036018c03509798330a7983203798310087830018782f027982c03798144425813500a1807110d406d4038604902910210391020000052a076112a074032a0720c7906c0e7906a0496060069605e052105a072105804ed05604d0037684a036802900600280460027056004b4823053481286b480a4e11039a4112708602d201938420094021019402006ab82f3c155608f603440157c06680088
           else
             if i < 39 then
               if i < 37 then
                 0x11107c031107a049c06c069c06a00c906402c9062012505a032505804e305606e30540c7c0460e7c04400009d60d80dd601070aa030706804af05c06af05a05230460723044000018a0c4118a0c0158a0bc099609408f806cb0881a7c0461c7c044027c0290041028301c8020000038303f008303e0082024182e80c10160c170015e0ec055e0e826260e42a260e00e26012c0ae032c06c00980560298054011504a03150480528046072804400025f80fc01d614fc0bc02eb037e05d009403301940320094030019402f008c02c007800c602580bc015013841281b8412000025483f0354813f82f01bf81e803f81e00bf81d814581d044581c80c581c013281b81b281b004541800c540a4613c0e460b80a580ac0e580a801880a405880a00258094065809000004581980c5819013d41481bd4140128c1281a8c12004801100c8010800063d839073d838026482f036482e005702301570220506824b40fe605f502338089802760088
               else
                 if i < 38 then
                   0x21f2031a0be00ea017c85e0175014942e81c941e013201d81b201d003201c80b201c0049c1900c9c18803ac158026c05d612811360a4153600ea09004e40175047037200464230136812321140db40b1908800002420dc06420d809fe0c40dfe0c008fc0b834fc00eb09a1c7e017584c013f02b024f029034f02802728260372803cc2280bcc12014201101c2010800026883c036883b029303903930380692030079202f007882e017882d068c8280f8c827058c826000051d06e071d06c010505c030505a010504c030504a00009660e00d66010a0ae030a06c00c506a02c5068010b06400dc0185851016e03002610270861026016102502510230351022000012507e032507c052707401170393859018b838005883104588300558813b82781bb81704b3c1608b3c1583b3c150345c1307c5c1282c5c120140c10000038183f025e838035e83700728350172834026c031036c030094202d1142002f02603a10057812c18fa0a01cfa09c00014441d81c441d0132c02221640d9604d001888780368037026603403660330094830019482f008a82d018a82c009202b019202a05848249c0fd0073502ce00ebc04640088
                 else
                   0x56a030f0be00ee07602ee0740cff0660c80077f85207400310094830019482f02728280372827007d023017d02200000f407c02f407a04e90095055037480ca82a014101301c1012834100a321101e081119086031904404c104204bb0360813d830000035d81bd82f803281b00b281a804581a00c58198045c1700c5c16802a01080aa009d01000001ba01f804541d80c541d004781a80c781a014501881c5018014441701c4416833401383b4013003701100b7010800063f83c073f83b00598390459803bc0a2a1e0156602ef038a877004e003f82600a7005fc12c01ae09c05ae09801c608805c608400013e41781be417014a01501ca014803f81100bf810800023f8147c2e869fc0e3e17038fe0ec04fe051c0b4071c072012506e032502960560396035009303301930320090028019002700790250479014a42202bc80e5210c023c088063c084000332c1f83b2c1f04b20021815c7190030c0ac1cc806a02c8068011a05e04f5048d04e063f01bd42e341b41cfc191a098051a04204f9088d04005a20267c10ec06ff02ad0129c04b40088
             else
               if i < 41 then
                 if i < 40 then
                   0x9d20f00dd20ec0a1e0d00e1e0cc016e0c4056e0c00a3e0b40e3e0b0000027c1b8227c01b2158153e02d90aa00e005208e00500ae004e0ccb04a0ecb04804b104606b10440000938052009e109c039004e014e02d00004df06206df06000009ea0ec190406f50b40e82072010106e090106c00d40b80855016a064042a0036c1680b6c16004901580c9015004841380c8413000027983b037983a02898390389838064082d0740803dc2600bdc158037810000016f03f029103e039103d00780310478030057802f000052207a00ce039105c016703b007e039017e04c882c05488264615c0e4415230ac072306a0102056030205400ef04608ef0440aef04200b5008784003e901a340c1805c9020f80c8c04e00088
                 else
                   0xa3a0f00e3a0ec19620d41d620d009660ac0d660a809900942190090059008c000040c1800c0c17814400a321280e20071909229100502b1004e071004c00009c40e40dc40e0023c0b0063c0ac01700a805700a4024e094064e090000320c1c03a0c1b813441201b441180000500370150036007a035017a034028784c782601c3c463c12c1e3c0a800003001e00b001d812941881a94794c14001760800000aec1f804100250168060803280b20d220601f2205e0492059104e084902d0149003842600b8415814841201c8411804541100c541080006910330791032009482b019482a0066026016602502868230386822038f018b40a8404c701eb00cb802e60088
               else
                 if i < 42 then
                   0xcbb0720ebb026f058036f03702890310389030000051907407190720119070091906e0b1906c00001440bc05440b8017e094057e090000149c1b004600e4e15406300d009ec0cc0dec0c801ec0c405ec01020a0030205e010305203030500ca404c0ea404a0001a0c0d81e0c0d40a3e0c001ca071f09e08e505c0ae5027904d037902c008b82a028800c5c24802fc0e20120057e09c021e090061e08c19080881d08050a082070a040000190a0f41d0a0f001740e005740dc024c0c8064c0c409940b80d9400d109a08d10580ad105600001ea0b405ea0b001a009811a009415a0090090808c35080883908084050808000003a81f8129c01c802ea0fc06a7047205d057203c005083b015083a027a033037a032008182701818260464020c40f6c0639020c80b9403bc0088
                 else
                   0x26b83d036b83c028c036038c035027402b037402a026a0270053043502300a9805a811401fc09005fc08c000149c1e804300e4e17012180ec16180e801d80e405d80e009560b40d560b000014a81c81ca81c002901a80a901a0140c1781c0c170039c1580b9c15000026c03e036c03d00790340179033027c02d087c02c017c02b000052007807200760cd406a0ed40273854087383301738320643013582803a180dac13c02520a0065209c0a2208c0e2208800012480a5217c0d2400fa089487e047d00ca42e82be81e032e41c83ae41c012881b81a881b004901a00c9019813581501b5814804701300468063811406340900004c681f854681f012c00e341740d60011a0b8091a076171a074191a07200f907002f906e00bd06a02bd007c854017c8342029804141e10148090c00bd0182804604886a18057a03180e01c86008004f014300c00270142c1601c2c15800027303f037303e005983d015983c06630370763036008002c018002b00920230192022056f0278811ee0828034d0125803560088
         else
           if i < 50 then
             if i < 46 then
               if i < 44 then
                 0x39183f02790048c2f043c8064617405e40f0014e0e0114e04bc0ae0aa7035e056007f028017f027000048802698580d440434c2b8722005a6158051000ea0aa08ea06816ea06618ea06400c904000005920fc1a020f801f40f010ba02fa07804f706206f70600523050072304e00001ac0e011ac0dc15ac0d80a540d40e540d00a3c0c40e3c0c00a580bc0e580b80186090058608c01580840558080000034c1a00b4c198143018844301800c3017804341400c3413804ac1300cac12804a01180ca011000029303d039303c066a839076a838027102f037102e027982d037982c064382207438210000d15028e849078a81c74240047413824741302c7412800027183203718310293826006b81494224e19405ae0725019386402848230384822042c01ca40c5a04b601bb8095003360088
               else
                 if i < 45 then
                   0x2320b806320b400033680242178017e0eda019087d015f83c067b838077b8370077834017783302760250376024028e02000004eb038e05f037583e005a83b015a8133001d01e8219808e80b202cc05740580073037017303602820330382032029102a03910290091028008002488238135806000b220cc00c2226b04501611e358220935811803101100b1010800064503b074503a06448350744834028b822038b821000051406a071406800ff06608ff0640aff06204fe05a06fe058050204e070204c04b4025d843035a01aec2104a84100000a5083f035083e026083c036083b00540370154036025f833035f832008602d018602c027b02a037b029009382801938270064021016402000000eb07e08eb07c0aeb07a04a7027c85b085381be42d00a9c1c80006440370744036028502e038502d0089826018982502918200531024300c4e057401fb808b002ae0088
                 else
                   0x26e03d036e03c00820380182037068e033078e032068a8210f8a820000171507e00c50c8a85e046283d056283c007a828017a827008c8047822814400a2e0319018f084038801c5c21800066b83e076b83d007803a0478039057803800618350161834006d027026c823682301b6415b41140009b3c1a9f33c1a12b3c1983b3c190322c1783a2c17003101600b10158145014803f00e2812005f80d14028e867078a044742300408063a1141204090160408c015c088055c084000031c1e80b1c1e014a014813d0023407280d010f4018d047017a02600000d607a02d6078049d06c069d008e055018e034094f02f114f02e074f02d008b021018b02000004f607c06f607a0117070031706e00ee06208ee0600aee029184f039182e009182d049182c059182b00708290170828048c01eac0ccc042a01a20084000000088
             else
               if i < 48 then
                 if i < 47 then
                   0xa500c40e500c00a0a0b80e0a0b4098c0b00d8c0ac020a0a0060a09c02520800000ca41f8146c16013cc223612c0de6031b0940128042032804000009680f00d680ec09ba0e40dba0e009fc0d40dfc0d001580bc05580b80234090063408c09ba08821ba08405ba0800000374023017805ba03180ba010507609050740b05072051706a111706803170660000a200f00e200ec19180e41d180e001ae05250ae02d708928560192835000052605e072605c010b058030b008a04b027b00c502501bd814813801381b8013014541201c5411800026e839036e838096e03000550e37027822a869b8138155416dc007906d0c6e00bc8260140c1201c0c118000259039035903802868310886830018682f00898240189823042101db40bec04e901fc00acc02ae0088
                 else
                   0x3b81a00bb819814401801c4017832381283a3809ac1100dac08c000141c1e81c1c1e034881a83c881a002ec1480aec14004080246114060403230880106040000060c0fc020a0dc060a0d8091c098351c094391c090051c08c09dc0840ddc08000012d81901ad818802f01600af0158041c1080c1c10000008103e006f80c082e8237c1e02b7c1d8137c1201b7c11800009083d019083c02860220386021000012b07e032b07c0cd80720ed807005180620718060049b05e109b05c029b05a00f904c02f904a0c8d0480e8d046000020c0d4060c0d0251c0c0451c0bc1d1c0b8015a094115a04c60880aad0863043016302203a5018840a34046701d180ca003620088
               else
                 if i < 49 then
                   0x12e41b81ae41b000007103c0171004742d80c741d002bc18822bc1802abc17832401203a4011804ac1080cac10000008583b048583a0585839025402903540280080020000030007e052a05e072a05c0c8f0420e8f040000260e0f02a0e0ec0e0e0e809a20c00da20bc09d80b80dd80b40a38088223808412380800000384163817c05c20f809ec050f028907b037b01c3c0e241e8098a0c00d8a0bc0a2c0980e2c094000048c1d00c8c1c804401b80c401b000095683d115683c075683b0088832018883102790270379026005702501570240375816dc0a08046d01a500828031e0088
                 else
                   0x24883c0d48803a42d8724405d216805220e409780dc0d780d801f60ac05f60a8023a0a0063a09c00014841f81c841f0042819824281902c2818812ec1781aec17002c411022c41082ac4100000072838017283702670320367031005802b015802a0087020000090e07e0b0e07c129a06c229a06a0e9a0680ce305e0ee305c012605203260500000a020f019f207010b612ab077c85a11558390755838029482d039482c008a029018a02800000e406e02e406c04b5040000216a0fc056a0f801e200f80aa02f1047c054057c0047c2980c7c19004901180c9011000027b834037b833009282d019282c028f024038f023036d016dc09d003e1015c0096402760088
           else
             if i < 53 then
               if i < 51 then
                 0x120076032007412d906822d90660ed9064050104e070104c000019e0c4059e0c0000038c1f00b8c023017406300f019240c41d240c009680900d6808c0202088060208400002c81e022c81d82ac81d003181c00b181b802f80a2e118057c071708a00019820dc1d8201020ac030206a0110068031006604e305a06e305805190521119050031904e00ce04608ce0440ace04200001b60dc05b60d801f80cc05f80c8019a0ac119a010e0940acd01870490000c910760e9107401100560310054010f050090f04e0b0f04c0000a2a0fc0e2a0f802420cc0a0409210a40702059085102590210359020038681b280b6404c1019c8092002f20088
               else
                 if i < 52 then
                   0x9383a04938390593838027202e037202d027582508758240175823000012405a032405800001cc0e805cc0e40a1c0980e1c09401a208411a20800002b441f8044c1c0244c1b82c4c1b0149c17013b40e4e1340dda0b002500800000ca01f812d81d01ad8024c164064c0e0016801110a802b4018885306498310749830006802f016802e007c027017c02600004fe07a10fe07802fe076012506e092506c0b2506a05230400000e460fc257c0d4457c04ef0a80ebe0877853024980bbc2906a4c188724c1800a4c17813e416043e41580be415014541381c5413000025a82f085a82e015a82d037001a740bd404ee01b000a4401ce0088
                 else
                   0x116029085c048b01c842d82c581d0144818003740e2413c05ba052209c072205a00009720fc0d720f8099c0d40d9c0d001ec0a805ec0a4265408846540841e5408000013341e81b341e013541c01b541b800008083f048083e058083d0000c940780e94076011f072031f07004dc06a06dc068052104e072104c0122042032204000002260dc06260d80a460bc22460b806460b4022c088122c084162c08000013fc1e81bfc1e033741b03b741a813181781b1817014381401c3813812ac10000035583f026f037036f036005a821015a820030a8143809260434018880898023e0088
             else
               if i < 55 then
                 if i < 54 then
                   0x253e0b4453e0b01d3e0ac00012f01f81af01f012581c86a5801aa160392c02d50ae029606c0cc704c0ec704a0104048030404600009600ec0d600e809760dc0d760d809880c80d880c409b20b021b20ac05b20a8192a0901d2a08c00012f017842f01700af001e013411e00b015e00ac00014a8168140c0e541300e060ac09fe0a80dfe0a401a8098092a02d408a1a950481c95046029504400002440f806440f40a2c0b80e2c0b4000034c140234c1382b4c130149c1201c9c11800008103c048103b058103a00758380175837035101574083c03760118806d8023e0088
                 else
                   0x46c1980c6c19004981880418064c140120c0bc160c0b801e008000023c01f82bc01f0144c1e81c4c1e014301b844301b00c301a84adc1983260456e1481d300eb70a204c704806c704600019b00d41db00d0024a0ac064a0a800013181401b180a1e11c221e098061e09400012d01501ad014813f01401bf013800028d032038d031028382b038382a064b814542383a5c0e2a11800002e01c80ae01c000064b038074b037028e036088e035027700c702a0127009a206ee0e6109c0368852014e031029482b039482a00858250185824031f01304088c03ba019f809a8044e0088
               else
                 if i < 56 then
                   0x4bc06006bc05e0c99065e04e074c83af0023c1b4063c0b00a100ac22100a806100a400013601d81b601d003601400b6013802f01a1211011780f090860abc044000264c0c8724c0c43a4c0c00932032609e1a9905c1c9905a029905804e304e06e304c00001a80f805a80f409a60e80da601070b2030707004c304a10c304802c3046000023a0f0063a0ec02260d806260d40a3a0cc223a0c8063a0c400014181281c1812000028d83b038d83a008e82d018e82c008d82b018d82a0285028097781c282388bbc1303bbc12802e81080ae810000005e034015e0330670025077002403430165408fa03810159009bc02060088
                 else
                   0xbe04e02be04c049b04000035360fc39360f805360f402160f012160ec2e160e832160e409920900d9208c260a088460a0841e0a08000003d01300bd001f211405f209000004781c00c781b84be01488be01403be0138000292034039203300920320192031008102e018102d009002c049002b059002a00004db07a06db078011d06a031d068010a060030a05e012605604fe049304a037f02c98248338c1203b8c118043410000018683f027a832037a8310079826047982505798240000c9a0640e9a025a851035a8300348814d8098c042f0194006ac01f00088
     else
       if i < 84 then
         if i < 70 then
           if i < 63 then
             if i < 60 then
               if i < 58 then
                 0x5ce0fc02160d006160cc02460b812460b416460b0021c0941938030e0880e9c046050b0400000e160fc19c40c41dc40c009dc0bc21dc0b805dc0b400014a81e81ca81e003601d80b6001b816811b80e415b80e009aa051d0a006d5038e84f024e0250d4e0240e4e023014e02200004c407406c407204da05e06da05c000017e0ec057e0e802440ac06440a809d20a421d20a005d209c00003d01700bd00a181340e180b000004841d00c841c8036c1a0236c1982b6c19004301300c3012803ec1200bec11800064d83f074d83e007a02b017a02a03028154807880349013d0082802060088
               else
                 if i < 59 then
                   0x2748330374832008d82c018d82b0285022038502106850200000f0a07e050407c070407a00019ea0cc1dea0c802460b4098e032309806c705600d104e02d104c0000a200f80e200f400013181801b1817804341400c341380300024810c05800324084000023a0a0063a09c00032741b83a741b000027a83f037a83e007b026047b025057b0240073820020c00ee405b2029600e0805f802760088
                 else
                   0xce506e0ee506c00fb05208fb05012a3057d8471151826075182500000c406802c40660c9f0440e9f0420001a100d41e100d001c00b805c00b409b60980db609400013bc1f01bbc1e832781503a7814800006103b016103a0093839019383802888370388836008e835018e834028d827038d826008a023018a02200000df07a08df0780adf07600fa06202fa060049e0561a9e0541c9e052029e05000002040d406040d000003e41c823e4023216015f203190ae052605a00f8008881c983600be0422201260d62511019304a00720250172024032a017640a4c04ab01a800924040c0088
             else
               if i < 61 then
                 0x9e20d00de20cc00004801500c8014812841301a8412800006203c016203b00788370178836065003407500330072830017282f026902a036902900000e107208e10700ae106e0000a580e40e580e000014241a01c24198044c1880c4c18013701601b7015804b01480cb01404c18100000a8303f038303e020900e5c04e80000010a8074801960088
               else
                 if i < 62 then
                   0x22c09c122c098162c09400013f81f81bf81f0137c1781b7c17013981481b9814000027003b037003a007202f047202e057202d065082a0750829000012b068032b066000099c0f8219c0f4059c0f000014001881c0018003f41180bf411000096683e116683d076683c0071034017103301df00c2c047801f900cd0047c00000088
                 else
                   0x4e105606e1054052a048072a04600002480c406480c0023209c12320981632094020c088060c084000146c1c81c6c1c003d41b80bd41b0140810000007801c082f80bc01f0328802001201d44090008e170004c190004a00002300b406300b00a500980e500940250090065008c00012f815842f81500af814803941380b94130145c1281c5c12000008b03a018b039027b831087b830017b82f00730220173021029281158077e02d901130000002ae0088
           else
             if i < 66 then
               if i < 64 then
                 0x3601700b6016800008103c048103b058103a0651821075182000004e106410e106202e106012b605e14b605c06b605a010704e030704c000022a0d0062a0cc00003981680b98160040413024041282c041200002878290887828018782701a1800000558000000e0805f801ce0088
               else
                 if i < 65 then
                   0xcb05e02cb05c26ca0275846236501bac228ab281201b281180000808280180827027e026037e02500000e907a08e90780ae907600ee06002ee05e04d905806d9056000194a00a60b40ea50153059026903203690310065027016502600004ff06a06ff06800e804c02e804a00001d00fc05d00f8094c0f0094a44a60b61aa5255305a0e5283a982c80a94794c1601a520a81e520a4000146c198446c1900c6c18803241380b24130139002061040dc803030800000a360fc0e360f8023c0d8063c0d419480c41d480c00974094217400e708802ba047384305738220351818a00ab20484020480af8039a0088
                 else
                   0x4a706a1aa70681ca706602a70640001a0a0f01e0a0ec02400cc06400c800014241c01c241b8048c1a80c8c1a003301180b30110139c10000037383f0000105040000060a0fc09b40d80db40d40a0609c0e0609801ee09405ee09000013a0158033421d0128059a02e80089069018902801ce80c8800000253011600814026c0088
             else
               if i < 68 then
                 if i < 67 then
                   0x117c004882f83be0124417816440f41a1c0a01e1c09c0004b0c1c08b0c1b83b0c1b012d418842d41800ad417800026582f036582e00004ef07c06ef07a01080720308070051704a0ca8038b844075402300004e706c06e706a00001d60fc05d60f809940dc21940d805940d4000329c1a03a9c19814a81481ca814014801381c8013000028d82b088d82a018d82900838230183822024100f3c071802ac013480748023e0088
                 else
                   0x13c010000037803f025483c0d5483b0e5483a01548390094031019403000004e807610e807402e80720000a480d40e480d002560bc06560b80a440a80e440a401da08811da08415da08000013a417803380dd2138059c0b419d400ec08c0eea01760450000500070070006e00cd05c02cd05a04de05006de04e0103048030304600f404202f4097c040025d80fb00000038d01430000003780088
               else
                 if i < 69 then
                   0x3c41900bc4188000068804902b00b44064815400014801c044801b80c801b013c01101bc010800008603801860370068004302a80b4009b2030c0e806d906600019d609c1dd609801e608805e608400014281681c2816003bc1380bbc13000065483b075483a0292031039203001df80d68058601f900bf0040c00000088
                 else
                   0x8a03c018a03b06760350776034008682f018682e00004ed06806ed066000098a0f4218a0f0058a0ec00032ac1903aac188138c1401b8c1380002558330d558320e558310155830009382f049382e059382d027902808790270655023c82303aa815e411409dc0880ddc084000130c1d0430c1c80b0c1c0044c1a00c4c19800026d03e036d03d06898280789827022801034075c033300000066802060088
         else
           if i < 77 then
             if i < 73 then
               if i < 71 then
                 0x7103a0171039026f030036f02f000011107809110760b1107404d106206d10600001a080941e0809000004641c80c641c032b4021e11c1d5a030f08c0000a320e822320e406320e000003cc1780bcc1700002580310358030097884ca0270e3c42a5013439e2072809802f1009384b02690249c2506b48164e1241958ced20900eac68690471269026023400f44071c02f1000000a48049e0088
               else
                 if i < 72 then
                   0x52b052072b05000002540c806540c401aa0b411aa0b015aa0ac00013c81c81bc81c004581180c58110000089028018902700005160400000e2c0fc00014341f044341e80c341e004a81c824a81c02ca81b803501a823501a02b50198137010000086e03f016e03e0092836019283501e480cc8056e027401268089802060088
                 else
                   0x8a03d048a03c2e7802c502db33c01d2bbc01c9b3c01c073c01b80bc01b0146810000038d03f00012d406222d40600ed405e00f604e02f604c050d040000221a0fc061a0f8000044c1e8244c1e02c4c1d813bc1c81bbc1c033bc1b83bbc1b013881801b8817834281603c281580006570290757028007a827107a826127a825000000dec06a802a1012f00000023e0088
             else
               if i < 75 then
                 if i < 74 then
                   0x134c1f01b4c1e803e410000047c83f057c814042f044041e80c041e003e01800be0178044c1580c4c15000067882d077882c028a82a038a82900004e306006e305e00009fa09c0dfa09800003dc1f023dc1e82bdc1e032bc1c83abc1c034301a03c301980002898390389838027582a037582901e780b4c00000258010a8074802060088
                 else
                   0x7d8240658823ec2183ac415f610800004801100c8010800028c832038c831029402e089402d019402c0258804882206ac4064410c3962088056208400013441f843441f00b441e8045c190245c1882c5c18004341500c3414832c01103ac010800027a839037a84c702c054701b844701b00c701a814501601c5015803601080b6010000009603f019603e025e03a085e039015e03802630120c06b40237008f8022000000000
               else
                 if i < 76 then
                   0x2790310879014982800bc80e4c13c024c0b8064c0b409640ac35640a839640a405640a000014701301c7012813b810000037703f008c03b018c03a027b830037b82f0284823038482200000fc04000011f80fc15f80f809ce0f40dce0f001b208000023641f82b641f004641b024641a82c641a000028c02c038c02b09760271176026077602501d100d0c04e8024d00db0047c00000088
                 else
                   0x12cc1a06acc263614c3966151b0a402b3088d851048d830058d82f00000fe07608fe0740afe07200001fa0d811fa0d415fa0d000013681a843681a00b6819800008b837018b836027c832037c831098202f118202e078202d006d826046d825056d82400004ba07a10ba07802ba0760cb20540eb205200009ae0fc0dae0f801b40e011b40dc15b40d819e6011a08e0ef3018d046027202503720240244010a4000003ca01b58092003620088
           else
             if i < 80 then
               if i < 78 then
                 0x13f01901bf018813581601b5815800009083c019083b007f82b017f82a000011d062091d0600b1d05e0d1f0540f1f0520000a2e0e40e2e0e009ee0d021ee0cc05ee0c809f20940df209000004581b00c581a832d00a401401d68072009e011c054031c0520502048070204600009f60d80df60d419e80a81de80a400032cc1983acc19012d01886ad018072d01780ad017000027683208768310176830026e025086e024016e02302ab81370088a03760134807b802760088
               else
                 if i < 79 then
                   0x2020c012020bc16020b80a3c0a80e3c0a40a3a0840e3a08000004881f012d80644174356c0f0396c0ec056c0e800034981483c9814000027f03c037f03b006f024016f023000011e05c031e05a0000a3c0f0099e071e0b610cf07402cf0720100050030004e00009fa04ff0a406fd037f851065a823075a82201c900ba8054e022c0000007a4024a0088
                 else
                   0x65b825075b82400004ee05006ee04e00001c000e10aa08e001708540570033000050b072070b07004e406606e406400009fc0b40dfc0b000014801f81c801f004781c00c781b8037c1300b7c12800065b03c075b03b027e828037e827019c0000005ea027400fc806d802060088
             else
               if i < 82 then
                 if i < 81 then
                   0x25ce09845ce0941dce09000033d81b83bd81b0038411023841082b841000002630380863037016303600000ed07a02ed078010406e090406c0b0406a012204c092204a0b2204800019e00d01de00cc00013f41d843f41d00bf41c814881301c8812814841181c8411000027c83b037c83a01df00000064e02c800ee8066801960088
                 else
                   0xa0a0d00e0a0cc19720981d7209400004901600c901581388148438814012e405c411c35720983972094057209000013a41901ba4020a144060a0c000003881880b88180145c1181c5c11000065c037075c036015900000036c014600658022000000000
               else
                 if i < 83 then
                   0x14101481c101400394108239410000057283f0000cba0660eba064000020e098120e094160e09000004941f80c941f000027d02c037d02b02718046c228438c063611005c608c00003901f00b901e800009382c019382b016980ab004d2020a00e38043801960088
                 else
                   0x11006803100660cbc04c0ebc04a0000a2c0cc0e2c0c8000142414012f0361211c35781d0908c1cbc1084845015e09424220049c10000019383f065d836075d835028a034038a033000010607a030607804e406610e406402e406200002020fc06020f809760dc35760d839760d405760d01a4c0cc1e4c0c819f00a41df00a000013941e81b941e0345c1683c5c1600002818340381833026881238072e030001348051801960088
       else
         if i < 97 then
           if i < 90 then
             if i < 87 then
               if i < 85 then
                 0x2838380383837000052406a112406803240660511050071104e01290460329044000024e0cc064e0c8000141014844101400c1013832f41283af412000007303d017303c013a006940000016200658000001100000
               else
                 if i < 86 then
                   0x9600371160036076003500000e806a02e80680000254098065409400032f81e03af81d8339c1d03b9c1c8042c1480c2c14000028583a08858390185838008d02b018d02a012c0085403a4000000000047c00000088
                 else
                   0x685830078582f000010e076090e0740b0e072000021e0b0061e0ac000043414024341382c34130000074832047483105748300000cbf0740ebf009585904958380595837027d034037d0330085830018582f017200a140484000000f18061001100000
             else
               if i < 88 then
                 0xa120ec0e120e819d40d41dd40d0021e0a4121e0a0161e09c00033a81503ba81480006600360760035026c834086c833016c804642900c6418800028d035038d034000000748031e00cb00000000001100000
               else
                 if i < 89 then
                   0x28683a0386839028882e038882d0000cc10640ec10620528048072804600001d608411d60800002bac1f8000088030048802f058802e00000073002a2010e00738022000000000
                 else
                   0xec05202ec05000002240ac06240a800014381681c3816000066103a07610390000000000000015100870032c01100000
           else
             if i < 93 then
               if i < 91 then
                 0xa200880e20084000044c168244c1602c4c158330c1503b0c14800028783b038783a007702401770230000006680000000000000040c01100000
               else
                 if i < 92 then
                   0x198a0f41d8a0f01a000e41e000e000013141f06b141e873141e00b141d800027a832037a83100000f006e08f006c0af006a050804c070804a00019880f01d880ec00033fc1f83bfc1f000026203d0d6203c1a6203b056203a008a035048a034058a033019900000056e027400ee8066802ae0088
                 else
                   0x13181486b1814073181380b1813000028983f038983e008b03c048b03b058b03a0285020000070a07e0d2605c0f2605a00001e40f805e40f40004bc01708bc01683bc016000008d82e018d82d0000009fc0398016d0000004a801960088
             else
               if i < 95 then
                 if i < 94 then
                   0xa180840e1808000014b016004000e5812c06000a8000046013824601302c6012800007983501798340680814502383c040e28118198e0800003b1c1f833f41583bf41500002638210d638200001cc7029085f0163844842f00c841e8045c1b00c5c1a8000663028076302701d700cf805be022600e38061001960088
                 else
                   0x1a040f81e040f419900d01d900cc000140c1481c0c14000008c82b018c82a0087000000000000000658000001100000
               else
                 if i < 96 then
                   0x68182a07818290000501066110106403010620000a100b80e100b409dc0900ddc08c00014581701c5816800008d02b048d02a058d029010200000000001a50000004a801ce0088
                 else
                   0x66502c076502b00000f606a02f60680000a140a00e1409c00033241e03b241d8046c1680c6c16000028c039038c038007a82a047a829057a82800000088003ba019a000000000023e0088
         else
           if i < 104 then
             if i < 100 then
               if i < 98 then
                 0x960210196020000050c052070c0500000a340f40e340f019960a01d9609c00014101681c1016013cc15043cc1480bcc14014a81281ca812000008e83e048e83d058e83c013a008c40000000000db0039c00000088
               else
                 if i < 99 then
                   0x3e810000047d03f057d03e026f832036f831068282b078282a0090020000092007e0b2007c04f807610f807402f80720123046032304400001f00b411f00b015f00ac00033301303b3012800008f832048f831058f830027b82a037b82901af80a400382000000b10047c01100000
                 else
                   0x515052071505000001f60e805f60e400004a01080ca010000028e830038e82f00a8804380196008800000000000000000
             else
               if i < 102 then
                 if i < 101 then
                   0x33341b83b341b013381406b3813873381300b3812800026d830036d82f007e02a017e029028f824038f82300004cd0701acd06e1ccd06c02cd06a00002440fc06440f81a0c0e81e0c0e409f00dc21f00d805f00d400013a81981ba819000027d034087d033017d032000000c9c04e801f900950039c00000088
                 else
                   0xccf04a0ecf04800009d00f00dd00ec00033f81d83bf81d014801901c8018800066702707670260000000000312000000a30000001960088
               else
                 if i < 103 then
                   0x1a120c81e120c419a00841da008000003f81d023f81c82bf81c014881901c8818800007e83e047e83d057e83c0092038019203700db0000000000000008f8000000000088
                 else
                   0x1050760305074051506207150600000a260cc0e260c800033441183b44110000093037019303602688240d688230e68822016882100000070402fc013b00000022000000000
           else
             if i < 107 then
               if i < 105 then
                 0x14801f81c801f000008d03a018d03900000032c0110000000000000000000000
               else
                 if i < 106 then
                   0x4a41b024a41a82ca41a000028082b038082a0000522048072204600019a40b01da40ac020208412020800002c041f80000940320194031026902d0d6902c0e6902b016902a0131800000440000000ee8058802760088
                 else
                   0x52a0721b2a07001032c95057018196ca82b02ca81a833501783b50170000669831076983000004d30641ad30621cd306002d305e00002040d0b0b60902078585a058103900000071c0000018400000042401100000
             else
               if i < 109 then
                 if i < 108 then
                   0x12b050092b04e0b2b04c00019aa0cc1daa0c800034a81f83ca81f0041015024101482c1014000027e032087e031017e03000000070402fc000000000039c01100000
                 else
                   0x19ac0f81dac0f400014a41401ca413800029082f039082e0087000000000000000658022000000000
               else
                 if i < 110 then
                   0x830230483022058302100004ed04000021da0fc05da0f809fe09821fe09405fe090000148c1401c8c138000295824039582300e600694021c00cb00000022000000000
                 else
                   0xa4a0dc0e4a0d800014ac1d01cac1c800066b838076b8370000004380000000000000000001960088
   else
     if i < 165 then
       if i < 138 then
         if i < 124 then
           if i < 117 then
             if i < 114 then
               if i < 112 then
                 0x66c033076c032008482701848260000000000000008800000000000000000
               else
                 if i < 113 then
                   0x34441703c44168000085024018502300004e904810e904602e90440000a560c822560c406560c000014841b81c841b034801283c8012000029383d039383c00000091c040801a500a30000001960088
                 else
                   0x42c1c8242c1c02c2c1b800098b0311c8b0148c28074580e4613c062c0b800033641803b6417800026c8310d6c8300e6c82f016c82e00000000003c6000000a30040c00000088
             else
               if i < 115 then
                 0x29283f039283e066d829076d8280000d1207e0f1207c04db0541adb0521cdb05002db04e0cda0480eda04600002180c006180bc00013681286b6812073681180b68110000981824118182307818220000000000520000000d28058801ce0088
               else
                 if i < 116 then
                   0x87830018782f008702e018702d0000cdc06a0edc06800009b80d835b80d439b80d005b80cc00034601303c60128000086836048683505868340000007a0034a000000950039c01100000
                 else
                   0xcdd0600edd05e011305203130500000a580c80e580c400004801480c8014000029382503938240000000000000015100870000001960088
           else
             if i < 120 then
               if i < 118 then
                 0x13781486b7814073781380b7813000028c83d038c83c00000032c0110000000000000000000000
               else
                 if i < 119 then
                   0x337c1d83b7c1d000026f83c0d6f83b0e6f83a016f83900004fc05210fc05002fc04e00002220ec12220e816220e419bc05180900ede038c047010d800000340014100000000000000088
                 else
                   0x67003f077003e0293825089382401938230000000000000000000000022000000000
             else
               if i < 122 then
                 if i < 121 then
                   0x4e10681ae10661ce106402e10620000226098062609400014b01d01cb01c800028903e088903d018903c00b6800000000000000950039c01100000
                 else
                   0x23e088063e084000045019024501882c5018000067083307708320000004a80000000000658000001100000
               else
                 if i < 123 then
                   0x284031038403000004e30521ae30501ce304e02e304c000022a0f0122a0ec162a0e800033881583b8815000068b835078b83400f4005b40000000000000043801960088
                 else
                   0x34641f83c641f000008b026048b025058b0240000ce407e0ee407c00009c80800006b901f873901f00b901e8000671828077182700f9800000328015100950032c00000088
         else
           if i < 131 then
             if i < 127 then
               if i < 125 then
                 0x4601f00c601e80006728310772830008b829018b82800000040c0000000000000022000000000
               else
                 if i < 126 then
                   0x529064072906200002320c412320c016320bc0004c801c88c801c03c801b800098502f118502e078502d000000000034a014600738022000000000
                 else
                   0x4681d024681c82c681c000067303d077303c0000000000196000000000022000000000
             else
               if i < 129 then
                 if i < 128 then
                   0x8e03a018e0390000000000000008800000000000000000
                 else
                   0x6740210774020000011f054031f05200019ce0a41dce0a0000046c1e80c6c1e013e41b81be41b000027382a0d738290e738280173827068d823078d8220000008f0000001f90000006d802760088
               else
                 if i < 130 then
                   0x67483b077483a000011d07c091d07a04e9058e85c0d7483b0e7483a01748390000000000298000000440000000000000
                 else
                   0x47c170247c1682c7c16000065382c075382b0065800000000000000000022000000000
           else
             if i < 134 then
               if i < 132 then
                 0x2400a806400a400014481a044481980c4819033a810000077503f000000000025400af00440000000000000
               else
                 if i < 133 then
                   0x33ac1083bac100000654833075483200000032c0000000000000000001100000
                 else
                   0x2c881f800065582a07558290065800000110000000000000000000000
             else
               if i < 136 then
                 if i < 135 then
                   0x24a0f8064a0f409da09835da09439da09005da08c00033b01783bb017000009102104910200000004380000000000000032c00000088
                 else
                   0x19dc0e01ddc0dc00013b81c86bb81c073b81b80bb81b0048c180248c1782c8c17000067682507768240000000000000000000cd0000001960088
               else
                 if i < 137 then
                   0x19de0c41dde0c000004901080c9010000029182603918250000000000000010e00000000001960088
                 else
                   0x14b01881cb018033c41383bc413000067803207780310065800000000000000000000001100000
       else
         if i < 151 then
           if i < 144 then
             if i < 141 then
               if i < 139 then
                 0xcb10760eb107400019e40bc1de40b8000049c10000019383f02790300d7902f0e7902e017902d00c480518023e008800000000000000000
               else
                 if i < 140 then
                   0x0
                 else
                   0x19e60841de608000032c81103ac810800009403901940380000000000000000000870032c00000088
             else
               if i < 142 then
                 0x19e80901de808c00032d01403ad013800065982b075982a000000000021c00cb00000022000000000
               else
                 if i < 143 then
                   0x95035049503405950330000000000000000000440000000000000
                 else
                   0x2560d812560d416560d000032d81a03ad81980002948370394836000000000021c000000000000001960088
           else
             if i < 147 then
               if i < 145 then
                 0x2580a0125809c165809800033d41783bd417000097a8313a7a8304b7a82f217a82e017a82d0000000000000000000b10047c00000088
               else
                 if i < 146 then
                   0x19720f81d720f4000149013844901300c9012800067b031077b0300095000000000000000658000000000088
                 else
                   0x33dc1e83bdc1e000027b83e0d7b83d0e7b83c017b83b0000000000206000000440000000000000
             else
               if i < 149 then
                 if i < 148 then
                   0x19780f81d780f40004c9415854941501c9414813e41106be410873e410000017c83f065d82e075d82d067c023077c02200e90047c0110000000000000000000000
                 else
                   0x19f40c01df40bc00013e81886be818073e81780be817000067c821077c8200000000000000014600000032c00000088
               else
                 if i < 150 then
                   0x27d82a0d7d8290e7d828017d8270000002200000000000000000000000000
                 else
                   0xbf01f800067d829077d8280065800000000000000000000000000088
         else
           if i < 158 then
             if i < 154 then
               if i < 152 then
                 0x33f01083bf010000027e0220d7e0210e7e0200000000000000000000000039c00000088
               else
                 if i < 153 then
                   0x0
                 else
                   0xcfe06e0efe06c00009fc0e035fc0dc39fc0d805fc0d400013fc1e043fc1d80bfc1d033f41683bf416000027e82e0d7e82d0e7e82c017e82b010a800000334000000818000001100000
             else
               if i < 156 then
                 if i < 155 then
                   0x0
                 else
                   0x33fc1c83bfc1c00006620340762033000000000000000cb00440000000000000
               else
                 if i < 157 then
                   0x51804207180400000a440d022440cc06440c800034001983c001900006628350762834098f022118f021078f0200000000000382000000b10047c00000088
                 else
                   0xd010420f01040000198e0e01d8e0dc000331810000076303f008c80000000000d6000000000015e0088
           else
             if i < 161 then
               if i < 159 then
                 0x285834088583301858320044000000000000000000000000000000
               else
                 if i < 160 then
                   0x68103807810370000000000000000000000022000000000
                 else
                   0x14101806c1017874101700c1016800068182407818230065800000000000000000022000000000
             else
               if i < 163 then
                 if i < 162 then
                   0x4c601e88c601e03c601d800068202f078202e0065800000000000000000000001100000
                 else
                   0x0
               else
                 if i < 164 then
                   0x68282507828240000000000000000000000000001100000
                 else
                   0x33341783b3417000068303407830330065802200000000000000000000000000
     else
       if i < 192 then
         if i < 178 then
           if i < 171 then
             if i < 168 then
               if i < 166 then
                 0x341c1683c1c16000066703f076703e028382e0d8382d0e8382c018382b000000000000000000000004ec00000088
               else
                 if i < 167 then
                   0x34201203c2011800098d030118d02f078d02e02840250d840240e84023018402200000055c0000008800000000000000000
                 else
                   0x33441d83b441d000068482c078482b000000000000000cb00000022000000000
             else
               if i < 169 then
                 0x14281c86c281c074281b80c281b000029582103958200065800000000000000000000001100000
               else
                 if i < 170 then
                   0x33481203b4811800068503807850370000000000000000000658000001100000
                 else
                   0x334c1483b4c14000068583507858340000000000196008800000000000000000
           else
             if i < 174 then
               if i < 172 then
                 0x34301d03c301c800028603b0d8603a0e8603901860380000000000206000000440000000000000
               else
                 if i < 173 then
                   0x2868320d868310e86830018682f0000002200000000000000000000000000
                 else
                   0x1a1c0dc1e1c0d800014381c06c381b874381b00c381a8000686831078683000a3000000196000000000000000000088
             else
               if i < 176 then
                 if i < 175 then
                   0x0
                 else
                   0x343c1983c3c1900002878340d878330e87832018783100000040c0000008800000000000000000
               else
                 if i < 177 then
                   0x1a200841e2008000014401106c40108744010000018803f008700000015e008800000000000000000
                 else
                   0xa420940e4209000033641403b6413800068882807888270000000000000010e00658000001100000
         else
           if i < 185 then
             if i < 181 then
               if i < 179 then
                 0x34481c83c481c0336c1083b6c10000066d03c076d03b00000032c0000000000440000000000000
               else
                 if i < 180 then
                   0x66e02d076e02c0000002200000000000000000000000000
                 else
                   0x344c1d83c4c1d000028983c0d8983b0e8983a018983900000040c0000008800000000000000000
             else
               if i < 183 then
                 if i < 182 then
                   0x0
                 else
                   0x1a280ac1e280a800014501606c5015874501500c50148337810000076f03f0000000000000000000a300000015e0088
               else
                 if i < 184 then
                   0x1a2a0a81e2a0a400014541586c5415074541480c5414000066f833076f832000000518000000cb00000000000000088
                 else
                   0x0
           else
             if i < 188 then
               if i < 186 then
                 0x1a2c0e41e2c0e000014581d06c581c874581c00c581b800067082b077082a000000000028c000000658022000000000
               else
                 if i < 187 then
                   0x68b82f078b82e0000000000000000000440000000000000
                 else
                   0x67203707720360000d1805e0f1805c0000a300c036300bc3a300b806300b4000338c10000077183f00000000003280151000000358015e0088
             else
               if i < 190 then
                 if i < 189 then
                   0x68c839078c838029482b039482a0000000000000000000000022000000000
                 else
                   0x0
               else
                 if i < 191 then
                   0x34681b83c681b000028d0380d8d0370e8d036018d0350000000000000000000000040c00000088
                 else
                   0x0
       else
         if i < 205 then
           if i < 198 then
             if i < 195 then
               if i < 193 then
                 0x339c1083b9c10000068d83d078d83c0000000000000000000658022000000000
               else
                 if i < 194 then
                   0x9900351190034067483c802983ba419000068e02e078e02d00000032c0000008800000000000000000
                 else
                   0x34741e83c741e000028e83e0d8e83d0e8e83c018e83b0000000000000000000818000001100000
             else
               if i < 196 then
                 0x68f028078f0270000002200000000000000000000000000
               else
                 if i < 197 then
                   0x347c1283c7c12000028f8260d8f8250e8f824018f8230000000000206000000440000000000000
                 else
                   0xd200420f200400000a580a40e580a000014801106c80108748010000019003f000000544021c00af00440000000000000
           else
             if i < 201 then
               if i < 199 then
                 0x0
               else
                 if i < 200 then
                   0x33b81803bb817800067683d077683c000000000000000cb00000000000000088
                 else
                   0x34841b03c841a80002908370d908360e9083501908340000000000000010300000022000000000
             else
               if i < 203 then
                 if i < 202 then
                   0x69102107910200000000000000000000000000000000088
                 else
                   0x33c81383bc81300002918290d918280e9182701918260081802200000000000000000000000000
               else
                 if i < 204 then
                   0x69182807918270000000000000000000000000000000088
                 else
                   0x69203307920320000000000000000000000000001100000
         else
           if i < 212 then
             if i < 208 then
               if i < 206 then
                 0x34941303c941280002928270d928260e9282501928240000000000206000000440000000000000
               else
                 if i < 207 then
                   0x69303107930300000000000110000000000000000000000
                 else
                   0x2938330d938320e9383101938300044000000000000000000000000000000
             else
               if i < 210 then
                 if i < 209 then
                   0x33d41383bd413000069383207938310000000000000000000658000001100000
                 else
                   0x0
               else
                 if i < 211 then
                   0x33dc1a83bdc1a0000694027079402600000032c0000000000000000001100000
                 else
                   0x29482e0d9482d0e9482c019482b0044000000000000000000000000000000
           else
             if i < 215 then
               if i < 213 then
                 0x19f40a01df409c00034a41683ca416000067c839077c838000000000021c000000000000001960088
               else
                 if i < 214 then
                   0x69502f079502e0000000000110000000000000000000000
                 else
                   0x67d821077d8200000000000000000000000000001100000
             else
               if i < 217 then
                 if i < 216 then
                   0x1a560c41e560c000014ac1906cac18874ac1800cac17800067e039077e038000000518000000cb00000022000000000
                 else
                   0x34b01e03cb01d800029603d0d9603c0e9603b019603a00000040c0000008800000000000000000
               else
                 if i < 218 then
                   0x67e825077e8240000000000000008800000000000000000
                 else
                   0x67f02f077f02e0000000000000000000000000000000088
 else
   if i < 326 then
     if i < 272 then
       if i < 245 then
         if i < 232 then
           if i < 225 then
             if i < 222 then
               if i < 220 then
                 0x0
               else
                 if i < 221 then
                   0x0
                 else
                   0x0
             else
               if i < 223 then
                 0x0
               else
                 if i < 224 then
                   0x0
                 else
                   0x0
           else
             if i < 228 then
               if i < 226 then
                 0x68202707820260000000000000000000000022000000000
               else
                 if i < 227 then
                   0x0
                 else
                   0x0
             else
               if i < 230 then
                 if i < 229 then
                   0x0
                 else
                   0x68382507838240000000000000000000440000000000000
               else
                 if i < 231 then
                   0x68403c078403b0000002200000000000000000000000000
                 else
                   0x0
         else
           if i < 238 then
             if i < 235 then
               if i < 233 then
                 0x0
               else
                 if i < 234 then
                   0x685030078502f0000000000000000000000022000000000
                 else
                   0x0
             else
               if i < 236 then
                 0x68603207860310000002200000000000000000000000000
               else
                 if i < 237 then
                   0x0
                 else
                   0x68682907868280000000000000000000000000001100000
           else
             if i < 241 then
               if i < 239 then
                 0x68702f078702e0000000000000000000000000000000088
               else
                 if i < 240 then
                   0x68782b078782a0044000000000000000000000000000000
                 else
                   0x68803907880380044000000000000000000000000000000
             else
               if i < 243 then
                 if i < 242 then
                   0x0
                 else
                   0x0
               else
                 if i < 244 then
                   0x0
                 else
                   0x68983307898320044000000000000000000000000000000
       else
         if i < 258 then
           if i < 251 then
             if i < 248 then
               if i < 246 then
                 0x0
               else
                 if i < 247 then
                   0x68a023078a0220000000000000008800000000000000000
                 else
                   0x68a822078a8210044000000000000000000000000000000
             else
               if i < 249 then
                 0x0
               else
                 if i < 250 then
                   0x68b031078b0300000002200000000000000000000000000
                 else
                   0x0
           else
             if i < 254 then
               if i < 252 then
                 0x68c027078c0260000000000110000000000000000000000
               else
                 if i < 253 then
                   0x0
                 else
                   0x0
             else
               if i < 256 then
                 if i < 255 then
                   0x68d02f078d02e0000000000000000000440000000000000
                 else
                   0x0
               else
                 if i < 257 then
                   0x0
                 else
                   0x0
         else
           if i < 265 then
             if i < 261 then
               if i < 259 then
                 0x68e835078e8340000000000000008800000000000000000
               else
                 if i < 260 then
                   0x0
                 else
                   0x68f83d078f83c0000000000110000000000000000000000
             else
               if i < 263 then
                 if i < 262 then
                   0x69003907900380000002200000000000000000000000000
                 else
                   0x0
               else
                 if i < 264 then
                   0x0
                 else
                   0x69082e079082d0000000000110000000000000000000000
           else
             if i < 268 then
               if i < 266 then
                 0x0
               else
                 if i < 267 then
                   0x0
                 else
                   0x348c10000079183f00000000000000000000000000015e0088
             else
               if i < 270 then
                 if i < 269 then
                   0x0
                 else
                   0x69283e079283d0000000000110000000000000000000000
               else
                 if i < 271 then
                   0x0
                 else
                   0x0
     else
       if i < 299 then
         if i < 285 then
           if i < 278 then
             if i < 275 then
               if i < 273 then
                 0x69382a07938290000000000000000000000022000000000
               else
                 if i < 274 then
                   0x0
                 else
                   0x0
             else
               if i < 276 then
                 0x0
               else
                 if i < 277 then
                   0x69482507948240000000000000000000000022000000000
                 else
                   0x0
           else
             if i < 281 then
               if i < 279 then
                 0x0
               else
                 if i < 280 then
                   0x69582907958280044000000000000000000000000000000
                 else
                   0x69603407960330044000000000000000000000000000000
             else
               if i < 283 then
                 if i < 282 then
                   0x0
                 else
                   0x0
               else
                 if i < 284 then
                   0x0
                 else
                   0x0
         else
           if i < 292 then
             if i < 288 then
               if i < 286 then
                 0x0
               else
                 if i < 287 then
                   0x0
                 else
                   0x0
             else
               if i < 290 then
                 if i < 289 then
                   0x0
                 else
                   0x0
               else
                 if i < 291 then
                   0x0
                 else
                   0x0
           else
             if i < 295 then
               if i < 293 then
                 0x0
               else
                 if i < 294 then
                   0x0
                 else
                   0x0
             else
               if i < 297 then
                 if i < 296 then
                   0x0
                 else
                   0x0
               else
                 if i < 298 then
                   0x0
                 else
                   0x0
       else
         if i < 312 then
           if i < 305 then
             if i < 302 then
               if i < 300 then
                 0x0
               else
                 if i < 301 then
                   0x0
                 else
                   0x0
             else
               if i < 303 then
                 0x0
               else
                 if i < 304 then
                   0x0
                 else
                   0x0
           else
             if i < 308 then
               if i < 306 then
                 0x0
               else
                 if i < 307 then
                   0x0
                 else
                   0x0
             else
               if i < 310 then
                 if i < 309 then
                   0x0
                 else
                   0x0
               else
                 if i < 311 then
                   0x0
                 else
                   0x0
         else
           if i < 319 then
             if i < 315 then
               if i < 313 then
                 0x0
               else
                 if i < 314 then
                   0x0
                 else
                   0x0
             else
               if i < 317 then
                 if i < 316 then
                   0x0
                 else
                   0x0
               else
                 if i < 318 then
                   0x0
                 else
                   0x0
           else
             if i < 322 then
               if i < 320 then
                 0x0
               else
                 if i < 321 then
                   0x0
                 else
                   0x0
             else
               if i < 324 then
                 if i < 323 then
                   0x0
                 else
                   0x0
               else
                 if i < 325 then
                   0x0
                 else
                   0x0
   else
     if i < 380 then
       if i < 353 then
         if i < 339 then
           if i < 332 then
             if i < 329 then
               if i < 327 then
                 0x0
               else
                 if i < 328 then
                   0x0
                 else
                   0x0
             else
               if i < 330 then
                 0x0
               else
                 if i < 331 then
                   0x0
                 else
                   0x0
           else
             if i < 335 then
               if i < 333 then
                 0x0
               else
                 if i < 334 then
                   0x0
                 else
                   0x0
             else
               if i < 337 then
                 if i < 336 then
                   0x0
                 else
                   0x0
               else
                 if i < 338 then
                   0x0
                 else
                   0x0
         else
           if i < 346 then
             if i < 342 then
               if i < 340 then
                 0x0
               else
                 if i < 341 then
                   0x0
                 else
                   0x0
             else
               if i < 344 then
                 if i < 343 then
                   0x0
                 else
                   0x0
               else
                 if i < 345 then
                   0x0
                 else
                   0x0
           else
             if i < 349 then
               if i < 347 then
                 0x0
               else
                 if i < 348 then
                   0x0
                 else
                   0x0
             else
               if i < 351 then
                 if i < 350 then
                   0x0
                 else
                   0x0
               else
                 if i < 352 then
                   0x0
                 else
                   0x0
       else
         if i < 366 then
           if i < 359 then
             if i < 356 then
               if i < 354 then
                 0x0
               else
                 if i < 355 then
                   0x0
                 else
                   0x0
             else
               if i < 357 then
                 0x0
               else
                 if i < 358 then
                   0x0
                 else
                   0x0
           else
             if i < 362 then
               if i < 360 then
                 0x0
               else
                 if i < 361 then
                   0x0
                 else
                   0x0
             else
               if i < 364 then
                 if i < 363 then
                   0x0
                 else
                   0x0
               else
                 if i < 365 then
                   0x0
                 else
                   0x0
         else
           if i < 373 then
             if i < 369 then
               if i < 367 then
                 0x0
               else
                 if i < 368 then
                   0x0
                 else
                   0x0
             else
               if i < 371 then
                 if i < 370 then
                   0x0
                 else
                   0x0
               else
                 if i < 372 then
                   0x0
                 else
                   0x0
           else
             if i < 376 then
               if i < 374 then
                 0x0
               else
                 if i < 375 then
                   0x0
                 else
                   0x0
             else
               if i < 378 then
                 if i < 377 then
                   0x0
                 else
                   0x0
               else
                 if i < 379 then
                   0x0
                 else
                   0x0
     else
       if i < 407 then
         if i < 393 then
           if i < 386 then
             if i < 383 then
               if i < 381 then
                 0x0
               else
                 if i < 382 then
                   0x0
                 else
                   0x0
             else
               if i < 384 then
                 0x0
               else
                 if i < 385 then
                   0x0
                 else
                   0x0
           else
             if i < 389 then
               if i < 387 then
                 0x0
               else
                 if i < 388 then
                   0x0
                 else
                   0x0
             else
               if i < 391 then
                 if i < 390 then
                   0x0
                 else
                   0x0
               else
                 if i < 392 then
                   0x0
                 else
                   0x0
         else
           if i < 400 then
             if i < 396 then
               if i < 394 then
                 0x0
               else
                 if i < 395 then
                   0x0
                 else
                   0x0
             else
               if i < 398 then
                 if i < 397 then
                   0x0
                 else
                   0x0
               else
                 if i < 399 then
                   0x0
                 else
                   0x0
           else
             if i < 403 then
               if i < 401 then
                 0x0
               else
                 if i < 402 then
                   0x0
                 else
                   0x0
             else
               if i < 405 then
                 if i < 404 then
                   0x0
                 else
                   0x0
               else
                 if i < 406 then
                   0x0
                 else
                   0x0
       else
         if i < 420 then
           if i < 413 then
             if i < 410 then
               if i < 408 then
                 0x0
               else
                 if i < 409 then
                   0x0
                 else
                   0x0
             else
               if i < 411 then
                 0x0
               else
                 if i < 412 then
                   0x0
                 else
                   0x0
           else
             if i < 416 then
               if i < 414 then
                 0x0
               else
                 if i < 415 then
                   0x0
                 else
                   0x0
             else
               if i < 418 then
                 if i < 417 then
                   0x0
                 else
                   0x0
               else
                 if i < 419 then
                   0x0
                 else
                   0x0
         else
           if i < 427 then
             if i < 423 then
               if i < 421 then
                 0x0
               else
                 if i < 422 then
                   0x0
                 else
                   0x0
             else
               if i < 425 then
                 if i < 424 then
                   0x0
                 else
                   0x0
               else
                 if i < 426 then
                   0x0
                 else
                   0x0
           else
             if i < 430 then
               if i < 428 then
                 0x0
               else
                 if i < 429 then
                   0x0
                 else
                   0x0
             else
               if i < 432 then
                 if i < 431 then
                   0x0
                 else
                   0x0
               else
                 if i < 433 then
                   0x0
                 else
                   0x0

def lab (k : ℕ) : ℕ :=
  let v := page (k/256)
  let t := (v >>> (17*((k/32)%8)))%131072
  if t = 0 then 0 else scan (k%32) 32 (v >>> t)


-- Reconstruct a proposed checkpoint from the nearby layers. The sequence
-- of full states is still checked for exact agreement at every junction.
def listed : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, p => unit (first (p%512)) ||| listed n (p >>> 9)

def corrections : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (0,0)
  | n+1, p =>
    let a := corrections n (p >>> 13)
    let f := first (p%512)
    (a.1 ||| unit f,a.2 ||| unit (f+((p >>> 9)%16)))

def preview : ℕ → ℕ → ℕ → ℕ
  | _,0,_ => 0
  | k,n+1,p =>
    let u := p%128
    let a := corrections u (p >>> 7)
    let w := preview (k+1) n (p >>> (7+13*u))
    let hits := (active (k+1) ^^^ a.1) ||| a.2
    (((w ||| hits) <<< (k+1)) &&& clip) ||| ending (k+1)

def late (i : ℕ) : ℕ × Col :=
 if i < 27 then
   if i < 13 then
     if i < 6 then
       if i < 3 then
         if i < 1 then
           (0, base)
         else
           if i < 2 then
             (3500, ⟨preview 107500 2 0x0, ⟨0, 0, []⟩, true⟩)
           else
             (7000, ⟨preview 104000 2 0x0, ⟨0, 0, []⟩, true⟩)
       else
         if i < 4 then
           (10500, ⟨preview 100500 2 0x0, ⟨0, 0, []⟩, true⟩)
         else
           if i < 5 then
             (14000, ⟨preview 97000 2 0x0, ⟨0, 0, []⟩, true⟩)
           else
             (17500, ⟨preview 93500 2 0x0, ⟨0, 0, []⟩, true⟩)
     else
       if i < 9 then
         if i < 7 then
           (21000, ⟨preview 90000 2 0x0, ⟨0, 0, []⟩, true⟩)
         else
           if i < 8 then
             (24500, ⟨preview 86500 2 0x0, ⟨0, 0, []⟩, true⟩)
           else
             (28000, ⟨preview 83000 2 0x0, ⟨0, 0, []⟩, true⟩)
       else
         if i < 11 then
           if i < 10 then
             (31500, ⟨preview 79500 2 0x0, ⟨0, listed 1 0x120, []⟩, true⟩)
           else
             (35000, ⟨preview 76000 2 0x0, ⟨0, 0, []⟩, true⟩)
         else
           if i < 12 then
             (38500, ⟨preview 72500 2 0x0, ⟨0, 0, []⟩, true⟩)
           else
             (42000, ⟨preview 69000 2 0x0, ⟨0, 0, []⟩, true⟩)
   else
     if i < 20 then
       if i < 16 then
         if i < 14 then
           (45500, ⟨preview 65500 2 0x0, ⟨0, 0, []⟩, true⟩)
         else
           if i < 15 then
             (49000, ⟨preview 62000 2 0x0, ⟨0, 0, []⟩, true⟩)
           else
             (52500, ⟨preview 58500 2 0x0, ⟨0, 0, []⟩, true⟩)
       else
         if i < 18 then
           if i < 17 then
             (56000, ⟨preview 55000 3 0x0, ⟨0, listed 1 0x110, []⟩, true⟩)
           else
             (59500, ⟨preview 51500 3 0x0, ⟨0, 0, []⟩, true⟩)
         else
           if i < 19 then
             (63000, ⟨preview 48000 3 0x0, ⟨0, 0, []⟩, true⟩)
           else
             (66500, ⟨preview 44500 3 0x0, ⟨0, 0, []⟩, true⟩)
     else
       if i < 23 then
         if i < 21 then
           (70000, ⟨preview 41000 3 0x0, ⟨0, 0, []⟩, true⟩)
         else
           if i < 22 then
             (73500, ⟨preview 37500 3 0x0, ⟨0, listed 1 0xf7, [(75000, 9)]⟩, true⟩)
           else
             (77000, ⟨preview 34000 4 0xad4080, ⟨0, listed 3 0x4560b01, []⟩, true⟩)
       else
         if i < 25 then
           if i < 24 then
             (80500, ⟨preview 30500 4 0x0, ⟨0, listed 1 0x10e, []⟩, true⟩)
           else
             (84000, ⟨preview 27000 5 0x15301, ⟨0, listed 1 0xa6, []⟩, true⟩)
         else
           if i < 26 then
             (87500, ⟨preview 23500 5 0xad008b14080, ⟨0, 0, []⟩, true⟩)
           else
             (91000, ⟨preview 20000 6 0x2e916f82, ⟨0, listed 3 0x4add2df, []⟩, true⟩)
 else
   if i < 40 then
     if i < 33 then
       if i < 30 then
         if i < 28 then
           (94500, ⟨preview 16500 7 0x2e0022fa1798ab0180, ⟨0, listed 1 0xff, [(79665, 2)]⟩, true⟩)
         else
           if i < 29 then
             (101500, ⟨preview 9500 12 0x9c408a3408a1c08abc08016101158811788b8410a8008c605ee2f315804, ⟨0, listed 4 0x8c3dde6b0, []⟩, true⟩)
           else
             (103823, ⟨preview 7177 16 0x9bc4be0800a1408a684d8084dc04598267042d12660b185822ba14d0a4c4ac205ba2be15409dc21bcc5a8287135041798bc89d62c615e0a8830c249d62b7142841768ba45bc2aa0830115082, ⟨0, listed 3 0x4054293, [(26208, 2)]⟩, true⟩)
       else
         if i < 31 then
           (105235, ⟨preview 5765 20 0x95c08a7008aa854229213a841460a284f80c57e287042c61618ad04bc109862b715a8a244f0145a004554299136118820be09c62db1660ad84fc2764310817e93e09ee2f51718b3854c4621030817b8bbc5b62c216009f84f6206202fa1760b785b82cd1420a044c22601430117e8b805b22cf1628ad855c29b123211860bd85d82e116512d856a2a114e0a, ⟨0, listed 13 0x12b9549e430c7b3b1c2ca5b2d5429c, [(110368, 2), (109405, 2), (40374, 6)]⟩, true⟩)
         else
           if i < 32 then
             (106123, ⟨preview 4877 23 0x25d0227f13782149123c8de0c91e66f12b0325609cc112b08fe24c062bb13f89b84bc10548295138831640ad851a0c57e2a1137896820b785ae2af13f09b828bcc5ce2a914a841720b845ba2cf1430517e0ad856a2a714a0a1c30b905b22d725a8abc53428e12c081860c2c6103071820b705b62d01621a984be25a12c8d25309a410bc85642a614b09d028c149dc2e7165929894a29814508, ⟨listed 2 0x1dca5, listed 7 0x4b20ae765a99308a, [(49871, 3)]⟩, true⟩)
           else
             (106840, ⟨preview 4160 27 0x99c49008009f808a384ce0853626512a0313701129811578a384a80c58e6af137091020af055e2a114a89844a6185862bb15989f84fa27913889904a824b142ca1578aa44f626932a062700b7c5922c71630aac54429e14889504a62c5d64ab14809ecca624311f871728b4059e2cd1658b1456e2ae14d0a3c4d4253182fb17c93a49ca2dd16a933c50427613909b04cc305d22e81610ae055829b138872828c085fc2f42740b9059469b149091790b2c5722ae14e0a6c4d81c6104f216389b448e1462e5152840c1c5e22e31710b6059c2ad14989306145c62a30437c8ba85c84e216c93605902c214c8a3c4ec27312c101918c505fccf92750ba055c2ad14d89, ⟨0, listed 11 0x4a247147f3e5d4e85c2b95a9b, [(75648, 25), (65921, 3), (41645, 4)]⟩, true⟩)
     else
       if i < 36 then
         if i < 34 then
           (107342, ⟨preview 3658 31 0x12a81002590226f1220224e0a5c10a7451c26e130097428aac53626f13208f028ab8546085642961488a2891027c136872618ae053649114409f430a9453027c1320924474189aa2d316792b020b545982ac1508a7453229814809cc48b4c51e28c1278416a8af85502a514309a84c21c9c62e02660b105822b62540a7850e262142e32700b645a24cc15a09cc4d424f122f6175a38056c2ac1500a2050a28413f09e44ee306022e51710b805982c31581a1490826812e8b17b8ba058c4ac1438a144a424f126091870c1c60a4e81730b405942b11560a6452e29314709c44cc64f202f815f8ae856649913d099c49e205e42f11778bac5be2d71650b245682a41488a184ee2721328f18994486122fc1750b745aa2cc15c0aa854e28f13d89b870c4861430517e8bec5c22d41690afc5722a91528a0c4e42571269019394905f22df26a0b3891627d13e09, ⟨listed 2 0x2488b, listed 7 0x49df2df6a338fa7c, [(106466, 3)]⟩, true⟩)
         else
           if i < 35 then
             (107756, ⟨preview 3244 35 0x4ac2480424a022490227e13a020028211f021490a2850227d133895c30a3c4e223d0626b022a512c8215a8a5c510280133851450a2410b14578298062c91620ab853c2951468a288962059829c13f09588961459c2b62558a7c4fe25212708e040b7c58e2c11590aac51247f13c0826e0b4c98e2c414912244ee270102dd26e0b405526891378968492209a02c92608ae85584a114909cc4d6649142ed1728b7c5bc2d71690b0457e4ac1508a204cc2491230914793945b62d61698b449742af1550a54526265162f2173936c9b42c425d0ac04bc25a12c88f058be4db62da16a8ad455828e1420a0c49028a162f61768b8c5bc2c41600ae054c29d14509e44be346142f21708ae894c48914189b84d824a2a30e1858be85ea2f41770b305922ac14489dc60c4c6002fd27d0bc85e02e51678b1c56429914409c8694806082fb1668b14568292131890849c806363161818bfc5e42e71718b885862b814b12485143864a9181858c189c42cb14687, ⟨0, listed 8 0x92c6217067136d968d, [(95900, 4), (58576, 2)]⟩, true⟩)
           else
             (108085, ⟨preview 2915 39 0x488044c625411d031388113a8113909c04c62500826512f88f8192144e22700648513c890c18a5450824606279022a513e898c4b623c0a2bc1538a8852c46f12e091838ae0d2ca6f13509444881855c2961478a084e666f1268715f0ae45662a514f09d4cde26a123090050ae85682ac437991828b5458e4be14e89e04ee4681230816f0b689902c215f0ae453228713809b48d02c9b42d81698b4859e4c815e8ad45622a714b09f44de2671290f1740b985c02de1628a8852e2871390916c0b5c5a68c515d8a18504278102de168131456428723c096c4ae205dc2e816e8b585aa2ce1630b145822a91420b17813a05b62d816b93305882a313609584a62c9e42f11770b705a82d01660b0c5302460c2fa1790b685aa4d215a8a384fe26e12e092449034a022f41738b4855a28a12f0718594045dc2db15d0a944dc2681050b17e8bdc5da2d91598aa054229814a0a044fa26b1308e1838c085f22f81710b3858c2b815a8ab054029f14b8a5470c386105071790b245802be1578aa853628313389344743863a31a16a8b2c56c2ae2550a7851c2463831b18a8c205f02ec1758b9955449e14c8a409162371c32118e94709d62e516c8b2c57e2b72550a2c4f023c1198e, ⟨listed 1 0xaa, listed 15 0x4863d1d8e3c1d6e56cb2d7eb7459e07833, [(100239, 2), (99448, 3), (70243, 2), (40905, 3)]⟩, true⟩)
       else
         if i < 38 then
           if i < 37 then
             (108359, ⟨preview 2641 43 0x126810046213011704a424d0a46211e021238123f8994109cc4e24651308414509d04bc24b1200514289cc10a6052e28e1450414d89904c62420827e022b215691f44f426d12c8614489f410a684f026c1338415812a854a29413d851650b245722aa1500a444a21c58c28813e03268934059e2ce1650b1cd8c2b114f8a5851c283137897c4723c5ac2d12678b185802be1590aa85482a124709d84e42441c2ce4630b1458229b14889d44e026a122e426f8b605964c615a0ac454e2a41468a144ce305ca2da16a931857028f14609dc4d8233142e71730b6c95a2ab1500a7051a48c14009a04c426012f0948793689982c81638acc9602ad2558aa853229724009cc8bc25911a101708b785b42d11660b049664b01538a584ce65e182e426f93685ae2cd1648b1c5862be1590a9054628f24209d84be405f82fa17a0bb05be2dd2618b085802bf1460a104de24a1240f37e0bc8d8e4c015d0abc55429d14409e84e2269134093846a3c60a3041801bf05e82dd168131c5782b71330b18414145be2cf1638b185222381050c17d93cc5d02e316f0af050a2811230c18413cc5e24dc1620ac054c29012b09244802301a30227d0bd85d02e216f8b7058c4c415a0ac854229f14e89c878c586163071830c145f42f01778bb05d22e72728b4859e2c915d0ac454028a14009044605862e3131890c28a0c5052820c045f84fa2738b9458e2c315a0abc5442971320970a0c6ce2e50417c0bd85ac4d41678b2457e2b11508a7453429914499d84c42512632218b8c50a1e30b3820bf05cc2da26a0b4457c2b314619d84a023a2252218f9450a1e3074820bf45e62f11748b5c5a42c315d0ad85582a314e0a6c4ec27313696, ⟨0, listed 22 0x2451f8a43e0f047ebcde2e96bb4986ba5b2b1469c4d9d8e66d, [(89892, 6), (42341, 3), (29116, 3)]⟩, true⟩)
           else
             (108581, ⟨preview 2419 46 0x488044a424c0426b1278908189b48cc2630627813789b04cc46511f061328113a093c4944400828113309744b6244420062200111c88bc10a74d0e283140093428a5490e27b13c89904aa22e0e28714109e04dc26b232061578aa855029d24109fc30b0056e2ab1538a905282921468a008fe27913a89bc68ae05622a514f09f08de262124881648b1057e2bb15a0ab050c47b13d19bc4bc25c182c615e8af05702a714f0a7452428413f89ec58b4c59e4cc1590a9853229113f09f44c224b164d71660b2093224f11e88d838b645ae2c61548a4051a2511238826c8b605a42d11660af054c29914a0a1c4e42691268d1708b7cdb22ca15d8a9492828f14089dc50b905b42ce15912c0d2848113e099c48b545a22cf1630afc9644b0153896c48bc85d02d32678b2c5882c115d1ac854c2991458a284e626912f101738b985462a014499cc4dc469134099050b7859a2a914799cc4b42581228817b0bc05de2e62728b6c5ae2c815c0a18502265182f31758b945c82dd16c8b3055627112a0a17b0bd45aa2bc15a92ac54c27613709b04b625311c8d17d93d85d22db16b0b309782ac1510a4451e25a182f817913a45c82ce2560aa853c26a12b8a1838bf05d62d516793385882bb2550aa04c225e22b8d27e0be45ec2e31700b5053629824b8a184e02551228d18a8c446063021800ba85ca2cd1540a98532297133098047e3d23031628a8c1c5f02f116e8b5c5702b113b897060c7c63c31a38c0c189fa2eb16b0b5459a4c61618af456e2a614b89c84da2652651817e8bd85d04d52668b285902c615e0abc54629b13e89c44c424f223181880c3c6084f11738b7054e2a424d8a68508269233098c4b425811d921848c045fa2f117613a49ce2c215f92e45702b11560a74d3628d1450a144cc25411895, ⟨listed 2 0x1d2b9, listed 23 0x4ae330982c05faf17639d84bf5f2e162ac4ea6d1a8a42998a831, [(96433, 2), (83529, 2), (43703, 2)]⟩, true⟩)
         else
           if i < 39 then
             (108761, ⟨preview 2239 50 0x47c23d11c0331e8111e8112a89204660c4c826112f031350113909a08960c4dc24b0448913d89c44941051227c13309744a224d12588d440a5451a28a134098428a3c51827a13b21844b824b0e87a23091704ac44b21f0614491e88c283e082a81538a5c52428423d19844be43e11d0a1579aa04de25612608fc30ac4d5e2ac154128453828e1468a084fa47b12b88f468abc54229914b8a144f627212d890448aac55229f14e8a484fa27523909a04622855a2a614a0a2851028011f8725e0aa853828b13989c84c625b102cc1638af45782ba15b8ad45422951448a184e02671210e1668b1056c2ac15409584a21c5ae4c41600aec5742b71568aac95029e14e12609224901468a2c4fa445b82d626092b854229814a9244520278132090c60b80dbe2da16c8b1c5822b21580ab85484951348908693805be4c715a12c855826e234899c48b8c5c24df1698af856c2ab1518a6c92c28514109ec4d626a13008ec472485d42d52698b2c5902c015d92d856a2b31538a9452c48b1c4ea1740b74da62b41590ab055229e1458a104be249124091c78b911a64c115e0aec96429f14509a84d225711e08d868ba05824bb25b0acc5602ae14109f04f426c12a090c693c85e02ea1700b685a42d0163930456e2b615a8aa853a290144094c470485f42f216e0b6459a2c315a0a9893a89514792204e4270132898849e445f22f516e8b585a04cd1630ac0d2a68813a91c04da25d12c0f1720b849ae2d336693185882aa1540a5c92a29214309e48ba250208f317893905ae2ba1570ab054429f14a91e458c1c6002f637993bc5d06e516d0b4059c2c815d8a2050227d134892488c44a1c2f917a13cc9e02ef17593a0dca4de16e0b605a84c81630af05702b71538a6c52827e139981818c089f22f31780bb85ca4e216f0af456c2ad14c8a544fa276239893890c5461e30e18614086002ff17f0bec9e64ee2710b7c5b62b814f92004fe25c2630d28513f85ca2d91678b085502a7152123850c2821408a0047a406363191860c28a0a2ff17c0bd85ea2ee1720b845a22ca1640b1057c2bc1560a9454229b14c0a385102791399b18e14286123061828c049f02f716e8b589a22d01648b1c58c2c315c0abc5502a314f0a7050c5c64631d18a1424a026f81718b785a86d13680b205802bd1538a604ec26e13009344725464c32228e8c5862a30f3848c009f62f01770bb49bcad01618ae44f647211d131949498e3a2fb17c8be05d42e3268132c9862bb15b0ab854a48813c89d08e426b12795, ⟨listed 1 0xcb, listed 20 0x94c9a3afb7cbe1d4e36830d76b65729510793a1c8d64f, [(108504, 3), (76688, 3), (62862, 3), (22444, 3), (13844, 3)]⟩, true⟩)
           else
             (108915, ⟨preview 2085 54 0x9180803338113989c04c6257086630227313189884c01050c27d13c895420a3850627e23c8924289a44c225e12a093448a1852a27922f094c20a4c50827d23d197828a9894629114489e84c825d0e4a83530a8c51028613f89f84c6233124a85530a9451e28a14109f04f6205624b02531a9452c26a12f872580aa454a28b14391a84c21c96c6b01508a5052027f12b093840ad855a2a614d926853228a1448a104e026d12e89504802351189026212d85624ac1550a6891227613a894c4782c5782bb1590ab55582a51511260528264126891060b289762ba15a9ab053c49814509f44e226f135893047c385862ac1528a7c53428b237897c4a22459c2c91568a7052028914089d440b545a42c714b8a4850027653a8816b8ae856a2af1558a9854429e33a89c84a82501270d2710b845bc4d825d0a8c52e28e1468a305144872418a084fc475137894c48e239282e22708b745b02ca1578aa894429d24b8a5450e28314011d44b023b224e516f936058a2c415c0ab85462a214c125452626312e895449a405d22e51718b84db02d22660b285782a934a924c51e26d1310f277a36059e2cc1658ac854e29c14d0a004e826e11d8d2780bbc5a42bc25b92c8d4e2a624d09f44bc2371190d1780bb45d82eb16b0b445a02c415c8adc5626a71520a384a424611d1117d0bcc5b44d21650b205822ad14592184f623b182fb1690af45622af14c0a5c50c272134098448e24231d8e1800bf05ec2ea1748b805ae2d11650afc5642aa1520a7850827e13b89c44ba25c11d9517e8bdc5e22ec2701b705b22d51668b2497e2b82590a8c50027c13c91d44da4c60a3011721b809b82da16c13549a02cf2649afc5744b815a0aac9542a814a923450427513791904ba25c1251b1831414a085011740b705b28d01670b145804ba1578aa851a28113911bc4c865d2830f3828c105ec2ee16d93645ac4d01620ad8536294138a1bc4c625d2231018314106062ff17c93d89ea2ec1750b809b62d71691b405962c625b0a78938282139b1bc4902313230f3820bf05ea2f11770b985c62da26912fc56a2af14e0a4c512283237922868c186044fc17513905b22d816aa3485962ca1648afc97a2bb2578a3851828b13589244905c61e30d382140c6002fe1788bc11c82dc16a0b4859e4ca15f0af4d5e2a614d8a4c4a85462431118314106064fe17e0bec5de2e927213885b62c625e8adc56a2a914b0a5450c281134094c49c2483431d18c8c4c61430418013f49f82fa17c0bc09de2e21708b745b02cf16492a453629a1470a344ec25f2241a190947063630f18194005fa2f527813b85ca2e016f0b689982ac1550a8c53e29e1438a14500476239191918c7062c30b1850c212002f317713b05d02cc1618afc9542a62528a404e4265283271910c6863030017e8bec5f04f41760b9c5c42d815f0af45662a51498a444c225011d16, ⟨listed 1 0xf4, listed 25 0x12a93c8a35188740a00fd7dbe1d8e7713617cbd59a9526913c984a03a, [(109405, 2), (106466, 3), (97324, 3), (95900, 3), (88940, 2), (81583, 2), (78424, 3), (76688, 5), (75589, 13), (43209, 3), (17834, 2), (4042, 5)]⟩, true⟩)
   else
     if i < 47 then
       if i < 43 then
         if i < 41 then
           (109052, ⟨preview 1948 57 0x914088f0080124091c48c23b0826c1350213a08d410968089c84e026a131098048e184e225b12d09244721450628113f09904bc2300c286139896418a3050e280135091c28a2c90e24b11f8414b8a4c51828313f09e848c242104a7146923050827713a09984c0239124a614491804b825711e861568ab09562a62528a9053228b23e89e04da2671330d1590aac54a49824191f44e625b104b915b0ab053028b1430a0c4ca45b1280a15c8ab8552294145196c4a2239102ba15a0abc5502a314b8a54928291135892c58b1c5862c11600ae495e2a72460a204fe278135094c45a385964c72618b089824c015d8ad494e29d14c8a3048c2361c6c71631b0492628413d88d03934519c2ca1620ae495c2a81538a5892628814389b44cc25d12e091c89b389942be1578ab854029b14c09f88d826b1150c26712f85782b71550a8453c29c14891f84f226c235890c4623c5b42d916a0b389782af255124451287e335892461350d9c4c135e0ae455a29814a89f84a2289be6ce1648b045762a32350716f8b3d19c2cb16513049762a81508a184f446a12c8d1700b5c9942bf35d8acc55e28b13f09a08722c5b42ce2668ae4d502a31480a3c8fc26712f895d072345cc2e216f8b709b62d51668b2cd902c41608ad895029f3478a2c50825a12a891c872545d24df16d8b685a02ca264131057e2b81578aa054c2a21488a3c908277135098849e2382c2f927a8b785b02c815d0ab89442691308944482305ee2f51790bc05dc2ed16e93605ac2b915a0ac895c2ab1550a8052a28524109fc488545f64f227813b45d82e61720b8c9ba2c516192dc56628f14109f048c44de42ea27193705a82cc164930c56e4b31550aa054e2a22478994464445f22f82750b709962c71608ac49544a21508a8053227f13889b88d4250242f71748b785b02cb1600aec56a2b03550a905382981430a004d4409f42f817b0bb85a02c915c92d45622af1570aa454049c24b8a2851027a130095047e546022fa1790b949922c81638b0857c2bb1560a5c4f82731358f1858bf45ec2f52790bc45de2d71620ae49562a61528a1c4d826612a892090c5062430527e93bc5d42cc1638b0c5822b815b8aac54027f13d89e88e425a123091045a5862a5141870bdc5e02e61718b705b62a413909c44a624f2230f18b8bf85f84e316813385982c81628b0057a2b51528a48508278132098c8be646283191898c206044fe37e0bd89d46e316b8b545a42ce26612f452028123f89d44e426a22f8914b8c7863a31b1868c0c6022fc17d8be85ee2f41788bc05d42e616f0b185826bd15e0ab092028d23f89dc4e82673631918a0c4c61630a1820bf89f82f61710ae0cfe25a1a31c18d0c4862050a17d8bd45e84f31778bb05c62de16e0b6c59a4ca1568ab05522a51520a8052228b14289f84ae7064c52538d1448e142f71798ba49ce4e326f0b285882be14789fc8fc27713789684b22542c7251900c6862e3101848c045ea2ec2748b9c5ca6e31700b7c5a62c315e8aec5602ae15412785322551269a, ⟨listed 1 0x9e, listed 26 0x24b208d45e210980bf9eaec74b9dcae37037da6c35eaed60ae54264aa4d, [(78700, 2), (73756, 3), (63649, 3), (62862, 11), (42666, 3), (36881, 3)]⟩, true⟩)
         else
           if i < 42 then
             (109174, ⟨preview 1826 61 0x1188100237022481158212788d010994490084ce23d0427323789b04c22591280910389c849a084ea25811c88d420a144fe47c134094c4a42380e28414189f04f426d12f89604a02051e47112c91608a01450627713889c04d82681338954ca024f11f88e060a208d024d0629e14e8a284f227313909644842094c29a14592104fe27813889b04b624511d08e060aa454c28431c041528a8452a28814109bc4c826212b88e050abc55029624419d44e025e124082578a7c52028d1461a2050e27a23a894450ae89702b01540a8052648c1418a004fc27623a8c15f1ae456a2b31568aa894029d33a89704a424f11c0d25f1ae456c4b525992c855c2ab14289e50ea2711368d1629ae496c2b225792b8d562a12470a084fe27b182c13600ae8d6c2af1569aac54c28e124cc162130115629814a8a184ec27012a8900456305a06cc1650b005702b71518a504f846c131895c61b0056c2b415009b04a224e0e2d81630b145822c02590a4c49e245122d51688b249882c215b0ac854829914b8a3c51c278237098c78b7c5bc2d41638b109842b71560a7852828013e09b84be22f1e2e126f13505a02cf2620aec55c2a214f8a1c4bc305c62e226c0b385824c01588abc90e274132895c8a82441170f1740b905ba2da16c0b3c5802be15e0a7052268713d89d84cc25b12a092c46a4c5cc2d41548aa094c49c14a8a084d025a142ef16f8b4059c2c425f8ae055a2ab2540a9c54c29f24f0a6452e495126890098bccde02e91718b845942bf15f0abc9562a4151927853669214309bc4c0256122090ca9bc05d04d51608af45742b215692485122652300c17813a05c42de16a8b2c58e2ae1548a488ce263184f917993c09d82ea16f8b589aa2d41690b405922bd1470a144fe26712c88e84662292a2ff17c9bc05de2ee27613ac5cc4d41620b045802b915c0a9c54229324289f098bac59c2cb16513209882c225c8a8850227b13709a44d0386002fb17693ac5b22d816613289902c515e8ac454829523709604ae255129131809400de24f017613a45d02e5170936459e2c61570a4c51c278337111848bccde22f027493949c22e01618b0056429d14e09ac4ae2392030d18593c85e22ea1730b885be2d826b8b4c5a02c81608a8854049d24e0a4c4e627113789984c825e11a9a38794346145061820c08e002f217693a85d04df16b8b4459e2c91620af85622a52501a7053229113e09dc8de26212e893c4927c62430f4868c18a002fe17e0bd05e24e83739b98dae4c92620b0057a2b31569a8113829824b8a3850466f1328990e0c34606300176939d1cc2e11700b785ae2d51610ad09662ae1510a6853229714389e04e625112188f0c8c386183081838bf05ec4ed17593a85ce4e62678b385942c51620b0457a2b71530a7851c28a14109f84e825712a094048878a1830a27e0bec5d42e216c0b3c5982c615f8ae856a2a014a89cc4c2446383112850c1c60430017d0be05ee2f2173937c5a64cf1668b009744b51580ab452229013f89d44e026f13589744ae44c3c31f38e0c6462a2fc17a0bb85ca2e116f8b7858a6ba15a0ac855429f24c8a5452628c14089f84f227623811bc8d645712a093c89880e445211900c70a323111880c345ea2e326f8b6c5b02d31688b085808ba15b92d054a49924a8a3c51628a24089dc8ec26e227893900c94e4431d18d1c6462a50e1830be45e02ef1760ba85ca6df1650b2097eaba1548a9854229d34589fc4fc27b13c99a44ae248123a02918c8463e31b48c9454a1c30b1849c186085012778bb89ca2e216f0b705b04bf15f0aec5624a61528a8052428f1458a1850047b334a129194746383121868c3060c30127a8bcc5e26ef1760b8c9c42cc35f8ae056c4b1157923c4fa27c13d09a4cc625e1141d, ⟨listed 1 0xf5, listed 31 0x4ae55238ec72250d8641a02f378bbdd8e771b8998bf5c2d962af479f4f87a3498cbc28, [(103822, 6), (99448, 3), (80833, 5), (70605, 3), (69921, 11), (65552, 2), (62549, 6), (40374, 5), (11751, 2)]⟩, true⟩)
           else
             (109285, ⟨preview 1715 65 0x117810023f11708a0189584a42510625912208f8189584942351190413789b04c24560826712f0222f096c48a24211d0512e89504a40c4d60451648713f89f84e626f0c49014391fc4e025411b88c438a404dc26b12f09544a024b1208814b8a504f627a139051480a204ee26613008e830a2450227e13989a84d025c0e2a214e0a5850628013289844be25911c8a1530a8c5242771319154478236102ae13889a84aa24b0a29814b925051e25611f0615b8a8092829214289d84881c56229f14f0a208cc25d12808c840aec5724b11530a8853429213389984c2285822be25c8accd622ad14c0a304d246722f09744a82511c4b31570ab094229c1478a3891227a13589784b024c1a6ca15d8ae496c2ad1538a9494249c1488a2450a28023e09d04d8411942c515b0acc54629714789f88f826412b0b1690b449944c514a8a304fe27b13b09b84a62c5aa2d42689b405922c615c0ad45622b01578a7c52228b145095480b5c5a46d12680b345962c425a8ac855c48a13c09a86936c9ae2d42680b2497c2b61520a8854229514189f04a22271e4dd16d8b385902be15d0adc56a2b21568a9494829b2470a08478409c22d816b0b4457e4ba352125c51c28b13b89c44dc2691c2df16d8abc52e29314812384e826412e09584a422a1a6e717213485964c815e0a6092e4932450a2050e2541a2e716b8b485a22c81620b085684af1530a8053c8981450a0c90027a13b89a44ca25f12a91504a624812008e4d8bb11c22d4166931056a2af250126052448013f91dc8cc465132098c8a6485e22e617123845b62d91688b1c98c2bb15b8ad09602ab24e8a6c53429814a0a3050827513321948c62551269b4708b7c5922c61580ab854849d14591cc4e426813289748aa24b204ea2728b845bc2d51640b1c5802ba1558a6c50a27323909b8470235222fa47c8be09ea2ea1728b7c9bc2d8167931c56a2a61510a2451067312809304942471219637c93e05ec4f517813b45d64cc15f929850027322608b0713f95fa4f92768b885b42d61688b345982c716292fc56a2b01578a084fc26912e1930a94045fc8fd27d0be45ea2f31780b985b84da1690b3c99a2c125c12d45664b015592084f826a1191837fa3f49f42eb1748b9cdcc2e116e93705b22cc1640b0857c2bd15c1ac054c2a314d8a4c51c68213a89c04de23f3830527f8bdc5e82f02758ba8dcc2e026c8b4c5924c81630ad05622a73518a7853a4931490a3c4f2254323031808bfc9e84e82700b785b66c82630b005582a93518a70d2628214089c84c8506104ff17f0be85d02e716e136c5a24c515e8ad454c69f14e927092a28b13e89ac47c5461e70718293e89f02f627893c05d42e52700b545a82cf1658b2458a4c015c12b45582a9152127cd3829914b0a544e226c135090101440a0e50617e8be05e62f21788bc05d26e81700b009702ad1540a7c93228b13f09f44e026f135981892c406143071830c106062ff17e0bec5e82ec2740b785a82d226793345986b815a8ac49406991480a1c4e42712378920f1458a24510284141ca0630117d13e45ea2ed17493a05ca2d916b0b3c99c2cd1608ae51702b61591ac455a4ab1528a8c5422a014e0a5c92027b13c89d528c6062c311188143861090727e0be45f02f227693a45cc2df16d8b385986b12558a2c50c28113689a04bc68a3431928a8c386163091838c186082fd27e0be89e42e72730b8c5b04d7166a3305962be15e12bc54629524089fc47e74a3c51d38d0c546285091818bd45d82e42718b5c59e4cc1648abc5484a314f89dc4e82661301748ea46861c7091828c0860230017d8be8dea2f11748b9c5c44df16c8b309922c515e8aec53a29c14c09eccee47413509a04b0235115211908c80a3a30f186a4246102ff17f1bd45e42f02710b845be2d82668b1c5802b71558a8052c2912478a1850a27a33b8998c6a7c646521290247460c4ff1768bb05bc4d816a0b4c59a2ca1648b085762b825b8ab454a4a0147895089623511a08b4e1c8463e31d28b8c4c61250618193b05d02e51710b64db02d71628b105804bb15a8a9894a29d24b0a4491c28813e099c4c4258125a01938c9064431c18c8c5ca2630e17a8bd05de2ea1720b745b62da46c0b4c9802be25e8ae855229814b0a385022661299d, ⟨listed 1 0xbd, listed 31 0x49e49228e4662f1388439f6f57a3bdd4e972375b6da6c34d80be5d2a5309647204cc53, [(106466, 3), (99099, 3), (95453, 3), (90432, 2), (76688, 2), (66292, 2), (57125, 18), (27566, 5)]⟩, true⟩)
       else
         if i < 45 then
           if i < 44 then
             (109381, ⟨preview 1619 69 0x11981002530226012d090446a10009984c62611200413999a08c625722a092c4641c4f626b334198c4a84530c47a23599a08a825312208c445e204fe27a13489608a623d11a871428a0c4f027212088b830a1cd0a27d135094c88222a0e2851330978c822290a28413389481927050a28023e89784a82350e4a114f92004fa27913a092448c240122a61508a44d0027e23a09503927051827511b041508a7052a27c12d89584a825112508f0472232182a81500a6852c28113a91c08ae245122ad1548a9c92c27213809bc4c025f12b894c46c305722b42568a3c4dc26133008f841af09722af15112785382981468a2050e2721300974c7e3855229e24e0a284ce26513218fc46c234142c215f8aec5742b42521a7050e28613909ac48023f31b0e25d0ac055e2a414f926491c28d24389b08d026412c8954476236116112588ab45582991498a4451e28e3438a108ec26812c10d47133c59c2c315e12c455229a14189d84c826312b89484848351e2cf3670b2057229d14d91908b8457126091086a305a62d11670b309882aa150926c52427013789708b62471c6d62698b2c5882c21558a7851828813d097c4b625211e8e26b0b545982b62588a284f225910ade16d8b5859c2c115f8ac455c29214409b858b7c9bc4d625f0af45742a814389ac8c445f12d8c1700b785aa4d01670afc57c2bb156929854869814a89bc4d4262330897c4bc253125151710b6c5b42d02640ae45702b0153128c53a69834a8a244f8461130096889423d284db2640b149764b91558a8c53c29814a925050627813609884c225d12a992848623f11d1616d0b54d902bf15d8ac455049824a0a304f42712310968713bc5d42e51718b889b42c71598abc54828013b09784b2250124901790bb0dd42db36d0b085822b41580aa855229f14e12605244801341160482240118951771ba85c82e01688b3c5962c015f8acc54629924c12584c425812788bc90bdc5ec2e516f8b505842b61590ab453e49714b0a404de2541e2f827b0ba85d22e616e0b3c5942bc15d92d85682b02568a9852e49613f89a84ac25112708b8b8bdc5bc2d916c0b34d942c81638b14d5a4a614a0a4851828113a09b44b4485f82fa17c8be09ea2f227023645aa2d41698b285604ae3530a8c532279236898c4a45460230017a93c85c04d926a13285862c2157229854a29a14c0a5c51c28913f89b04d22672c30228094005fe2ef1760b985b62d91670b249842b71520a789344971488a404d624a12309004706060c3032810bf89de4ec2730b8c5c42df16a8b4496e6af2538a3451826012b1100a0c1c60a70327f0bdc5e06ef1758ba85bc2d9169931c57c2bc35b8ad095e2ac1538a8c53264011f981818bfc5f68ef17493645aa2c9164131c5824c015c0ad85604af3538a8851627713b11c44725c60430017f0be45f02f6279abbc5c62dd16d0b589922c51600af85782a714d0a6451847723a09c44d82573430d2810c04a002fb27b8bd05e62f01710b8459e6c9163131457e4be15b8ac454829614a0a4451627413709904b62493a30f2850c2460a7023800be05ee2f61720b605aa2d22678b391922c835f0ab893829b14b922850027913989344787062030a17993545a8ac925f8aec56629f14e0a6851e28a13a09744a424e1251328c0c5c6122fe17d0bd45e42ed1708b4859e2cd6648afc5742b815b8ab854e29514109644ac5d23031017e0bcc5de2e816d0b39d922b914b89e44ec2731c31948c0c5462470427e0be45ec4ef1748b7c5a62b61518a4051628913f89bc4b45064031d28dac6061650427c93d85e22e3270937c5bc2da2698b245882bd15a8abc94c2a53448a1450027e13809a44ca26112e1f290146de3031718b0c486082fa1782b845c08df16e8b58da64c91640b189882c115b0a9894a2a334489cc4dc25f12d096446a7ca4652218f8c60a283131850c20a082f31740b98dc24e016f93591a64c61578a8052688913f11e44aa2471199b1918c88a4071f18e146ca303142898c4061a30b1848c0c9f24f31758b88dc26e016f0b5c5aa2cf1648b145542a81530a8453229514a0a3051048514109e44ec263130894046c228583271930c94a4432018f8c6c6082fd17c8bdc5e42e94708b705a82cb15d0a7052228513d09908c2229325241918c74a2e3142869c306163091838c0c6022fa27b8bd09e44f12780bbc5d42e31710b7c5ac2ae1568a985482941480a3451427613709a04be23e11926, ⟨listed 5 0x1248bc35e2f0, listed 35 0x4b253238ec52190b84c1e07017d3dde8f277ba9c6e26fb595cad53291289046a28ec6e3417c7c32, [(110902, 2), (108504, 2), (103822, 5), (87794, 5), (82055, 3), (75000, 6), (72519, 3), (24967, 3), (22837, 3)]⟩, true⟩)
           else
             (109475, ⟨preview 1525 73 0x89c080127891848623f11c05129893410013109584a02400825b12a021368123c09ac4aa0c4f667813a09484a02481168714091f48de26d13608f830a1c4fa47413789908b62590e28814109d04ba25b0a28f13e89c44d22631238613f89d44ce265126051460a244f226812b8514c92584b6255127112830a5852829213909b849422f0e2a42510a6c52a290134092038a68526291143921450027913b91a04a024712108b868a945442922438a149002760e2b014a0a1850227b23b09a038a7c51828224089c84ac2270e2a91530a8854229d14d926451027613a09c04d225c1260e15c0ad85642ae1538a9453e2991458a008fc26f13509144883c5762b31578aac5502a11500a3c4fc27a13309784a44481c2bc15a0a9894229c14c0a5c9262901309178490305802be15c8ae056c4a6152124c51c27c32408dc4683457e4b61539a9893a29213e91f08e2248142c525f8af89662ac1540a9454229d138898458b345862c215e8af05662af14c8a3c51827713a09a048c2341e2d016212f45746b324c0a2050625b12b09384642311a6cf1660b20d7a2b31548a6052228213609a458b5c5a64cf1608ae854e2a014e0a5852429013799a44be25e11d08d088b3c59a2cc165930455a4a71530a8c94049713f09e04ec26922c18d0466485ba2dc1690b245862c215a12b494c29b14d125c52228c14591ec4e227013509604ac24511a1716d8b445a02cb1620ae056a2a814e0a6491e28e2430a004f6276126091847c23d284d01628b005782b01578ab855a2a91520a6c51e2881430a104fc27c13409944be511ca2dc15b8ad4d5e2ab15009b04cc26212c892848c2441160f1749b945b62d51688b2c5924c41600af096e2b32590abc5522971480a384ea27413989c04da46212889404866c5ce6e51719b785a44d1265932458a2c41590aac9204812288930886230242e51711b78dba2cc3658b005722ad1550a9053e2963480a1850227d13c89d84e865112388d8b8bb05d64e426f8b789ba2c415f0ae05642a8252127c90e26a11488a088bcc5da2ea1720b805be2dd16e1368db24ce16312e056a2b315892b85582a71501a6c92c2871318934c93a09c04dc16d13645a22d01670b305682ae2560aac94e69b14b0a5451828514009b8468589f02f31760ba09be6dc16c93445962ca1610b0057c2bd15b0ab51588a714d8a5090027c2c2f927c13c05c22df16f0b6c5aa2ce1668b2055c8ac1538a7853a29a24a0a2c50c28514109f84f426a11f1a27c9be05ea2f117813545962c61620aec54049e14b0a3c4fa27523508f4476232284fd2700b705b62da2680b249902c715e8af056c2b514f8a704da26613008d0c6450a022fd17c8bd45e62f21758b949c22e026e0b4c5a02cc1640b045704b625a8ab454c49c14712284ec27412f091c4642253c4fd17b13c45de2ec1730b8c5c42e116c8b5c5a82cb16293045766b835a8a4c51448724091f08f047613689a04ca25f12c8948f8bfc5fc2fa17b8bc45ce4e62718b309962b815ba2d45682a81528a3850e28123e09ec4f0270137090847268a1250127f0bcc5e44f11760b94dc62e116f93785b62ca1620b0057e2bb2540a6452627d33709a44b223f3430c1850c045ec4f31780bb89d22e216f136c5a22a51448a2090227a13708989942ca144f637993c05de2eb1748b905c22ce1648b205722ad1530a6451828b1418a048f427912b89344722313650f1859c28612504181b3dd1e02ed27493909c44dd16b0b485982cb35e0a8453028624199e84e0267132117c4ba44d11f1e2898c3c61a3071820c095ee2f51780ba89d02e61718b889ba2dc16d93489982c51600af49782bb15912a854c29f14a0a4c51a883137097c4ae24311c253898c18e0850247b93d45e22ee17693a85d06e23690b445782aa150928053c28e14189ec49a5c62c30b1838c1060670237d0be45f06f717b0bd09da2ec2730b891a42cb16112f85702b615a8ab45564a014b0a2450e26b134099048c2454451618a94206024fa37b93d09d82e61720b619a42c015f0ae496c2ae1540a9c4fa276137095847460a363131861428a1030217f0be85f02f737313909ac2d56690b245902c115f8adc54029c14809dc4c625e12c1b38f147463831b1870c2ca1450227d13b45d62ea1741b985b04d716b0b409922c515e0ae496e4b11550a985462a11310924f147863a51c18c9c48a1c3071768bb05c82e016f0b6c5ae2cc1630b0c9802b11558a889422a014f89d04de26a12688a8e8c8864031e3890c3c61830417f0bc85d64e41708b685b04c31600aa054a2a314a0a2c8e826912288e84662323631218714286024fe1769b905c44e116e8b291922c615f8ae05542a41510a4851428724009f04b2606363102879c38a1630a2808be85e82e84721b845b24d816b9b2458e2c115f0ad05602ac14e0a6450a280135115ce0c9062e3141888c3ce1c30b1830c145f82e216e13651b04c92638afc56e2a624f126452e292144096c4ae233363221908c4861430927e13e85ea2eb36c0b5059a2c91500a7853a29b24b89fc4f027413809a84c24571249a, ⟨0, listed 30 0x2592290c52250a84bf1f4f575b99b0d466b2d92a04f27536973f9e0e87035184ae49, [(93268, 2), (75934, 3), (64697, 2), (57125, 17), (49871, 2), (9169, 6)]⟩, true⟩)
         else
           if i < 46 then
             (109555, ⟨preview 1445 77 (0x1168898108d44560847c2360443e0224731f08f0189584a624c0624a120820025712308f8454104b22350425212802131897048e0c5062621230314009cc4d223b11c88c8309f48d226712188fc4621850a47d13808f046c1452428d135895848a1452a492148923 <<< 16384 ||| 0x44ea46b131914440a7452c68d13209648a21853228f13c89544882320c2a62508a7452a28713589904ae23e122a7152929054649514409d44c425c123091058aa854829f14b0a3c51428913f89ec4ac24a162a324b1254914288234093438aa054e2a41510a6d12a28f13c09c04d025312388c84603855a2a61528a8c54029924a8a18506478132098449c23a1c4ad2531a9453628a13b09cc4e2267232096c4ae44812188ec792b05562a524509c04d02480e2bc15b0ab04f425f12e096c48c2057629e14c8a5c50e27b13c09d04dc46b132116449e2471c2c615f8ab893c29d14509c44d626812c88fc4623098c4c525e8ae85724b12549a6853229314009fc4d246812388f8c62445922c52600af45702b11580ab49522a314d926852e2961440a104e8267126111c4682312c2c416012c4d522a024d0a3c51648814289d44dc26a13189504a62401159215d8ad455c2a82500a6c4fc47913c09dc4cc26512e895c8a683d204be35d8ac895c29c14211e44ec27213789644a424f125091e07a409a22d02660b149824be15d8ae85722b41530a60504277138099488ec3d219131688b305922c81609afc56c2ab3530a885384952468a3051428113e09e48ea26c132095647a83211488a0d132c9824bf15c12d85622af2558a985482951468a184ea46422a895187a432262de1658b2857e2b935b0ac8d5e2ad355929854429c1490a10506277137092cc7a2392a2e016e8b449984ca15da2c8d5e2a51509a7c50027e13e09d84a6433222e427193805ae2d24688b305962c515b8ad11648af1570ab49586aa154127c52628b14189e04d826312b8924866705ba2da16a134457e4bd1590ab05564aa14f926c52a2941430984490445c42dc26d13485a22cf26592f45682b12560aa853829b137095480ba85c62dd26e1b685ae2d51698b4859a2cb1648ae856a29814491fc4fc27b133195848a589d82e92729b8d5b42cf3668b0c5702b31510a8091228313f91e84f04561279114a0bbc9dc2ec1758ba89d22e51720b8c5c2ada16a0b4059a2c515d9ae89702b51578a6c92e29514a0a004f427513189744ac246118a01788bb8dd66db66d133c5884ba15a0ab45442a114b8a0c4ec3c5d62e61720b745b84db1680b3c98c6c41600ae85704b42590aa454e2a31500a204e426c2c4f71790ba45ce4e216f0b6c5ae2d62630b1057a2b51590ab854c4a014e8a384fa470132898c4b843f1131a17e0bd09de4ea1710b685a46c625e8ae45582aa1520a6852c2912470a1850227113809a48c645c12708fcd0bf45f62f317913bd5dc2ea2740b9cda42d13670b085626aa14f8a6c53229313e19e44f027613a099c4c0254362f8377a3b85d02e416e8b585a44ce1638b045702b715a0ac0d542a31510a5852828f23e11e44d425112789184782373a30217e0be45ee8ee17393789ba2d916a8b3858c2a62528a8053c29c14d09f84f266f134097088c244322f617a13b85c02de16b13385842bd1568a945422902478a2c51028413e99bc4c22571278914ba41860830017c8bdcdec4f417923c45dc4e61728b7cd9c2c52610ae05682ae1538a7051e66f13489804ba25c22789384947861050067b0bd49e46f117313945c02d536a233859a2c115a92a050c27d33d09b44cc25611997285942460e70017d0bdcdec6f126a0b2c58c2be2548aa053a28123d09dc4e2466127090447e2383030c1849c1c60c2fb37b0bd45e22ec1748b889b62d526a132057a2b525692a855228b1438a144f467333309544922293a3102878c2860e50618214086024fe17e93c49de4ec26e8b6cda82d21640ab455429014111cc4de26c12788fcd94406125042810c005fe2fe27e8bdcde22ef3760b74d9c2cd1660b1857c2bb1580abc54c29d14d8a5452227323711b04bc23d11b2018794189fe2f917c0bd45e88f14761ba85ce2d716a934c99c2c51618a0c50027913c09b84d026712e915049c2451161d18b0c386143091830c0c5fa4f417993c09d42e92738b985c22e016f8b6c5b22d31670b1c98c4c52598ac855e29d1480a104c825612a114d11458e223081800bfcde82f01758ba89be2dc166132858c2c115d0adc56a2b31558aa054249c14c8a3091028013a898c4ae2533e9111858c109f84f817793ac5d22e636f8b789b82d41651318d5829c14d0a54510285141091c484606383172888c4061e70e2858c205fc2fd17e0be89f02f33758b851be2d51688b30d8c2bb15c1ab093c48513c09d44a074e3e31d18d8c58a1c70b1850c186004fd17b0bd45cccdf26b935459c2c815d0acc5582a81538a785382971498a4451847c23c09cc4de24611d089d2148063e51d18c0c5061c70027b0bb89cc2e266f8b5c5a62d116792dcd6829f24e0a3851a27c23c99e08e626312588d4eac8464051f18b8c5462430318013fcdec8ee1718b6cda22cd1658ae45702b715b12d056049b2478a2851028323e09e44ee67313789844be25e463233908c706347151898c3861a30c183140ca008ff17d8bd05e28ee1728b849c04da36c0b585aa4d32690b4459c2c91610ad05664ae2568a8853e49b14c0a3c90628023e89e84d826a133915449e24e12632292948c6423152861bfc5e62f21770b889c22e016f0b68db02d416993489a04ce1638b0457c2bd15712b4d4449f14d09f48d425a12a890510c9463e51c18b94546143091808bd09e42f117613805b62d916c0b549a86d21680b305924c415f8ad45662b01511a7c93429914c0a2c51428513689904ae252128093849a2315632818e146062c3131878c2ca142f82768b845ba4d926a9b5059c4cc1620b0457c4b81568a9c54089f14f0a3c51828914409d84e225a12c22), ⟨listed 2 0x230b8, listed 37 0x1288e45a270f85c29f6f8793b5c2dd6cb55a8ce6631182be5aab54ea04fa793a8f46225107638968b04b, [(107597, 3), (94960, 8), (92468, 3), (87337, 5), (76688, 2), (70940, 2), (69000, 3), (61924, 3), (54685, 11), (39941, 4), (30354, 3), (29805, 4), (23793, 3), (6827, 4)]⟩, true⟩)
           else
             (109631, ⟨preview 1369 82 (0x8dc080125890c1093c49a23b0624b11e08c4189684a624e0624511e08e8189904c625c12b89384962320e44e11e08d0199b449a24321e08c4291b44d823d0646d121890047e104f026612c09484a22450c68614111944b6451226092888a23b1228523289584a624c0a48514189fc4f027223388e4460204e626713311784b624d124871470a3051028614209b04d026012f116c4a42c53a48c1458a2850e28213d09cc4ca24d1250b14089c88d8267130097848c23e11c88e046c2c53c28013b89b04c82440c2a31509278d0027833b919048e2342188a24c0a5450067733909644aa24d222890c47823b4188d1530a9454429c14c0 <<< 16384 ||| 0xa2890047212290c4512985422941458a188e4270134999c4c025e12e095068a9c54a296245921890827613789b84da467131096068ad05442972490a1050627343389684ae22b162ac1520a4852228f13e89dccce255126090059af45784ab1528a8854228913f89e84e026222a895068af455627b13c9188484185822bf14e8a6052c28f14712344e625b1298b2638a9451a48823f08bc3131c58c2c435e0aec56a2b41588ab8d542a014f123451027e13888cc88b089784bb15c12d49542a214d8a6050826c12088f046c22e1e2c915e8af11762ae1550a9894a29d14e0a4051a27b13d09a84d025f11d88a098b085802bb35d0ad054a2a314d8a2c50e27613a89b468b34d962c71628b10d764ba155125c50628213c91d84e847213709688932c57a2bb25d0adc5642ae14c0a5c52028a1448a104e426b12488ec88b405982cb2580aac54e48913d11ac4be2591208c16d9b309964ca1600af456c2b11580a8851427f13689a04a03c5982ca1620b089802b325892c095c2ad1528a6052c28713e89ec4f425a1271316b8b4c5a42c915d0ad4d622ae1548a80cf466212d91684a824a202de16a93485a22c51610b005682ac1540a9c93e29c14099e84e0269331097098b909c44de16a1b4859a4c01510a8493e29114389884a4389ce2e21680b285782ba1579a9853c29724b124452027812f096c47623711908c0a0ba05ce6e22700b3c5844bf15f12e85704a61500a5851427f13c89d04d246722d914c876585dc4ed1720b885c02dc16c0b505a42cd1650b1c57e4be35d0adc56a2b11540a9894829d139099c4a663b1131b1758b6c5ae4d32690b409942c445f22e85644a61520a5c51c28414109f04e827313709a04aa252118191790bbc5d22e42718b7c5ba2d42698b3c58c4c415f32e856248e242120850047513509944be24d125193779b905c62d0162b2e856a2a61510a8453a29a1460a2850e68424009d44b424e282ef1760b945c82df168934059e2ce16413145882c325f12ec5722a81520a8093a29c14a8a4452028d14109e48e827012b88f8476231118221770b685b24ce165932058e4c41600af89762aa1530a6853249724692084f4274131897c49423d3181927e0be85e22e816f0b6c9b02d51680b1497c2b715b0ac454829f14e8a7052e2961498a2450a47a13c09dc8e867213609104607c5e62f217313609862bf35b8abc5582a714921c84d625032788c880be49e84f02730b705b62d21678b209888c315c8adc5682b02538a8c53c29c1470a0c8e426412d09644ae64f1259c27c8bdc5ea2f41780bbc5d82e816d0b285886c316093009602ae1540a804fe27c13a099c8a824f12388a84506c5fe2fc17d93c09d02dc36c0b245802b41578aa854c4a5150928052e28a13b89d44d625f12f095047e23a11c9b1838c009fe2fd27d8bb8dd04da26c0b5c5984c015c0aac54a2a335011ec4e627122f894c4a25d2123082828c08a002fe27e93b85d42df16d0b605ac4d51620af496e2b32548a9852a29014409ec4f226c135194c49874a1030517c1bb85d02de16b93585aa2d01648b2057c2bc15c8adc5642ae1558aa85522a8150927850e28613e99c48d825612989150143061230617f8bf85ea2e92730b805b82da16c0b4859a2ca3618b08d644ab14f0a5c52228f2440a10ce22661260900e8c3060a4ff17e0be45e44f01770ba89cc2e51708b6c9a22cb1648b109862b2455925c51027e13b91d84e667113589684b244d12288ed09c44a185041818bf85f42f31780b9cdcc2e416e8b645b02d3168932c9924c82618b0856e2ad4558a6452428f14709e08ec270134097c4ae44d465112820c08dfc2f617a8bb05c22d21660b209842c115e8aa850e27e13a893844e2252a5141888c34e082fe27d13d89ea4ec1758ba05c84e116e8b6459c4c11598ac855249e14d89e08da26b13509984c07062a71428713f45f84fa2710b785ac2d136723045724af1568a9494429e14e0a5c52a2931488a3851428613909b48d625a3c31918c143c61c3071820bf85fa2f33788b889c02d716a8b4cd9c2cc1630b105822b22578a8c54449c14d8a6492e29024709c04de66b13509a447490e343121878c306105052820c045fe2f627913c49d42e71700b785ba4c92638b149822ba15c0ad15642b115692b09442961479a3851a28814009fc4f4476137095c4a625111cab28db46862c30a28294045fa6fc17a8bc85e22ea1740b985c64d51698b309922c71630adcd642af1560aa494c29b2430a0c90427623509984c024e123891130c78636b1a1898c48a143081831c149f82fa17c8be09e42ef1758ba45c84e316f0b751aa2cd1658b145844b715a92c855a2aa153929852a28614109f04e826f13509a44ca46022208c16947863a31a18c8c5ca2650e1858c0c9fa2fc37c93d45d82e53718b885b42d936a8b509a64d01600ae096a4b21578aac5382981468a1c8f826e131991129468a1c30617e9be49ea2f147193889b42d31680b1c5822bc25d9abc54a29d1498a444fe27613008e0c8c8464031c18b14506103051810c049fa2fc27b0bb45bc6da16c0b48d822bb15c0ad85642b11580abc5502a11500a2050026712f896908c9463e51928b145062030a18494215fa2f917b13cc5d22d62690b1d5822bc55a1ac454c29a1498a104e026b1211c1939498a3e31918c1c54a2070a1820c089fa4f827b0bcc5d62e62708b709b62d926b0b445964c8260a2d056248f1468a0c8e826613211584a08ca4e3261918c70a2a30d1859c2861030617f0bf45f64f82798bb85d42e91740b9c5c82e116d9b585942c81630ad51684a014f0a6852e28f14089fc4e827313811b84ac64911d2b), ⟨listed 3 0x455406e, listed 43 0x49e4d238e436170a84419fcfd7dbe1e6ee753a5d0e772385b6d6653218cb75aad1549e4d25d1e8b409fce87338158923a, [(85254, 5), (78424, 3), (75589, 6), (67327, 5), (65921, 3), (40905, 4), (39518, 2), (35467, 2), (28707, 3), (23325, 2), (6384, 5)]⟩, true⟩)
     else
       if i < 50 then
         if i < 48 then
           (109702, ⟨preview 1298 86 (0x444118023220111c0112d011210113309908ac2500846e12b1924474104dc26a13489804ba25b12a992448223d1466a13299748b624c1248920391e84f266a12e88dc289e88f227313188e04461890427f23d19e44de2480c28a1410a048de26b134097c4bc2581290a1448a1c50a0c4fc27a13c895c20a2c90e26012d093044e1892028f2460a1c50a28213408d44682453829a1480a30d02275133897444824938295149120450027412c894849e24e1220b1508a6852c4951480a3450227e13009152126852e49214191f84b425712688b450a8c53e29d14b0a484c8259128090847422f162a014f12745362911448a1850627e13888ec592b8556483133099048022e0e2af3570a344fa27b12c8920466209682b21580aac5542a724f8a484c6459142b7258129c54429f14e0a5451a28714009ec8c625e11e0e15e92dcd602ad1550aa454c4942460a2050a27c13a09a08c425f202b935b8ad05668b01500a7c52828f2460a084c445f12208e8792e85702a71518a7892828e13a090c874289862bd15d0a <<< 16384 ||| 0xac53e28613e89e84f227812b8940c742341188f26112f45722b71578a9853429414211fc4e826f13589844a43c9842c04578a9c54229e14e925052427f13e09dc4e625d128892c47c445902bf15f0af056e4b62578aac5502a624f0a6c53428d13f09ec4ec46a12f89544a42432c2d11660b2c58a4c31608aec56c2af1538a7c5104861410a044e626a13289504a2505a02ca2628b0c55c2ad24f8a4c91028613b89b86135498e2b915a8a5050027e13d0920480229166d51688b3c9982ca2638ae096a2b115109fc4f027112190fc47022a222d81698b489982c41610af85462a01478a2450e284137898049a23f222da1670b205864c215c0a745362902468a28502305bc4dd16d8b505a42d11668b285822bd158927491a48a14312044fc27c13809b44c22591199716e8b645ae4d42688b3899a2c81630b0097a2b73580ab852e29434511f04f6278238097848c5c9c42e016f8b545a66d1165132056a2b415912c054229c24b8a3851a27d23d89c84be24b11b972728b885b84d82698b4059a6c81600af45602a9250927451828b13809944b04c9c42e046e0b605ac8c815b0acc53a28d23b09c44ce24d11b0f1750ba05ce2e627293705ae2d01670b2c58e2be2588ab89562aa14c0a5c4ec26f1310944890241302e91728b905c62e216f13705b42d91650b2058c2b72588aac9544a924b8a00ce646f1350994492248322ea27123185686af3550aa45482941448a1d0e666f127089878bbc5dc6ea1730b605ac2d14630b109862bc15d8ae856a4af1508a4450828314009e48e626811f1817513a05b62d41670b3458c4c416192e896a2b01578a7c53c68314089ec4f427012e89644a4230302f31760bac5d02e016c8b605ae2cc1640b14d882c02510a6c53028a1418a004fa27113589884c025e1231a17793b85ce2dc2660b28d8a8c415f0ac895e2ae1530a8851c27713a09cc4dc269127092c4845c5f44f5177139c5be8dc1688b409946c516092f857a2b925b92bc5522a51508a7c53c263230097c4bc25d1261b17c0bd49dc2e816f13705ac2cf16693185782bb15b8ad05626af2548a345082601249517e8bf09f02f24770bb05d62e917013705982c91630b0056c2b31558a3851028714189fc4bc25512a091847a23311888a8f13cc5dc6e91730b90db82db16c0b549a62c72630ad05522a81520a8053828913f09bc4d42532e2fc1798bb49d82e91698b445902c415f8a7c91228813b89b44b8244223031800be15d82e81729b8c9be2da2690b305922c71628b089782b81588a8153e29a14c12204c625021a1a1820bec5ec2f31791bb09d44e316f8b505a44c916012fc5786ba156aa7c5384981480a384e626e12588f446c434384fb17d0be05ee2ec1750ba49cc2e417193605ae6d4165930057e4ba15a8ad05664ad1550a9c54649f14b0a2850847313409604aa223423052810c009f42f927c13dc5ea2f12780bbc5dc4ec1730b845bc2da16c2b5059c4cc16112e856c4b32550a7c53c48413d89c84ce26623189844722354a3032810bf49f26f81780bac5d44e21700b549a82cc16593245904c61590ab05562a614d0a0c50227913b09c48cc26313109584808061c30d1849c085f62f51710b5cd982c91630b0c5742b615892b05522a22498a3850e28513c09b84d026743309608a22393c5102870bfc9fa4fb27a8bb85d82eb174139c5cc2d91679b305902b71530a6c52e29524989e84ea46713309944c4251125890cf8c4c6243101848c18a084ff17e9be8dea2e91738b905c62e016d133c59c4c71620afc5502a024d8a2c4f8278135199c49844b22388e508c54a2630d1858c14a084fd27d13e15ea2f21780bb89ce2e6272138c5b62c91638b0c5842be15e8af056c2b42500a6052a28c123891087223546314387142c6143031810c005f42f857a9b9cdc62e216e8b409804be35e8adc5662ab2550a9894a2a414d0a4c52229024689dc4e626e12f095d18c64a2e512188943861a30127d13e09c42e11700b7c5b62d51678b385862c025f8af455c2aa1528a8c93c29d24e126852a48d24311dc8bc24c1252418b8c48a1c3073830c0cdf42f31760ba45d06e72708afc9664aa1548a785382981460a1850627933b89d84e8266230895848243c1132118c145c62c3152891c38a0e5061810bf11f44e92738b6c5ac2d31680b209662a72531278936493147923051227c13809a84ce26513089804ae25011e2528e1460e2490e1830bd05dc2e817393885c24e016f936c5b42d41658b045642b0157929854a29b1498a4491a48933811944be45712a091110c786389121880c2860e30217f0bdc9dc2eb27413909c44e026d13609a42ce166132c5782ba15b0ad0d624af1549a98d302951480a3450027013689ac4c6258112a82911484a4031f18c8c386062f36758b9c5c82e126d8b645b04d22670b2058a2c015d8ae456a4b1150926092a29213a11b44c0254120214900c7120e7031801bf45f62ec4758ba0dce2db169a3485a26ce1620af85742b41588aa05444a124d8a6092628614189cc4e225e129892847e8ca48323290147c6303151898c48e0e3041818c086024fd17c93d85e42f11769bac9d02e716aa3489a22cb16393109742b315712a05484a214d8a4c4aa23d4c32418f8c7062c30e285141ca0c5042810bfc5fa2f62798bb89da4eb3740b985bc2da3688b2458c6ba1550a6452a4931488a4051847913809b84d825a123a61910c84a3e71618a8c3c6143071830c0c9fe8f3175a3a05c02d616a0b1c96629734989fc4f2272135895049222a3852a1921484e3e51918b0c24de62ec1729b805aa4d42678b0c5682b34580ab053c69d14e12284b64541211a), ⟨listed 5 0x12a8cb819e8a, listed 27 0x4ae49218fc5a27097c3d1e6ec72b7daad461ad166b0562793a9c4696ca842, [(110368, 3), (92468, 2), (75589, 2), (72519, 2), (68765, 5), (60788, 2), (38147, 8), (29805, 5), (24135, 2)]⟩, true⟩)
         else
           if i < 49 then
             (109764, ⟨preview 1236 90 (0x4340223d11b10d01888c088e446a084ac2400425822888e41919c4cc26513109444962430e26a333893089644711c8612389108722350827313709784ae108ee45e1260928209e4cee27613a09988c225612090f044c284f8270135099c4ca261130095c4a023c14670232897c8ae2541220614009c04da26b131896044a1c4e846d13009504801450c28313989c44bc25312508fc40a4c4aa23d0629914a924c52229014611e44e026e136096848e3052e69313f89e44e426b12a09244542453c69d14e12284b6454121071501a745302962468a2c51427f13c89b44d026112508e046c3c54a29d14c8a3c91a28123f89ec4c02421168b15389f44f027313909c44a4243102a21450a1c4ce44311f08b04442055429d14c09b04922450c2af15492745384981470a3051428923609a04ca26012b8940484237222aa152125450c27323919b04c4261128914049c2441a29513a09c84e226b134097c48a2371178a15c92e054a2a41518a5892a2921488a208c8261184b935c0adc5522a814f9258504279132092445c2291a2bd35c92dc55e2a314d926050a25c122c215f12f45782bb15a8acc5502a71508a7493629824a0a1050227a23789888b82572a2c31588ac055e4a82538a705322941490a3450c27d13e11e84f027413789644a824d11c162628ab854c4a51502250526287133096c50b305942c51620b0497a4b71528a8d5284881418a004fe27313411984c025d12494163130497e2bd15e0adc5606ad1558a9c54429b14c1250526288136099490afc56c4ad14e9a6cd2849314589ec4e225b1120c1641afc9642ad14f0a6c922290147922c50827a13209584aa3cdaa2ce166932c5862c035f8af456e2b51591abc5562a514a0a444f826d12b88dca0b5c5a82d2168932c5904c315c12c895e2a014f924451628914211f88f827611d943658b1456c6b33590ac455e2ac1558a9854a4a3150927052e29624309f84ee26e12c89184825c5b62d24658af4d664b025312945462a22508a705302931468a2851228614291e04de46e1368975092242342d93688 <<< 16384 ||| 0xb345662b01559a8453e28f2448a0c4f0274138919cc92442118921700b69da22cf2668b085802b2154127c532490145899c4c66493211126d13495a24d01630b109802aa1509a7c52028f14009fc4e826f231992490b8c5c02d726b1348da22d02660b289886c015c0ad85624aa2500a6052a27213209848b8257123982700b78db62da16c93585a66d13680b305782af1568a8854029924a0a4890828114009c04b825811b08a4d23a45cc6db36d2b445a02ce1648b1457c2b51598ac45502a72510a6c9284911438a1450847913089744b6689d22e216e0b6cdb42d816892f45702af152124490827913b89c44c466112c88a0a0bb05d46e91728b805942c015e8aa453e6911470a148d026112188f44742311151416f13685982c715f92e45682aa2540a9c54a4a214b0a3c51047c13c89e04d025f1260908b0bcc9d02da16c8b605a82d02668b285926c71618b085742b94588aac5502a214e0a4051a28c23e09ec8f227613389844a425012408c908bd05d02e61708b809b22d72678b345984ca1638adcd624b01570ab45584a824c0a204fc25312688d0c8bd8dea2f01779b949c24de46c8b605a08cf15f0af49764b125812b453029114109c44d826412f0970478230362f82761394dc22de16d0b64da04cf3650b2458e2c516212f49762b92588aac5542a71468a1c50827e33d89e84cc45c3a2f717a0bc85da2ec1750ba05cc2e51700b745ae2d21688b409942c135ea2ec56e2b414f0a7053648d14491ec4de26d32e094c48e809e84f237793b45d64df56e8b6459c2ca15e0aec5722b51580ab851048423d89d44e026723091684a022f342fb27d13c49de2ea1728b7cdba2db16c134499c4cc1658b1c9722ab2530a945402902470a1050467b13a09b04cc26112f096849c2454230017f13ec5f42f747a0bcc5e44f11780bbc5dc2e816f13749b22d13670b3057e2b71578aa894c4a51518a8893449014709dc8c245e12e08e046822e4a2f637a0bb49d04dd16e0b645ac2cf1658b2898e4c516212fc57c2bb1598ac495e4aa2510a684fa474139198445e705fc2fc17d93d05e62f21770b809b84d92648b1c58a6aa3510a30512274137096449623a2c30327e13ec5f42f817a13c85d64e436c9b305924c31610afc4f424912408b845650a123081838c18e0a50027f1bf05f22f317823b8dcc2e426dab649a04cc1650b191864bf15f0ae45662b21540a8c5364971488a104ea26311c08bd22428a0c7051810c005fc2fd2790bbcddc4e616e8b705b6ad916823305964c7162930cd5a2aa1538a9854249e24d8a5c52429014509cccde26012e091888223c11898bd4942c6123083828c0c5f84f237813b85d82e61728b8c5c24dd36d13545a46cc1640b1c5822c015f12d85684b025692ac9544a71500a78d3629423789ac4ca460120890045e22e5630e1868c3060c4f02770ba85d04e31711b689ac2d516993485a28cc1630ad85642b01568aac5506a71530a7453028814089e04de26e13391784b624832098b939434a0c30317e0bec5ec2f01748b985b42d916b0b3d5982ca2630b0c57c2bc2550a8c94229f13e89d84e825e12e116c484c4111d88e845c886124fb37b0bc45da2ec1718b6c59c4ca3630b1456a2b41550a9c54a4a21508a6c5242881410a044f827813b91d04e024d124190447e8461e30c2850c186022ff17e1bd85ea2ef2768b605a42d03678b3057c4bc1560aa45502a21500a7c53828a14189e8ce82561280904460229443144850c246044fd17d8bc8dda2e616e13685ac2d12678b1097c4bc2598ab495229614a898446a6062a5141898c45a145092810c005fc2fd27d93e85f22f617a13cc5d62e81718b685b02cf2620b0897e2bd15b8ad89664ad1500a68512280133097c4bc2581272738a8c3c61a70a27d0bd49e84f317613ac5cc2d71698b485a02cb25f92f45686b31538a404fc27713889ac4c825912888f04467c62c71518a0c44a1e30927f0bf4df42f21770b809ba4d12670b205822bc25b0ab854049e13d099c4aa4491199b18c245462670f18313f91fa2f717a8bcc5d82df16e8b611a22ce1630b089824bc25c0ad85602ac1550a7851c48c1450a0850027d13e09e04e026e13089484924385031f18eac546243101860c14608efd17c1bdc9ec2f217793b05ca2e416b33445962c7261a3049742b82550a9853248c14312004d646a13289744b2a3811908a93947c62cd151898c4522050b2820c045fc8fd17d0bdc5ec4f11750b989c84dd36c8b5c9aa6d12678b385982c4261b3045764ba15c8ac054429a1498a4051027713709a84726385691f18dbc54628510187142d20850327e8bf09f62f21788bc05d84ea2730b8cdc48dd16e13645ac2d5169a34459e4cc361930457e4b01568aac5502a324d125452228b142120c8ee27613a11c04702336232218f8c686263121880c3060e5061828c1060630117d8bd05dc8ea27113745b22ce165b30cd822b415912a054829814a924c5202851418a004f427833b89d44e026a12a889d594946483212900c6ca3431718a142460c50317f8bdc5dacea1738b88dbe6dd26c8b4899c4cb2618b0857a2b615a8a8092649014492148e8455121241928c88a4232018f0c74a3651618494146002f927b8bcc9daaea4720b8c5c24df1688b145864c225a8ac85602af5499a4051828834289d04c06554891b18b0c546283131880c1c60a30228013f85f04f33778bb05d22e737213845be6de26e0b6459c2bb15d0ad054e2a424c0a5092689014509b04d225d11da62950c9463c31b18c9c60e2830a1831408e002fe27c13bcdc84de16e13645922c2159129c53c29a14c0a5892628814291f84f625c12da1), ⟨listed 5 0x11477b91bc7e, listed 30 0x255258f46e33188541a05007f3e1b8db6cb2584b253a79389a4c2592688429ecb85b, [(98489, 5), (95900, 5), (59112, 3), (58576, 2), (57886, 6), (29510, 2), (9923, 3)]⟩, true⟩)
           else
             (109821, ⟨preview 1179 95 (0x232022340223c11802002531238212808bc109784b424e1228423091784b823811a08b83198445e084dc25912588e82092449022e1158413a898c47022f0827333789804b824622088f046262f1246f13589948c024112008bc45c2050227813789b84ce45e12d8920c8262e1427d13b09d04bc25c22d890988223b11d08b858a2050428113e09e04ee474138093449064111f8c1450a0c4f467412b09404822301148913088d410a2450026612f89784b024e0e29013f09dc4e226b13209644a223c1118a13d099c4aa4491198514f0a3891828a1410a004fa27c13c09c04dc26112909248703c53248c14312004d646a13289744b2a3811908a860a885342931480a204ee26e13508e4c70285502a324d125452228b142120c8ee27613a11c04702331c4a81520a6052a4931480a1450628013d09e0cee27513809a84aa227222a0249924051248523a1154484205602af5499a4051828834289d04c0655142b41538a90930294249a24051426c1348974476305644a714f0a685302962498a2050a47e13d89704b63454449c1478a3050628113f09d84e0268132916c46022c1c4ba1548a7c53846313109844c025f11f08e858ae896a4a91538a9054429d24e0a5451226913189584962441e4b515892b454c29b14c92544d626812c893048a22e1168e1618ae8d6a4b11568a68d2a28413f89f04f625e22c88d04543c98c2c115e0aac53e29d14e225452424f148c616112f05742b2153127493829414589a4ccc44e11b8e2630af89702b51580a9054429e14c0a5452028114009f84f827b23309884c025612709204885c9982c41608afc5702b415912c055a2ac1550aa493c29c14d8a4492028a14109e04ee26f133118048023e342cc16593105842be15d0ad8d642af35692a454e2a61520a7cd3c49b14c11f88e62711260918470605a04cc1638afc5702b43590ab494e4a614d0a5c51248714189f88f627713989b84d226611e171689340d982c91630b045726a61508a2050e28514089ec4f467313691a447e222282d7167a3305942c215f8af05702b61550a9c5248872408a008f4273120121690b385922c025e0aa0d4829814b921c4ee26e13609904c025b12a094848a238282db16d135099a6ca1638b0c57a4a41518a8053e29c144921c8ee26b12e89544942462a2dc26d0b585a84d02668b309942c915d0adc56a6b21540a985482a224e0a58528293147aa1c4fc2731388964d8b809b86da16a8b405944b21568a5490e47513209884ac2371e4e016f9b6059c2cc1640adc5682b22500a2850e28413f89dc8ea25312808ec4602291141616f1364db04d72680b3cd982cb26412f45782ae1528a8053629913f09e44e425f1278920474236302e41710b64db02d71680b305862bd25e0aecd724ae1550a8853e49724b0a4051848b1428a0c8fe47213589a44a824d3a4db166930c5744b93570a9054229b14c0a5d12c28f146923051628614021fc4f625b2a2e927313951c22dd16d93345966c315f22e595c4a614c925891648633f89f84e62711360978cb6257324e927413985ca2e33708b4c9a42d01678b309962ca4619a <<< 16384 ||| 0xe4566cae1568a9853629844b0a4451e67a13b89c88d825b11f1e3778bb49d02e7270a34859a8cb45c8ac855e2ae1538a8d12c29023d099047e23c284f127813bc5dc8ea1748b885c22dd16d8b605ae2d32690b311962c91640af55728b225312945442a154b0a5051e28c1448a1c4fa27a13289584aa2522228909393c45e02ef2770bb05d66ea1700b705a84cd1620b0457c2b52590aac54c2a514d0a60928292148923050a25912288dc46a789de4ea2701370da82d016693105702b31590ab053c49834a099c49e449e26ef2768ba89d26dc16b93545a82d12680b3cd986c415d92bc5546981498a4051a28c2428a044e024c2251b178a3bc9dcaed1760ba45be2de16ea3705aa4d4468133c59c4cc162a3105864bb15c12d85644af2550aa053e29b249923450a28313b899c89824a11c08d44669c5f04f14771bb4dd62e52720b889bcadc16ca34099c2cc163130c5742b61560aac54e49f24e9a5d12628614109ec4e4268231095d01bf45f66f117793b95da4eb17423905b02d6169ab409966c315d8abc5524a71510a745344971498a3851a4861420a0c90427723909884be25512989044722344e2fd17c93e0ddc8ed2760bac5d42e72721b84daa2d2368b34059c2cc1658b1857a2ba1599a9c94c2972470a144fa276137117c4b623f4230117f0be85f02f25768bb09c22da36a934c9a2ed01678aec9742b41530a5052488e13e09e04ce22f1169a3818c08a024fc17b93d85e88f227613849c02df16a934c9a30d02678b1c58c2c516092ecd742b8157929852b08e1460a084fe25912b113c4902254890317e0be45f02f64790bb85d22e81730b945c06dd26a1b4c5a42ce1668af857a6bb25c12bc5528a614d0a6052288e1458a0c8fe47e13c89944bc25d129893c49823f11e08e8450b060e3011791bbc5d84e51711b749b48d41688b405902c726193051762ae1530a70934292248923851a28914209f84ea22d3c30027f8bd85ea2f427893bc9ce6e51720b805ba2da26a0b3c58a2c3260aaec536a9a149924912228e24492104d82651320938498232423081821c0c5fe4f51798bc55de4e72731374db42d816a8b485902c615e926852a2946488a4051628a1439a104fe27212d193848c23b423092840c14a0850337f8bd89e66ef1770bb05cc4db16d0b5c9aa4d23630afc5764b11570a6c5344912450a084fa27723709b049c44612008ad18c30a127083830c0c5fe2f917b8bc85de4ec1740b745b66d736a8b445966c616192fc57a2b81588ac055e2ac34e8a50d1428313a91b88d826613289804b425732318b548c3ca187062820c051fe4fd47b13bc5bc4db16b93485982c71608ae456e2a124e8a4911428612d893c49024011b90b4e9c48e1830a1849c1860850128013fd1fa6f61748b945ba2d61690b145862be25c8ae096e4b2153928113a2982498a4491228013a89bc4aa64411d08d445a9962430e586141c6002ff27e8be49ec2e62701b685b26d616a0b4c5a24cf2660b2498a2c42618b009642af1518a80d3a4932450a248ea26912d8944494644114a75890c44a1cb0c285241c60c50017b0ba09c02de36d0b605ac2cf1660b205844c015e0ae45562a154e923c51427733a89b44d426813111844b824412108f04709ca2230f3870c346145072830bf85fa4fa1798bc05d42e61720b84dc02df16d0b5c99e2ce2660b249902bd15b12d05622a714e8a6c53428f1468a309142871430a150ea274130890c472b4a3030b2851420e0e70618013f45f46f32730b8c9be2d336793385882bc25d8ad055e2ac1540a9491a4791258918e0c64e30317289144461e308483a4186062f61798bb49c62dd1690b285924c115f12ec9724b51570aac54e2a414d0a6051828b14399f44f2266122890c44e98a2e5141890c44a0630217f8bec5d82e916f0b605ae2cc46513105862c115f8af05742b945a927c93c49a1440a1090487d13c09b04d025311ba318f0c746303141899444a144ff2788bb45cc2e016a13289884c31610b0057c4ba35a8acc55c2a714f8a7851c28d24222088fa26212a08f486e233115089930c706325151878c28a1230227e8bc45e02ee1748b6c5b42ca1609ae855068224009ec4e426a13189788a824031b9c1908c7462c3151880c30a122fd17b8ba89cc4e41700b751b62d316192f05622ad2548a8c52c2951420a0089a6ca4452138b0c4c62230b1850c20a0c30418114045f84ef1730b909c04db36b934c58e4c42618af05764b1154a24051e28914312108fe26e13509884c224d11da71921c8863c716288942c60c5021809bf05f42ef1728b705b68d74698b445a04cf1668b205882c11600afc5742b4354928854229e3481a084fe47b23c91d08d826812b29191a48864231f28f1474a2a3131878c3061430517e13ec5ea4f32768b7c5bc2d926b8b4c9a02cf2670b2c5784ba15b8ad91682b31561aa454c2a42510a6c5308952480a18d0427b13d09e48ea274136096449a239117b5292148c63a31b18c8c6062c5151870c2060630228093ec5f42f717b0bd05e62f11778bb85da2e92740b945c88de16c0b545a44cf2670afc5724b42570a8d12a2912480a285102851410a004fc47913a91d08b224711b08cc452dc64e5243919474a305171889c0ca0430117f93e85f04f127813a45d06e326f93785b82d656a8b405842c025e12e45702b415912b854829814b92545264913480a2c90427b33c91d44d426422e21644b024a123332950ca46505271931c9164631a18b9450a1270328093fcdf42f63788bc0dc64df16f1b595aa2cb16092f05746b91568ab05564a414e0a545288901419a084f047113809704b2458129114448622811231), ⟨listed 7 0x4ae55238a38ce251, listed 50 0x2532893c9a491a8cc5e130380bfdfafa7b3c5e0e66fb79acd565b1582be5e2ed74b956ab156a44fa712a944820d047838170b2582910c5024, [(105825, 3), (104549, 11), (96433, 2), (85655, 9), (82055, 11), (78424, 2), (64697, 2), (60302, 3), (55803, 6), (55141, 2), (46968, 2), (43703, 2), (42666, 2), (30595, 2), (24967, 18), (20783, 3)]⟩, true⟩)
       else
         if i < 52 then
           if i < 51 then
             (109871, ⟨preview 1129 99 (0x11b8111d88c04522280824811d08d81893408032d895c1096c47c084c823f11e0313289584aa25222289083096448a23711a84133893c109c049844a06277133913049423811a88cc389ec4e4268231095c28a1050648213b91c84c425f12a894c48223911a0c14289f44ec26e22f896c47e1c4f827813388bc45a1611c28c14109fc4b2256227892044a2452288e1458a0c8fe47e13c89944bc25d129893c49823f11e08e8450445244912470a3451228413f09d445a245264924488a3891248413609944c824e12608c86126852a2946488a4051628a1439a104fe27212d193848c23b1e29b14d124491428213e89dc8dc26c127111848022b1a69d14a1a2850627523711b04cc26513009684ae6463168e150927452488a143096c49e24812008dc85a2c54e4a044e8a609262912448a004ea26f12a99104742351168f1518a80d3a4932450a248ea26912d89444946441148d1558a8553a48f14509dccea26d13509a04c446112e091048423c11c111538a7453629a1478a3451848a1438a1850a87513a0984486239202af1560aa054a48d23c892c48c2096a2ae1558a9c54829a14c0a3051628733e89e44cc245121889c822d493e49e24d0a2050848243e89e04d826812988dc692e8d6a2b31570a9c53e29e1470a3490888223e89884a823d21b88cc454226266ba1541a0890027b13909a84c625e22a0900c6e309782b115692a454629614a8a1050044d142bc15d92c45528901478a2450c48423f89b84d42621308934476405882c11600afc5742b4354928854229e3481a084fe47b23c91d08d826812b1315e12e856e2b645a0acc5586a91530a9094429b14c225492028634109ec4f427923a89d04d825912688e445e6c57e2b925a12b854689514892405142881428a0850027e23c89d48e845912388d84662292c2c216012f09722b815a0ac895c2a414c0a5c92a2932489a4051648213d99e48ea26a13211710b22581250918d8b2c5824bc15d1ae455a2ac155929053829514a224050668213c11c44e025c12c91604a445112188a04486859a2ca2628b1097c4bb1588aa493e299548120c4e627112a894449a445a42c515f0aec9742b3150928053e49924c0a4592068313e91cc4ca2591290914a13449962ca25f0ae85622aa15022645302921468a2c51228023e89a04c625e12a088ca8b585a22cb2650b1c58c2c51590ab454c2a5150a26452228e24209e84ec26c13111784b62391109836513185842bd15e0adc5682b12531a9454828414089fc4fc278135095c49823f1189556d0b449824bc15c8ad85522a52508a7c53a29c14d89e84ea27113699a848c23c11d9526d0b4c59c2ca1610b0457a2ab1510a8493a29014289fc4e647113709a847c2381139536f8b745b44d926a9b445a04ce1658b245902b815b8ad054e2a424f0a5c52c28f14109e44de267231098048c22c386e216f0b709b42d916a93509a22cc36593205862bf15d8ad85544a83538a949482a314f8a7853469914a8a404d8467131095c49244622008e046c2254a4e226c8b605ac2d41690b445a04cf1658b0096c2ae2568aa0d4e2a014e126452228b14209e84e8272333893089244011d9e1710b789a02cf166132cd802b815b92b895a2a9254128093c49c14c924450c47d12d092c49424211d08dcd13745aa6c025b8abc5582a7152928c53c28f1450a1c50a28313e91e04ee273136917889624411e1836f8b745b22c81630ae05602a41518a8853449914c0a3890a28113c09a88bc4c5d62ea1728b8c5c22e066f9b745b64da26c8b589a82d11658b1c98c2c015f8ae4542299142120450027e13589a0486749dc2ed17313811be2dd16d0b5c5a82d31650b0c9802b815b1ac85582a81520a5c5282913470a2c51248023f09c04c62461151f278937cdba4da167931c58c2c51611b0057e4b835b8ad49642ad252128453a29a149924452068e2459a004fe27c13909ac4d025512908bd10bc45da2e216e8b445982c72628ae896e6b52590ac455e2ab1518a8453c28f1470a1c50c254129914849e248362f31790bac5d22e026e8b6c5b02d31651b1457c2b715a92c495e2ad153129513829414612185084821318970486709e64f217513a45d02e71710b785a04ce3650b185802b41538a9453c69c1478a084f647a13b <<< 16384 ||| 0x9a04ba2511191b17b8bbc5c22dd16d0b605a42ce1661b2898c4c32538a9894a2a324f127052c48f144120850047b23d09e04c22471171d17b0bcc5e22ea3748b9c5cc2e426d2b609a42c81618b045782b8154128c54269e14e126c53029724b1a3c8f0272138099c8c025312909404908c5f22f817b8bd09d44e927393985ca6d816b8b4c5964c83638b1457c2bb15a0ac494829f24e0a6c93049414689f0cf027723909c44de262130097c4ae24c1212757e8bf09dc4ec17493945b82db26c0b589a62ce2638b1056a2b31568aad14869814a0a4452048d2448a204fe26a13309944b824711e08dd10bf95fa4fc17a0bc85dc4ec17313605926c81638b1457a2ba15b0ad05642a72520a7451e28a24489e04e427112a893c49024621e08c045c223470fd37d13d89e82f117793b8dd84e536c0b545a04c82628b0c5702ad154929c54a49e14c923c50227b23b89b44c626112e094c496241111221820c00dfa6fa47b0bcc9e46ef1769ba45ca2e326f0b751b02d1364932058c2c015d92d454249e24c8a4051228813f09e04ee274133897c4bc8ca002fd27e0be89f26f61790bc05de4e91738b905c42de16e1b689a64d22688b405944c91610afc57c2bd15c0ad49682a61518a7453469914b8a4492028f14191f84f647a23a8974476b5a0e30217f9bf45f82f917c23d85e84f21748b805be4de26d0b545a82d316913405922c625f92f85722b715a0ac094649d144a1f84f427513509984b42513268924486a46107071820c015fa8fc27c0bbc5dc4ec1741b9c5ca2e226f8b685b04d12668b30d924c72631af85784b915c12dc54a2a41508a7853829a1470a2890227e1319134462227543092838c1860a30127e93f05f42f917a9bd05e42f11761b9c5c04da16c8b4459e2cd1648b1c5822bd1568aa85502a31498a2050247f12a094849a9060e3031800bf09f44f527a0bcc9e24f01768b9c5b66d926893345862be15b0ad09462a114a0a184fe27b132094c49e2283c50e2868c146084fc37d23d45e84f317813b49c24db16c8b40d9a2c91630acc5642b11568aa453e29713e89d44d626a13111844ae25011c88911944061c30d1850bf85ea6ed2758ba45c28db16b1b549a24b615a8ac093e29b24b8a4c51028514209bc4c268a243111882c3461870b1828c0c60430117d8bac5be2dc46d8b60daa2d11680b1056e2b625a8ac896029d14a922050647313909584aa654129092847823b116a72872c34a1650a1848c20a0650127d8bd45de2e81718b5459e6cd16393105862be1598aa854c2a41508a8052e29113a21cc4ca26112c095cca824e11aa51891c4061d10d1858c28a1050017f1bed1ec4ef1760bac5c82d61680b3899a4cc1630aec5722b13550aa054e4a614a8a2c50e27f23a11cccbc45822b895130c54a2090d1820c005fe6f617a93b09d62e63700b6c5b42d816b8b509a02cd1660b1c9862c125e0ac09582aa14f925850647f13e9978cb285712988e445898e307151880c38a1a5092820bf4df44f61798bbc5d02e237013789a24cd1618af056a2b115612a853c29924b0a4c51248113489844bc65942b892849022e4c31918c1c546183091831c1060630017d93e85ec2f12778bb05ce4e21700b785ba2d916b8b445984c6261ab0057a2ba15a0ac8d622a6151128050226713019784b225812988c558c68a2e51228324105f44f917a8bcc9ce2e626b934c5a02cf1650b195806ba2590ac45602aa2530a9454029a14b8a244e627112f19744a244812388ec45898a3431918b8c4860ad0428193f85f82f917b93d45c82e316f0b685b22d826a134c59c2c81638b10d802be15e1ae85722b515992c094029c14a8a5051c48914119e04e445d1258920488b523e71e28b944461e30d1848c1c60830327f0be0dea2f41790bbc5d22e71700b7c9b44d816a1b4c5a04ce2640b0c9802bf25f0af49786b735a8a7c93829a14c0a2090467823909bc4ba25912510f8452c4a3a31518a2444618509184141ca0c5041801bf89e82f02778bb85d82e82730b5d19c2ca1638b185882c11601af096e4b615a8a5891027f13d89e84f227813a89a44c245d12588f84582265c32128f0c7463631a28a9449a2230f386141860a4ff27d13b89d84e81730b885b82d61670b309942c9264131c9802bd45e12dc56c2b315712a454c4a51508a7853a47f23a89b48d826a234899c4cc25c2258908c7c62c6a52318f0c48e2230c1858bfc5f42f41728b849b84d616a934899c2cb164231c5882c336012f55782bb35b8aa454a2a41500a5c52828b14189ec4ee26c12f896449ea3e11a88b158c9064632018f8c6ca345172890c2861270517d8bd85e64e81730b885b02d41690b4059a2c7261b2f05748b74558a4c50047b13d09d087c22b111241938c98a4051c28d0c64a2e30c185a424a0a3032811bec5f44f62790bc09de2e92741b985c62dd16c8b3c98e6c315f9aec570ab71599ac85602ae1568ab0d562a314f126052a28d13e89f04f047423088c9944a0a4e92018f8c70a3231838b9424610306182a4086026fb5790bbc5dc2eb17313885c04df16f1b745aa2d02678b245906c75619aec56c2b42590abc95c4ad255928c93e49e14d0a6453028b1450a2050c283134098c8c22553288915caca0e4e3221900c6c61c30a1849420608d0228093ccde42ec27593a85d04e61710b845be2dd16d0b645ae8c71622b0c57c2bb25912ac54829f14e926452248613b89c84a445111eac494249c6485232910c7c63c51b18b8c54a265102878c34a145092821c08e0250027f8be49ea2f31791bac5d42e71720b805bc4da2659aac54c2a32508a8052e29424891e88ec47213609444a024311531), ⟨listed 6 0x2210f803fdeacb, listed 47 0x4a24f2491c8a3f1e8dc5e2b1386c2a130481405f8f979bc9e2eb7539dc8e06f36db4bc55a9946a15025d28913d1d8e46c28940862a, [(107597, 11), (103822, 3), (102913, 6), (92468, 3), (82396, 6), (77312, 2), (71873, 5), (70940, 8), (70605, 2), (67327, 3), (63164, 3), (58576, 2), (42826, 2), (35490, 26), (31571, 3), (18199, 3), (17038, 3)]⟩, true⟩)
           else
             (109918, ⟨preview 1082 103 (0x88c088e44420847e2310424611e08ec188f8470227062461160212b892488c44011c08d844a1c49844922008ec2096849624a12108e846e188bc44b12208f0209a88bc084d626812183138098c48c22a0827c13909ac4d025512908bc389504a6452127892028a1090426312e090c28a084f647a13b09a04ba25111908144120850047b23d09e04c22471170923c09c84e0267230094c4a42501240914689f0cf027723909c44de262130097c4ae24c1210d14a0a4452048d2448a204fe26a13309944b824711e08dc70a3c51448913c09c84e2255127892048c43c11808b84463853248f14089ec8ee26d13189844b825312589044443493c4991480a2451027e13c09dc4e826712f897860a7453469914b8a4492028f14191f84f647a23a89744763894649d144a1f84f427513509984b425132689244863454a2a41508a7853829a1470a2890227e13191344622271c2a81518a4c51028123f89504a424d124a31508a5050c27f13d89904a624f1140a1568aa453e29713e89d44d626a13111844ae25011c889070ac093e29b24b8a4c51028514209bc4c2285644b014e8a5491028323989c84ac25532a094849423c11d88b480acc5542a61520a8454029714889d10e626513089604ae65412708d488ae45626aa1540a9c94c2951458a1c4fe47423999788b045712a1025e0ac09582aa14f925850647f13e9978cb285712988e44583c5782b51588ab095429e14c925852628924089a44c225e32ca15c494248117135600af45742b41591ac454c2a22500a044ce26032f09644b0253118915601ae89642b11580aa894c2a51500a6852e28913989c44bc65d128912048e23b116151621b0057c2bc35d0ae456a2b3258128053829514a0a3891228233c09c88ba24b1240910b13205864c015f92f857a4bc35b9ad453e49c14d0a6051048233c11c84de25d12c892887c2292e2ca1638b185882c11601af096e4b615a8a5891027f13d89e84f227813a89a44c245d12588f8458226322cc2650b249904c72600af51784b715b0acc55c4a9153129454229e14e91fc8ea26d23609a88d2267133097089624231f18b0f93385962c84638b105866c025eaaf05766b71548a945482a014b8a5051628313d89dc4d825f12c893d47c2351161c1680b3458e4c365e0ae916e8ab1498a008f627a13a10f8456222202cf2639b0c57e6bb15c2adc5666b21580ab855a2ac3558a8c53c49814a8a344fa27c13c11d08c2232322d5168133c5922c8363ab0cd762b615a12c855e4ae25692ac94649f24f0a685322981458a2851028614189a04c646112a994448a805ae8c71622b0c57c2bb25912ac54829f14e926452248613b89c84a445111e932659aac54c2a32508a8052e29424891e88ec47213609444a02431151126d8b2c5944bc15c0abd9564a114d0a4c52028423d11d84aa249204db16893385982c415e12dc56a2b21580ab49562a8350926852e4962480a2850027f13c11dccec26612b9a36d8b545a62ce2660b289882c115b8aac54429f14b1a5452628e14289f44ee27013509904c05c5a22cf15e8ae05662b22510a7853089514389e44dc26912f89604a4249124091c4862352c2e216f8b705b62d916b8b5859a2c92639300d702a81519a885384951480a2cccc4582a2e3170936c5b44d926b8b549a82cc2638b045802bd55c12d45662b115612a053e2931488a3851a28a1428a1050427e13e09b48cc26412b093c47a2284a8e62718b74db26d716a0b485922c245c22d4d662b21578aa854e2a51518a705342942498a308fc46d13509984c425d1270930f93a09cc2e21709b7d1b24d81670b2c9842b925a8acc55029e24d0a5852448c14309d4cda269131895449223d1181c1750ba45ce4e176f8b6099c4cb1638b0c5822be15d92d095e2ac1510a7453849b14a124051c48613909b849443d384ea372138d5be2d7169131c58c2c535d12d05602af1571ab055049c24d8a4051a28c13a916c4b423711a08bc44e2261101e17613909c64e1170237c5bc2da26b9b585a22d026093009742b515992c095c2ad1560a4852228e14392104fe27313909744b825b12808d910bc09d22e44718b845be4d846b13445902c72630b0c5822c015f92f857a4ba2568a745382931478a108e626e135099c4c425511da03798bb45d26e5171937c5b42d826b0b34d904c71631b0057c2b63568a5cd2a28e13f09f44ec46b13289804a224a12308f0f13b45d06e51701368d904c61619b005784bb15a92d0d608ad356127892a2941430a004fe47d13e09ec4f026b232894846822e3e2f51788bc05ca4e416f0b645aa2c415d8ad09604ac1530a7c53c29534a0a4851228814191f84e226d235896447c23111788a4f8bd05e42ef1748b985c82e23708b5c9a82cd16413105824bf35d92e456c2b515822b054e2a5152126453049514a0a3850c27e13c09d4454889d82e32708b605aa2d426923345984c81638b185808bf25e9aed1726b62560a6853228813f89f48d226412b8954c54745f82fa3798bb05d42e116c9b609a44cd3640b105844bf15e8ae89722b815b9ad8d584a71501a6450447713489684a2250125091447a43511508a <<< 16384 ||| 0x1213f91fa6fa27c13cc9d62e91740b9c5ba2da36c8b605a08cd1638aecd706b74580a9c94029913f91f44ee26812c094c4822353e2fe17d13e09e62ee275939c5c22d916b8b54d9a2c415c0adc56a4b13580ab454c2a51518a6c93228e23e91d44dc709fc4f63798bbc5d44e5170137c9b24d5369131057a4bb15d12c49602aa154929854469913f89d44ce24f11b1b1809bf85fa4f927c0bd85da2ec17293805be6d21680b38d9a2c31600aec9722b025612a4d502a74530a905422951470a2090828113f09f04f026d13211804a823f11e88f046eaca0230027e8be45f04f31758b505a44cd2648b145722b41598ab09502a62508a749302922470a1090227713909804be25312809304802364430317f1bf45e62f11770b985bc4d21688b345984c925c8ad45642af1568aa895029f24e8a60d1c28013f89e88e42701308934478221428fd17c0bdc5e82f01760ba05c64df16e93605a86cc1651b2458e2c315f8ae096c4b51560a8053c2971490a4050428113e09a44ce26412e095046c234115889538c2861050317f8bf95fa2f11768bac5c44e126f93705b02d61688b305902c42618aec56c4ac1538a6452c29414711f04f226d135895848c63611aa41858c0c6026fc1798bc85dc2e116e236c5ae2d5169934459e2ce3660b149884c215f0af496c2b51590ac054c496149923051228513f89d84e466d131915846c43511929186942c60c50327f0bf4df82f11750ba05c82e336e93711b64d0166ab309842c025f12f45782aa1548a7c5282901460a2c91228023f89f04e826f13691b04cc25a32218d4456ac61e30e3858c246103072831c0ca042ff17f0bf05e88f32770bb09c64dd36e236c5a22d01678b389982cb1649314d846be25e0ae056a2b01538a9452c28a1440a104f627913989c84e046f33689b04c225e124091cc8823c6c50f185141ce0c30228013f89fa2fb3798bc45dc2eb17393945c42de46ea36c5b46d936993245902c71628af45682b215712a454429c14b8a1450628013689ac8ca25a12b893849464411dae2801bf85fa4fb2798bbc9d82ea17493945c64dd26d13649b04d31670b2898e2be15c8aa454c2a314f8a789384971480a3c51c28914109dc4e226512f09544a4844115a92879c2ca048fb1798bb45d82e716f0b715b42d916c0b4c5a44ce16292f857a2bc15d92e85702af14c8a2c90427e13c098c4c225912b8938c5622a11325189943ca163091840c1c6042fc17d8be45e02ee27693b05d02e126f0b755b42d42690b4159c2cc55d12bc55c2aa24e8a6c52228c1448a2050648113e89d04d026412888ad5145c62030d2858c0c6002fe17c0bdc5e82f117793a05cc4e136f0b685ac6d2167933858c2c515d9ae85702b415692b054e29d24d8a64530290147923050848314091f04be2531182c48b8c5461e30e38594246026e83711b845b66d62678b385962ca1638b0857c2ba15c92e056a4ac2558aa85522a51520a8453e27c137099c4ae256128089d3146863091738794352169092840c14a064fe17e8bec9e82e6171b3891c22de16b1b3c59a2cc16312f91704b515a0aac9522a724f8a6851228513e91f04e846e13289684b025512a09244882305e31b18d2c5ca2a3111878c3861a30c6858c28a123082818bfd1fc4fd17e1be45ea2f417793a85ce4e6172ab885b64d326813349984c72630b145802bf15c0ad8d6a2a014e8a6c92a29214789984bac063831918a944c62050f1859420e0e30538194009fe4fe37e9be49ee2f637a8bc89e02ee1750ba4dcf0e21708b805b84da16b8b505a62d02678b3919a4c71612300d6eab51558a7893a49b14c8a5492428043f89ac4be25c12508cc464e4e3c31d18d946462e31618a0c4ce1e30c1851c1c60230017d8be85f22f717a93d09e48f01738b985ca8e236e93705b44d726a0b4499eccd1660b2918e4c51620b049802bf15d12dd56a2b42511278d3a29a24b0a3850467f13d89e84d845612708e5e0c78a3a71828b1c5462290f2851c24e0e2ff17e13ec5e82f12780ba51c44e026e9b709b48d716a8b4099a4ca1648b1c58a2c316012fc97c2b7156228854069e44e8a5852a28323f91ec8f446e13309684ac24922334491146122c515288943861a70a2848c1860670117c1bc49d2ae21700b745b02d73680b38d9a2cb365130117e2be25d128853e4951430a144fe26e13689a84b824b22308ed50c8c64492118f8c7863631918c245862a3123888c40a1c50b2848c146087011800bf85fa6f817a8bd09e42f11761b989c86dd16d9360da08ca163a2fc5762ba15c8ae05482a31450a1c50027c138094449224011d08ada9490e4251f18e8c70a36515289244461850b5848c18a085031809bf45f04f527a23c8de22f017513985c82e136e936c5b26d816923405804be3570a9453048a14411f84f2276238099d6949ca4271f28f14746329162860c28a125061818c005fa4fc17d8be4dea4f2178a3991b22cf1660b2058e2c63628af856c2b42570a9052e4911470a34d1428713f09d4ce025b12c094846e2355e3281908c7863451918c1c586263121878c346123054820c045fe4fc17d0be05ee8f52780ba05ce6e626c8b5c5a82d1168133098a2c115a8ac455c4ab1510a8093e29114089dc4d06521280938442c125232438d9c60e2c30c28514252085012800bec9eeaf527893c05b42d916b0b2058c4c51610ae455e4ae1560aac54a2a314f8a745322962458a1c50027d23c099c4ac255129094448c2455c9291940c9864a3231900c78e3a51b18c8c6062e71638a0c4c61a50c4850c192085021800bd05e26f02778bac5c22b03560a8493a4961478a2c4f027122a892847a23c113aa), ⟨listed 2 0x23702, listed 49 0x12c95ca6512692c8e411e8ec6631178b452270d8642a0d04803f9eaf4793c5e0ef75ba9c2d8582b1429d4b23d16803c1c4aa4a1e8f07627, [(110902, 16), (108504, 18), (103822, 3), (99448, 2), (95453, 5), (93268, 2), (88480, 3), (86510, 3), (82396, 27), (78700, 4), (73756, 4), (70940, 2), (69921, 3), (67969, 3), (67327, 2), (57125, 2), (35855, 6), (27566, 10), (19939, 2), (4201, 4)]⟩, true⟩)
         else
           if i < 53 then
             (109960, ⟨preview 1040 107 ((0x4520447c22c1130312118f8c580c49ea3e11a88b0210f845622206232022553288914189488a223d06251128090c454104aa2490426612b8213809a84c82600826e134897c4b0252124892048e24311a8a3331160109f84f826d23309904ac24f11 <<< 16384 ||| 0xe88a0491f88da26a13309884ba24e1260814309d4cda269131895449223d1180924309c84dc24a21e851468a304ea45b12d08dc46822f11388984402c52228e14392104fe27313909744b825b12808d860a4c51e28423989b84d426713109544762852e69514709f84fa27623589944c025112509184783492a2941430a004fe47d13e09ec4f026b232894846822e1c29534a0a4851228814191f84e226d235896447c23111788a47926453049514a0a3850c27e13c09d44542853429914409fc4fa469132095c4aa62a142a034c8a088ee26912d09444a024a12288f486a22a1140e153928053227f23e89dc4d0258129890446a2c54c2a51518a6c93228e23e91d44dc245542a92530a88d3227f13a899c49e236144ac2549aa054e8a61520a8452a28e144121050227e13e09e04da264230095047e23d11e08dcb8ab09502a62508a749302922470a1090227713909804be2531280930480236262b51590abc55a2aa2540a7c93a2983470a004fe27a23909c04c224d11e0884992d896a2ac1500a7852e2921480a0850227c134899c4c825c12a08d846822b1129415b12b054e29914b0a5051c47c13c89b44d625612318d846a3c57a4b615a8ac85602a624b0a4c91828914289fc4ec272336898c8ac23621a88c8a12f897a2bc1550aa453e2941480a3051648914011fc4f827413789b48d826612d1910c6a22b2e6be25e0ae056a2b01538a9452c28a1440a104f627913989c84e046f33689b04c225e124091cc8823c322bd15a0ac855c4a91510a7052e2851418a004da26b23289684ae24e12519104765098e2be15c8aa454c2a314f8a789384971480a3c51c28914109dc4e226512f09544a48441159716292f857a2bc15d92e85702af14c8a2c90427e13c098c4c225912b8938c5622a1131555d12bc55c2aa24e8a6c52228c1448a2050648113e89d04d026412888ac90b1858a2bb35d0ae05682ad2560a9c53a49b14c8a6052028f2460a1090628123e097c4a62302e4cf1670b2c5942c71610af85742b925c0ad49584ab1550aa454a2a41508a7c4f826e133895c4ac2501139a3678b345982c625f22e096a2b415592a454e49f14d0a2450a27d23e09d08dc26512d09604aa25412489104606c9a64d0266933098e4c61628b0057e2b815b1ad454029d14d925452428f1330974a0b505a62d02678b3919a4c71612300d6eab51558a7893a49b14c8a5492428043f89ac4be25c12508cc464689ae4d4168933d99a2cc165231c98a2c4160930057e2ba25baad45684a224f1a745344961470a08cfe27b13d09b08ac24e11c9f46b8b545a04cd2650b2458e2c51618b0097e4be15b8ab11442a034f227452c29514191fc8f647a23709984b42561249118f0b605ae6d01671b345966ca26022fc57c4ba2510a7c92a28614289fc4dc26d135097049644611d9836e8b6c9b06d04650b1d17e2bb15d0ae45702a41518a2850e28013e09c04a224912008e84565cdba4db16c9b605a48d016012f8d5c2a514c122851047e13c89d88e0267248d91678b305902c71631b1457c2b615a12b85482972488a3851a68a14389f84ea67012d89604a423711a9a26c8b5c5a82d1168133098a2c115a8ac455c4ab1510a8093e29114089dc4d065212809384425c5b42d916b0b2058c4c51610ae455e4ae1560aac54a2a314f8a745322962458a1c50027d23c099c4ac255129094448c2453c2e11581ab054249d24b0a3c516278138915449423d11e089c78ba05cc2e516c93605a42c815b8ad0d582a91528a7912c29314212004fe27a124891848a63b112181750b9c5b04d735e92f05764b73548a9c53e49e64b0a5452828324009a04c225212418ec4665d1d62e81718b885bc2da26b8b445882c115f12f45784bb35b8ad05562a924f8a7052e4961450a084b425911e88ec452745dc2ec5758b985ca2e427193885c04de26d1b5c9a24be15e8ad456449c14d0a1090427f13f09944c425e12610f48742323c6f06759b889c04d916613285822bf35f12f4d742a314f8a7452028e1458a18d0447f13309904be25811d08b0d8ba45cc2e34711b805b42d916b13545942c716292e85724b815b0ad4d642af153928c51228714189b44d425612a094c4782383e2e72732b885be2d51680b3c5982cb1640b045762ba15c1ac85542a614f8a6052e68913e89ac4b243c322f21778bb85d42e83738b8c5c04dc26c0b185882bd35d92d45642af1558aa094c4a124b8a5452848a1448a2050e28413f89f08ba252120a22778bacdce6e426e0b605a62ce166932858e2be25e8aec96a2b43558a8453a2931460a2c514282139898c4be25d11f1d17b93c8dde2ed27593a49cc4e416f8b5c9a62d21689b345964ca2628b08d7a2ba1578ab8d562a51518a6852c491248122c510269134117449023b11608a9323c91da2ea17493a09cc2e4171937c5b44d716a234d1a44cf1668b1c58a4c2159128c5384962488a4051e27813b91a0cba791f82fb2790bbc9da2e8472238d9c24d4169ab489a22cf2669b085746b21540a745342923478a104fe47713b09c84d82671311f27f13f59f82f917b93d85e06ef1768b951c84e35708b805be2dd26b23511a42d13668b2457c2bd15c0ad896a2b21588ab45584aa2541a6c51e28c23f89f44dc46b12b0930492ac6002ff67e13d89ea2f457793b05d64e9172138d1c22de16c8b5c5ac8d45690b0856a2ae1550a9454449b33f89e44ec27413789ac4ce26312a9125213fc5ee6f617a93d09de2ec1749388dc24de16e0b699a42c73610ae05602ac2551a8854229d14d8a6452648814291e44e226e33589984c4254127890c47e2284e3034810c04dfe4fd27613a49d02e52711) <<< 16384 ||| 0x384dbc2d7169bb4899a4c61610af85622af2568aa45466a224c8a60528291144121450426b12488a844c90a06b0247f8bf49f62f71798bc45e02ee17693a05ce2e43710b845be2db36d13645b04d7168133c59a2cb1640b1c58c2c125d8acc55a2a514f126052e48e145922050027c13489a04c024d124090d8141da0430117f13f49f82fb17793b4dd08e227013685b22cf1648af49762b915c12cc5602ae2531a9493c2991470a34d1067c13c89d04e626513111804882424e3081830c0c6004fc17d0bac5ce2e61718b845c02df16e8b705b42d51600afc5564a63529a7853a28f44409f08f227813a91944b825811608a51b428a0c5031808bfc5fa6fc27d0bdc5e64f22730b88dc24dd26e13545a62ce1660b2c5922c41608af45782b115812a853e29c14a11f10f227313889c04ce257314a8185bc28a1270638193fc9fa2f927b8bd45e42ed274139cdcc2e126f9b705b62d916b932c58e2c316012f05762b915c0aa855248e13db1e44e426a13408e445c22a114a9985142460830037f8bf89f26f717b0bc45dc2e91740b9c5be2de26c8b609a22cf3658b2058a2bf15f0af4d6e4b615912ac9542a824e8a5851c27e23c89d84e09c61830a3849bd85e84ee27393945c82e116b8b589a24d016312dc56c2ab3550aa495029d14e0a6c9322902460a2850627813709a44b224d12288dd20c2d61430517e0be45f02f627a0bcc9e24e81728b8c9bc4d616a1348da22d02670b105864b915b92d855c2a514c8a30508483135896089a24211b241882c286105061808c009f44f827b9bd09e68f12780ba05be2de16e8b495a22cf1670b289882b925b9ad85682b11518a8453628013e89e44d846b131896c49c24021b291898c48a2050f1871428a0c5051818c08a002ff17e93f05f42f927ba3d0de22f01758b889be4de16d0b645a24c655f9add16c4b21569ab054a4a114e925490e68514191f44ec26712e89648ac44011bb128a944c61e30b1851414a064fe17e2bd05e62f21740b985ca2db16a8b4c9a22c81630b1517e2b815a0ac855e4ac14f1a7452e29614a8a1c90a27a12d91584a024f120a918a9c4c61c30817f8bf89f82f567a13cc5e22ea1718b885c24df16ba3445986bf15d0acc55a2ac15512a45502a71520a7490e28514209e44ec266131095047622d50314489943861830a38413e49ea4f11758b945c84e216f935d1a22cd16492fc57a2b41590ac4d5a4ac2549290d4429e34e9a70d3429224109e8cf227823b09ac4ba2355271918b0c48a1850a38414086022fa27c8bd09d22e7371137c5ba2d836b8b545a82d015f8ae056c2b53589ab49444a114e92709342931468a084fc27c13d89e44d426713311744782375a71a28c945ca28313289242060e30548114046002fb37d0be09e62e92730b8d1c44e02680b2458c2c115e8af096a4b2558a2b45582ab1550aa054c2a5152128854229c24d1a5c92a28a1448a004f026412d11644b02551268901b8c70a3431948b8c54a283112869c1ce0a3041819408e024fe17d13d85e62ee1742b989c6ae22700b745b02d716a8b48da04ca1640b00564eb125612a494c6a514e8a6c92e295146922451028324009ec4d046212e09648b02456e31e28e0c68a2e30d1858c2060eb051800bf89f44f817b23d49e62f15740b9d9ccce216d93689aa4d3269234059c2cb1650b049786b25588ac055a2a9152927452e48d24409d44e627223389984ca26413111644a424f12088f887642a7271e38e146d22e316189941d20a302180abf85f02f737a8bc89e24ea3741b99dc42da16c0b4c59e2bd25e0ae45642ae1560a9cd3e2951408a004ec47513689a44ce46612f0974cb224811d98cd054c063c91c18d8c6062e5131860c2c61230037f1bf09ee4f517513a15cc4e016893345962c71620aec5742b715a92c855249f14d8a6850c68012710ecc6622d21508a540c8563871b28c0c58a1c70c1838c0ca004fe27e0bec5f22f817a8bac9d42e81738b989c82e016e8b6c5a64d11668b145824ba1580ab49542a61518a8894249f24d8a4c52428914009ec8de26e13689904c4261119b42921c6ca2c30e186141c60c305280ac005fe4fe17e23ec5e24f017613ac5c84da16c934c5902c62628b105864c115d9ae89622aa154929854269f34d8a4450a27913c09d44e646f11dad2920c8d23831a18a9450e1c90c1850c20a0c5015800bf49f84fb17823b85da4ec1708b805bc2dd16d13645a82ce1660b1c98c6c515f92ec5622ad15612a454e2a544d926852e29514392148f227443919bc4d645d12b8950462228703274931494e3851a28a8c5062630f1872430a14f0037e13ecddc6ec1750b9cdcc2e417113789ba2d11678b349982c9164131cd8c2c415e0adcd6c2b52589ab05566a92540a9854829c14d1254904c7223709b04d245d12d896849e24e72b261928c90a4251f18e947063671a18b9450a2430d486141ca0c303180b400dfa8fc17c93e05ec2f32772bb09cc4e21708b809b62d816b1b309902c51618ae85704b63589ab09568a91540a8cd4489f14d926853229814109fd0e426e23689844c045a129894089e23f11b08d21bc9864252018f947863831828b9c5062450a1839418e024fe37e93e85f04f617a93cd1dceec1730b94dc42dc16d93605ae2d51668b2c5942c936413005768b825b12c85484a21509a7c5262911430a148fe67913c11d48e426f13689b04be44811c0899e8ca86527265908c8063c51a18aa45062030f1868c30a143081828c045fe2fe17e8bec5f42f917b8bc09dc4ec1720b8d1c42e126f8b78dae4d52668b185862c025c0ac854e2a234f8a78d2a29423c89dc8ea27313709a04ca24811a38), ⟨listed 4 0x6fae13e79, listed 60 0x95caa532692c86411e8ec6a33168ac52210f86c32150882c05fefe7ebedf4f97bbc1dcec7238dc4e16f36daed566b318cc3602ed64a7512792a943b9d4e66e341949034, [(110368, 3), (109405, 3), (105162, 2), (102570, 33), (99448, 2), (97324, 9), (96433, 2), (94960, 2), (85254, 3), (79665, 3), (78700, 3), (78424, 13), (75000, 3), (69230, 6), (62549, 18), (60302, 3), (58576, 4), (56367, 6), (51500, 6), (50315, 4), (47502, 3), (44843, 3), (42666, 2), (27334, 2), (17243, 3), (14625, 3)]⟩, true⟩)
           else
             (109976, ⟨preview 1024 109 ((0x45004008f44600849443d0423711a08bc44e2261100612808d810954476084c02511250918478148ca25211a08b82096447c23111788a4288a8091a44c825712a98a8289a44b4251128092848a23d21a88a8450284ee26812c094c4822350c47d23a89b8189fc4ea26712788d82921050227e13e09e04da264230095047e23d11e08dc68a1090227713909804be2531280930480 <<< 16384 ||| 0x2361628013f89e88e427013089344782211228214089f04d226713209704a823611a08ac44a3051c47c13c89b44d625612318d846a2452648c1448a144fe27613919b44c645611b10d4464345282901460a2c91228023f89f04e826f13691b04cc25a32218d44564452c28a1440a104f627913989c84e046f33689b04c225e124091cc8823c2429c14b8a1450628013689ac8ca25a12b893849464411d8e14f8a789384971480a3c51c28914109dc4e226512f09544a48441159114c8a2c90427e13c098c4c225912b8938c5622a1130d24e8a6c52228c1448a2050648113e89d04d026412888ac70a9c53a49b14c8a6052028f2460a1090628123e097c4a62301e4ab1550aa454a2a41508a7c4f826e133895c4ac2501138e15592a454e49f14d0a2450a27d23e09d08dc26512d09604aa25412489104604c54029d14d925452428f133097440aac53c49d24d8a6452a49214021fc4d625f12e09284662321eab515a128893c69d14d125851c28233f89ec4f426c22b09384724056e2ac4510a80d3c89d14b0a5450647f23d91e88dc26612d0958492446244a214f925450c28513f89b84da26a12e092c88c23b1a2bb15d0ae45702a41518a2850e28013e09c04a224912008e84564097c6ae1528a6091428823f09e44ec4701338b15f0ad85684ae1520a5c92228e1469a2850e27e13a99c04b625812908dc46a4c5822b51588ab89562a2150127c52228113b89a0ca4250127088480b1898a2c215c8abc95c2ac1558a9454629f14e8a6452c48b1438a004fa47813389584aa252128891848a685606ac150927492c28f14589e04e245512508f44782271c2c815b8ad0d582a91528a7912c29314212004fe27a124891848a63b1121235e92f05764b73548a9c53e49e64b0a5452828324009a04c225212418ec4664c5882c115f12f45784bb35b8ad05562a924f8a7052e4961450a084b425911e88ec452549a24be15e8ad456449c14d0a1090427f13f09944c425e12610f4874232242cc2650b0457e6be25e9ae854629f14e8a4051c28b1431a088fe266132097c4b023a1161626a8b2858e2c525d0ae49702b615a9ac855e2a72518a2450e28313689a84ac25412988f04705c5aa2d01678b305962c81608aec5742b83590aa854c29f14c0a5cd1227d1358964878549b02c61620af4d764b51590abc5562a8253128492e29514a12285122881438a104fe27c22e8948482645b02d31670b349942c715f12f45764b515a1aac54229d1498a3051628a14109cc4c625f12e88f8c0b5c9a62d21689b345964ca2628b08d7a2ba1578ab8d562a51518a6852c491248122c510269134117449023b11608a8e8b689ae2d4469a34899e2cd1638b149842b22518a7092c4911480a3c4f02772341974a93505a6ad22688b3c99a6c215d1ac855029d14d0a48d1e28413f91dc4ec272136099c4c4595c22e016f8b749ac8d44690b44d9a2c915f0af45702b625a8ac85622ad15612a895069b1478a308fe27d13711ac4ac24c1249f172138d1c22de16c8b5c5ac8d45690b0856a2ae1550a9454449b33f89e44ec27413789ac4ce26312a9124d1388dc24de16e0b699a42c73610ae05602ac2551a8854229d14d8a6452648814291e44e226e33589984c4254127890c47e2283e4e817293889c26de16b8b4dda44cd2630b0857c2b115792b45522a335112645302941488a2090a28213589244542263a4e81738b90dc42e116f8b6cdb44d916c135c5a04cf1668b2c5902c71630b049762b31568a9453c49814b923851648814009f04d226813009344902434a6e847113809b42d91678b2457a4bb15c8ae09662b01571298d4a49e14c8a3851a68833e09e44e827313289888c02441211e1758b9c5cc2e31708b805be2dd16e0b685aa2c015f8aac94c6a534f0a7451e88813e11e44f027523289704b022c1149d2730b88dc24dd26e13545a62ce1660b2c5922c41608af45782b115812a853e29c14a11f10f227313889c04ce2573149d1790bb49d04e73730b849be6dc16d8b645ae4cb1638b0c5804bc15d8ae45702aa15492384f6c7913909a84d023911708a84527c5e22ee1748ba05ce2df16f13645b04d11679b2c5902c515f8af857a6b725b0ac89564aa154127452c28e13f11e44ec2703c2f4277139c9ca2e41708b5c5ac4d12680b1896e2b61559aa85524a814e8a70536499148123051428313c09b84d2259126891446e805ec4f417993c49d02e517193789ac2d42691b445a04ce1620b0c9722b725b0ab854a2991460a1090626b12c11344842363c4f827b9bd09e68f12780ba05be2de16e8b495a22cf1670b289882b925b9ad85682b11518a8453628013e89e44d846b131896c49c24021b2217d0be49ee8f43788bc05d62e226f93785b42d9168931957e6b745b12c855a6ac152928453a4952439a1450647d13b099c4ba25922b110046e8c5f8af41798bc85d02e61728b6c5aa2d32688b2058c2c545f8ae05682b215792b053c69d14b8a5852a28724289e84b6456128093c482845fc4fc17ab3d09e62f11750b8c5c42e126f8b5d1a22cc35f8ae85662ad1560aa89522a81538a9053a4871428a104f227613309884a823b116a327c93d49e22eb1728b909c42df26ba34459a2c925f8af45682b21589ab49584a92521a8853c69d34e1a6852448213d19e44f0476135897446a8c6022fa27c8bd09d22e7371137c5ba2d836b8b545a82d015f8ae056c2b53589ab49444a114e92709342931468a084fc27c13d89e44d426713311744782374c9022808c005f66fa17c13cc5d24e6171a3889c04d01648b185822bd15e12d4964ab14568ab05562aa1540a9854a2a42510a8453849a34b925451) <<< 16384 ||| 0x428914009e04c825a22c89604aa24d1202e1820c0ca0470127f0be89ec2f31770ba15cc4e357113805ba2d816b8b545a46d02650b205802b275892b09524a63528a7453649714a8a3491228814192004f626823109704b2458122ad5828c005fc4fa27c0bd91ea4f3178aba05cece66710b6c9b44d526993491a02ce1658b285824bc3592ac45602ad1548a9493a29724692204ea273139119c4cc26513209888b2252127890447c43b21531283a41460430157f0be05ee6f517913c49d46e83733b885b42d81698b3c57a4bc15c8ac855c2ac1539a7c52a28114009d88ea26d134899c8cc25e12e996449023b319a0a950c246006fe37e13dc9ea2ea2742b989c02d12668b2c58e2c415d8ae856e2b52590aa493e29b14d0a18d0024e21d98cc45a42a114a01838c0ca004fe27e0bec5f22f817a8bac9d42e81738b989c82e016e8b6c5a64d11668b145824ba1580ab49542a61518a8894249f24d8a4c52428914009ec8de26e13689904c4261119ad186141c60c305280ac005fe4fe17e23ec5e24f017613ac5c84da16c934c5902c62628b105864c115d9ae89622aa154929854269f34d8a4450a27913c09d44e646f11da9387243061430828314056002fd27e13ec5e08ee17693b05c22e016f0b745b44d916a0b385982c72631b1457e4bb1588ab45584a91538a9513649a14b8a5450e48523c89d10e466f13591744ae25411888a190c3c61c90c2853c00df84fb3771bb05d42e73730b905c44de26e8b4459e2cd2660b245904c73630b105782b735b0ad49626ac1559aa49502a61520a7053449524131c88dc26c13491744b625a127893988c352185072830c0c602d0037ea3f05f24f817b0bcc9dcaec27313885c22e026d8b605ac6cc2640b145862ba15c12d8d626ac255a2a45502a3351227c53649a14c8a6050427f43909b88da26113011684a625022788fc46c2346e3122850c1ca0c70127f1bf49f42f827b0bd49e68ee7760b985ca6e216e0b6c9b02d716a8b345962ca1649b209802bb45c12d89642a42510a84d3e2931488a1850a47f33c89e08ea47213789b44d825f22408e044cd12283101878c3461850a1840c146022ff17f0bf45f62fa17c8bdc5e04ee2760b905c68e2170937c5bc6d726a933458c2c316012e05642a71511a7c53c69514a11e44ee47513989b84d026512408d180c2ca1030318113fc9fcafd17e13dc5de6ee5710b7c9bc6db16c9b5cd9a6cc26313009762b815a8ab855829f14e125451c28714209e48ee46e134894528c586283133859c215fe6fd27e13ec5f42f22778ba59c42e126f8b74db68d716a0b4919a4cc1651b1897e2bb25d12b854e2a61500a5452828f1468a2c50428113909604682275631828a0c3461630a2828c109fe4fd17d9be85ea4f437793a45ccee216e2b6c9a82cc2650b205884bf25d0ac053829314391c04d624421a2248d246060a5041818bfc5fa2fc47d8be85e82f31790bb85d82ea374936c9a02c52580abc54e2a224e0a5452228b3438a1850647f13809a44c625912989413146062e3131860c2861070428193ec5f22f63760bacdd48e9172a34059c4c915f0ad45642ae1560a8c53c29a147922c51428713f89f04f227313909a84cc25611e10d444621f5671c18d1464a305083818c049fc2fd17d93e45ea2f41788bb19d42e82729b4099a2c91620afc57a2b42548a9453849a1498a3091228514211fc4f647913b89b44d646a131895049c24911f08d578c64e303122850c1460470117f0be8de62f03750b845b62da16aab4059c2cd2630b00d7e4be2548a8853e49e14489f48f026f12f89608922484631d28d8c5ca285121850c10a0470117d93cc5e42ed2760ba89d04e136f0b589aa2d01630b145882c23608afc57c2bd1528a9093c29814389fc4f027613409984b445812988d95ac8464031f28f0c70a3631918a8c50e2430e2821c085fc2f72798bb95d82eb2750ba45d02e51721b785b44d01651318d884c226092fc56a2b31550a985382901478a3450c27c13d09dc4e626c135899c4b2658126890da8c88e4252018f1c70e365144890c4060630027f0be49ee2f627913bcdd82e636f13689a46d01620b0456e2ab1540a6052428c22c895c88688a44321390147463891b18c0c54a1450317e0bec5ea2f41790bbc5da2ec1738b945c8ade16e8b6cdb42d916b8b589a48d02648b185864c11600afc5782b915a8ab895649e24c0a2c50848314109e84ea271136896c49c24712108f444ce4e48722290947ca3a5151860c28a123081831c0c5ec4f23778b989c8ade26d93595a02ce16513245904c6162930c5842be15d0ac855a6ab1508a78d302931480a1c506272136094088423b1192f3921c84a3e71d18e0c5ca2630e1848c105fe2f727b0bd05e22ef274a3905c02d56680b3c99c2cd2651b2458e4c51608af05542a624f0a6c5348981470a184fa47713409844b024912308b9724a064892128f347463251718b0c5522630f1869c2860c6fe17d93dc9de2ea274a3991c82df16f0b4899e6ca2631b149822c025d0aac540a981498a485142891440a144fe27713811ac8d02445e329394149064031f28f1474e3271728a9c4ca2050f2850c2460e5061828c1060430127f0bd45e62f217723985b84d916c0b409922c646293005782ba25c12b895a2ac14c8a5c51c48b24489c84d686812d090446ed1254728392148c64432128f8c7463431948b9458628913189144061c30d1860c28610507383140920230047f0bec5f22f127793a49cc2e016f0b645a82d12680b345984cb16493091802bf25f0ae05622af25712b49562a224f0a6c92e28d1458a1850627413689a04ce25d12c895c4a824c118c7), ⟨listed 8 0x91b9996c2602f9569e, listed 67 0x4b2572a9449245218fc7635198bc5a2913894421d0d8642a11078340a03007f3edf2f177ba5c0de6cb51a2d066b3192bf5c2c55eae56a8d449b4ba351686419d8e86d3419cba592b9509831, [(110368, 7), (107597, 6), (102913, 3), (102570, 8), (99448, 3), (97324, 3), (94960, 3), (91569, 3), (88940, 5), (88480, 3), (86510, 3), (80833, 2), (78700, 3), (70605, 3), (69921, 3), (66292, 14), (50315, 8), (32577, 2), (24135, 3), (17038, 2), (12805, 3)]⟩, true⟩)

def border : Layer := ⟨listed 22 0x246e873b99b0ce65b1d84c05f2dd569e4a24cf06e361a4962c,[(110368, 7), (107597, 6), (102913, 3), (102570, 8), (99448, 3), (97324, 3), (94960, 3), (91569, 3), (88940, 5), (88480, 3), (86510, 3), (80833, 2), (78700, 3), (70605, 3), (69921, 3), (66292, 14), (50315, 8), (32577, 2), (24135, 3), (17038, 2), (12805, 3)]⟩
-- Band boundaries. Each row state records the length, sum and used labels.
-- Only the middle part of a nonstandard label mask needs to be specified.
def snap (i : ℕ) : ℕ × ℕ × ℕ :=
 if i < 13 then
   if i < 6 then
     if i < 3 then
       if i < 1 then
         (1, 0x0, 0x0)
       else
         if i < 2 then
           (11825, 0x4b9493391e922dc433c8260fe01e843ac47218de21b22350c65d0c6b18182f305920ad914a628204e209751258238c452886210521f2c3c687800ee61cec39706eb0d501a6c33186280bde17882ea859b0ac6149c27784b508f6110421a042707dc0f841d3836d066a0ca018d82e105a80a6c147028104e808f01178222042a08200fd81ee036c05f80b881390258047c089010501f003ac06f00d1018802dc055009d0120020c03b006900b8013c02100350050006c0070001, 0x800100001e00405c2f004800400000010041d00120020170a40320040100004090005c84801205c23014830a000003004171608a0340b86603900000000404152801040108ffe1a40601717408e042a200a0404414e77c2681002e26814402e6840019b201b01d02e0d816c00000000000002115c07a726a0d007c0b82e069000000000001401058c16f85b05205c0d03ac00000409002dc0e019816ffc0fa000103979f0560d00b7fa0870c109f01b07605c13045807bca0601e81700c122000000000000020000000a61280b8b6099020a7e0642281714c13e000001a59c1484902e24829c000505202de9829c000000000000000000000000009c3905102e2282b400108150ae05c3505a8000000000000004001e1402b016fd4172080840a85a02dd782f40000705f02dfc83040040e8190b605c470618000c0986002e21831c044804c3001710419218080c605bcd06680401a1980b7aa0d18030ce05bad06980000004060a034016f8c1b308080d405bed06d03701c2008388171841c80e90460343881713c1d613c0687002e2f83b01de0083c0170fc1e640287702dba83cc00c3d0171541ec0f607de0103d8171441fa0083f016ecc1ffc0183e016dac20200840816dbc20a00410205b65082801041816fc421280410405b61084042821a0062140b6da10c088801043816d5422280410e05b8508980211205b9f08a045822e80411405ba708c046e00c4601712c23811c08f04840108f02da78480244122092049024c12700424c0b87612900424c0b72212809580212805b8309504b025812c09604b825c12e09804c026013009944ca26513089844c226113089844c2261130899)
         else
           (23650, 0x702cd9a9a7a335863ccbf997722dea595ca95149f28904e2c99812a3247447a08ce9131216441d881a0ff81f563cb87730ea31cbe38446ec0d991ab434086628c87189e305c5ed8ba3172c2d5c58b8b0a15fa2b145440a7b147e28c84f989bb12fe25c849c08fe11e2239044d8862105420743f187ab0ee21d903ab871e0dcc1ab835086940d0e19e832086340bf216f82d885780a7414b427a04bc090811dc21c842c07e40f941d6837506d00d6c1a7031505ba0b4014c028b04fc09c41320257049408f411801f703d407740e801c3036c06a40ce018f02ae052809e8130024603ac06f00d1018802dc055009d0120020c03b006900b8013c02100350050006c0070001, 0x4000000000000000000000000000000000000000000000000000000037c0082dfe400a0000800000020000100000000030011001000d20a00020b82900e80008000000000000000840608202c8c810a0301714603700000000000010108080002208000001a01ffc4c00d05c3a811c0000000001040400001e0288062201de20c0a82e2740ae0000000000000000000000000000000000180848d5f4a302dc3280e82e30c0de0002600215263daebf096098170da08500c1880008aef39ff84704e0b87b0448000000000012020859487bbfe1a01682e1ac12200000000000400000000000000000000000000000000000002000081dcabf1ee0e81717209b0000000000401000659fe1542102e12414a020267f41084805c1382ac00000000000000000000000000040101e21c2902e2fc166000000a041285805c2382e4000000000000200600d3815c2a82e2f417e00000000001f0661701701e0c5000007c0e05f05c06832c013f8150be0b83306880000000883bd8360be0b84306b800000020000063fff0921701708a0ddf00c1b0170620e30000607205c34839d00307305c2083ac24c2605c3902e2ec1ea000000000000001a108e1d8170c60f702270241e01703e0fd01e0343e02e02c20611c0383f02e2d420e000080181080b88b086c0188405bf28434280910a0b83f0888101221c170c211300000002044228170e211918071140b85f08d9e0204482e17423a0084702e0ec23e0084902df8c24e60184982df2c25a0084a82deec2581332c0244b02dfc426afe0284a02e2cc27013a09e80213e0b7e90a0940389e05bdb850828be0184f82deac29014d080245282e16c29e0085382decc2a220185382e0bc2a4155c020a905c1585640082b01707215a0af057c000004c5802e2942c60062c416fa21650042cc170ce1680b580105a02de242d60085a82e14c2da00416c0b8590b705b82e70062e01709e1750042e416eda1750042ec16f721780bd05e82f817f0031800b8ad0c1060c0051820b89f0c2a00a30016f461840c38018c305c028624801030c1713618a0c5c018c405bfb8634010c605c58863c010c705c548640323580818a0b8990ca0657008320171261960cb8021940b7550cb8021960b8030cc066033819d00319a0b7b10ce80219c0b8570cf067c010cf05c4b86803401a20d106903481a40d3069c00c6982e2043501a80d406a83541aa0d606b035a0086a82dc6c3581ae0d706b835e0086b82e1fc3601b00d806c03611b08d846c23611b08d846c23611b08d846c235d1ae8d8)
     else
       if i < 4 then
         (35475, 0x12402399451686150071f443d147794eaf1cc138ba6eecda89a99345666f4c8f18d230be5f04bb517162d985610a9d94e0280c4f009be132525ca498c91191e723524584872909f20c040947b30f271e343ae073e8e441c0e37306c70d501a2e337c64f8c9218a630685ee0b9d16c62c945760ab214f228fc50309ce131a255048d88e1114c21b841a87fd0fe01ed83be07420e6a1ca037806b60d521a7033206280c3618382ea85c80b7616b82ba85680ab6148827484dc099e1308245047d088a10e01ff03f107c80ea41ce038f07040dd41b4035b06440c5418402fb05dc0b8416a02c705740ab41500293050c09381208234044e0868106820003e607980d701a10328061c0bd016d02c0054c0a301390258047c089010501f003ac06f00d1018802dc055009d0120020c03b006900b8013c02100350050006c0070001, 0x100200108a8f801400000000000000a02000000000100000000002040100b1012115250118000000000000000000000000020200064000440100828600c8e5c3600504546c08a00000000000080000000000002011a100090200400800255fff8d0012114f7028800000000000000000000000000000a0020000000000000000000010000009010942100100c1127d28206022a0206300000100400000004084630d01100140c7f2c4a01d08a7c81d4000008000200001802040049640c0a171080ac229ea0810000000000005101091ac45b4f386f05a114ff04780001924248893a3ffeb0a20bc229e609f0000000000040000004e3f0dd867086114ef056a4144652ffe82e08a114bf05c8000000000100002810a5c77efc1b02304531c1820010030cb7fa8340a2114d5064800000000000000020010000003871ee8820ae114c3068800000001d3fee0e02d84513c1b200000038c60bf8380c0114fd0708000000000004000000007bfef0d2180229720e70405502c1c0229da0ed00000400008cff40f4358453a41e600000000000000000000000818680ee1149307b80203fef0421b8228960fb004082403c1e82290a0ff597fc0a07508a58841c000000000000000000000000000000000000000000000000000000000000000000008908508a408434009604c4284532422a0000000181288908a1c8464000000000000000000000000000000000000016814822c229ca12102540808d08a70849416c0708f08a6b84ac000104f02111e1143b0968c00a12c114d9099800000000000004048e1304a0450dc26f7e0284b84528427e00184f0451fc27f180813a1140d0a1801781213a114510a380000000000000205846142114550a6800e040528451e42a61c048a608a678556805150113f70ab80000000000100000000000000000000461122a0227d215b1e024550450d42bc16100000000194160ad08a318595805162115150b4c018b3089f385ae201c5a0452d42de0028b7089f985c670102d4229561750c040b908a5b85e400c5e8453ac2fa0085f0451ec2fe3c0285d8451dc300183be0245e84500c312006310227ea18b3c040c208a30863c78091881148b0c9c010640452a432a0008196114890cc8018cb08a058667008328227ae19b803198114830cea0106704517c34200634022a161a3004340227d61a3f780b192114750d2c018d308a3986ac00c6b0450c435e0041ac1142b0d7c00a35c22a1a1b3004364229361b50031b4114af0db8021b6115130dc06ec008374228661bd4020dd08a3886fd00837822a461c00e10714010e208a32871e0083882289a1c80e4072c010e608a66873d0030e5089c787383a41d38031d0113cf0ea07583b41db0031da114990ee07703be0063b82271a1df0031de113950f007883c81e70043c8227261e60f48021e81148f0f507af0083cc226ba1ec0f707bc8051ec114a70f807c83e41f40fa07d83ef0063e82288e1f80fd07f03f81fc0ff07f83fc20010108084042050044042285e204102081840c208104082041420b0044102273620a106083041820c107083841c20e10808404202101080848424212109084a425212909484a425212909484a4252109084842421210909)
       else
         if i < 5 then
           (47299, 0x2d795984aeb155929ca50849809252a398453688550a3a09e408a7eacf999eca3c0e769ceae1cb638bc6da4d7d9a8a348667e4cdc195d31c861dcbc317372de85ad0b3a16232bc45684ab3950a299c5238a24140d27a84df499f9300258046f88c01145215a41c48198ff31f763df87a00f031d943a4472a8e481c1e38086c00d481a1c335864e8c5e18a230645ec8bcc17262e185bc8b3e16002b2055d8aae14ea29a05158a1e142227604d0096712b4248448a09071196224c443087910d8217c429084510161ff83f887e40fae1f283de87b00eee1da839786f50d781a0c32406100c0617d82df05b10b4815b029a05270a34143428004c8091e120823a846808b6113820b040907a00f0c1db037e06e20d9019602f405ce0b681668295051009ec137026104a8091c11d022d03e607980ec81cc037e06c80d28198031605f80b8816402ae047c089010501f003ac06f00d1018802dc055009d0120020c03b006900b8013c02100350050006c0070001, 0x200000400000000000800000000000078002171070048800800020000000000020000400020610200c2e1da0190000000000000000000020000012000002000000840100040400027c700050b88a80ac0000000000000200040000800401820a000200008104a1071880382e23604500000008000000020008002104600411800000801d3716404c2e212055000000000000000000000000000000000000000000000000a00000000010008000808c4001f105202a4f2a40642e2fe069000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000430801800002b06382421a60df774140602e2f607b000000000000000000000000000000000000200000000000000052014c650002042083c5f12705a1717704880000000000000000000000000010000000c899503921b7123f7bc6b82b0b8b9829400000000000000000000000000000000000a00016aebe004e31c2285c61416a02424200001030dcadd85008a1710305c80000000000000000000800c4002409117a7fe2602305c5ac1820000000000000100080002b0c3c30e615c2e1e20cda10880510230c01711f069c000000000004900628239fbe1902b05c3d41ba000000026848c2be1083205c34c1d2010000d792420661ac2e2820f1000000000000000000000000000080c9c1e2343785c38c1ee00000002000a83d85c2dc1f6080780a87c0b8b48414000000100000000000054007dff0e01c82e1a210b0108410c0442002e2c210f0000000000000000000000000000000000000000004105f8bf1021717108b800000000050020e04605c4ac242000000004011660762342e1f212b00860444985c30425e48678141201706709983c058950b89a84d4000000bf82512a1709909e800000000000000442189f0b83d851400000000000100dc5105c2ac29200000000000000000000000000000280080000000014431762782e11e14f04200e0645185c2a42a6120068a70b852855430050a90b8c0856650050ab0b89b857c01000206c5705c29c2c7230162bc2e19e1698f80b1601713b0b7a0105b05c2cc2e200000113f04e2c82e226177500c2e82e2ca17b140142f02e2ae17f073c080b90b898860d005180171010c2c018c20b84b8624000003b82117c170350c5800206305c55431e10048c60b88c864400050c90b84d86540000000000000000000000000000000000000000000000000019832c2e03619900040ce0b8b1867d80519a170210d080000000000000000000000f86219a170e70d3c8061a2170cd0d4840206a05c2bc35a9e0286885c17c35e0086c05c3f4366800e3642e1961b77c040d70b83286ec601c6d05c12c3770063742e17e1bf8031bc1702b0e088061c21712d0e3072c00c7205c1f43941cd0000000000020000020260e50b8078744010e80b82e874f00839c2e18e1d50043a82df7a1d70031d616fd90ec900123b02e21a1dc0ef8021de170750f0af80a1d4170330f1079e00c7905c1043d01ea0f6f00a3cc2e1221ef00040f80b7f587cc010f90b82487d03f01fb0031fa171110fe07fc201c7f05c53c400202101c019010b899881c011020b81f881c00c8185c4a441020900320c17139107084042200188485c53442a0088505c4fc42c21610c086843821e10f80108805c52c444222112089844c22811508b600c8a85c0c445c22f00148b85c00446380422c170191198019190b80b88d400c8d05c41446fc029170b80288dc0111a0b7b188d847023b0044702df5e23a11e08f40111f0b8a289040111f0b85e89004802421220914011220b86a891c00c9105bffc48c248124092849424d0044942e02a24c126c019250b7fe89384a02530044a02e28e252129094c011290b8708954011290b7fc89504a825612b8022561711d12c09604b025a12d09684b825c12e80109705c57c4bc25e12f09784c026013009804c426213109884c60089885c4944c826413209904c826413349924c926493249924c926493249924c926493249924c9264933)
         else
           (59124, 0x6c02d405a1eb374654ac41d8142e7c5b14b3095fbab445550a52544ca8104d6a94d5257242246be89910e1a13041328054fd81f4d3ca07274ddc9b29352c6944cf5999b32ba6468c6f98a6306c5ff8be297752e645a1cb1c162b2c3c5790aeb958d2a9c5450a33142827d44ec09ba133725f44bb4959926f24c448888f491dc233646388a89144226e419482c101f1f7c3ec47d20f971ebe3d487a28f0b1da63a4c72a8e1d1bbe37486c08d461a1c33446620cb718fc31c46320c57189430f46008bbf170c2de45b60b5f16a42d145858ad3158c2a2c53f0a71147228004e1898a12fa25c04b1892711dc22d843e0842106a1fe83e087880e9a1c5438406fb0d861ad835486700cc618a830e86100c0617d82f485dc0b48165c2c5057d0ae0158c295051d0a201360250049308b2113021f8407079e0f081da83a807360e381c0834906780cbc191031506100bec17702b604fc09c413202570494084410201f703d407740e801c3031605f80b8816402ae047c089010501f003ac06f00d1018802dc055009d0120020c03b006900b8013c02100350050006c0070001, 0x18000000000000100000000001000000000000000000003030c0ca0021cdbb00a8000008800000400000000020000000202108e0161cdcf01380000003880240000000000012400081927fc498060e6e680f400000001a01102400580800000200100600fd8990261cdc702b80000000000000000000000000000000000000000000020000000000000400800010840002200a27070154ff4e5a00b87374c0e60000000001000004200d208003024c004ad1535378548220e6ef822400000000000000000000000000000000000000000000000000800000000000100070000009140142651f6ebdfffbcbb01b0e6dc826c800000200000000000014800180080820b2ebb7387ffff17808c39b5a0a94000000000400002200408861459a0503dfb1240e439bba0b30000000000001021010011e80215bcfbdfffe2541a87355418a000012400000000500018f51217476c3e84e0e6b5835440008000000880b594cfffff43304b0e6f1837c00000000000000000000000000000000000000000000000000200000102040416740b714d9290b01cd4107180400000000000000100015148255007a0d21cd27077c000004800008685c9efc298620e6a683cc000000000000000000000000000000000000000000000000000000002808008602afd2ff1250ce1cd95081800000000000000000000000000000000000000000000000000000000000000000000000100145cbff94a0e21cd2508580000000000044006fbb0a21e8399f6113000000080041e09dbffff0ac1b039a6e1170000000000000040401002000000a0536fe2343d0733fc23a000000000008000000000004000000004000016800400807c628840e6d8849c000000000000000192c3fffffe1ac3c07379426200200000000000010025a702e8900e6ed84dc000040000000000000894340611281cdcb09d8040000000000800c0784e12e1cdd90a0800000000000178a30e6d785240000006daf82d1301ccf90a580000000000000000000000000000000000000000000000250638a40e6c78544000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000797d14a1cd8b0ab800000000000000000000000000000000000102000f8ae14c1cc9f0ae800000000000000000113f85a1501cd650b2800000000000000000000870ba2bc39a6216900280f1641ccb70b580000000ea160c0570736142de028c5e068580735842ebf8081681cd470bbf3e01a2d839b1217fe0145f0736dc30a00630c39ab61890000000000010307430839b3218d00431839b6a18f80318e1ccb10c980042101a1901cc9d0cc84b01a32039b0619b000000000000000000000000000621d4658731a433e0010940c8ce0e6bf869835c1b10020d80e63186c836b7fff8141961cd7d0dd8901237439a861c1c020de0e659870c000000000000000000000000008010f03843992e1c9bc040df0e6b4872d3010384398921cbc020e30e62387340030e80e6a8874fe01c728736043ae200e3ac39ab21da0efe010768734ec3c210e0387687333c3c81e7400143cc39a361eb8031ea1cda50f707bc0002c7c07324c3e41f518071f01cc870fb07e03fa0000000000000000000000000000000000000789c1f61ccf7100081600c808733cc40e0000000000056410398ee20a1060840426008848734fc42821810da01085872fd4436008870734b443f000288707345c443f8082161ccfd1128022241cbcb113920208887344c45022b00000001b22c1cd15117f00a44c3986a22f00445c399e2231180722c1cc5111908d046f0064683990223811d08f047c242121f80623a1cc89122812030900733bc48f00648c399ba24a12609384a025212a80109487300c4aa008950732144ac2570014960733b44b425a12e80225a1cbff12e80192f0e5ef8984601c978734444ca0064c439a0226413309a04d22018998732ac4d60064d4399c626d0044d839a4626fc021340e5d489bc0084dc39a16270139800a4e439af22750032721cbeb13ac019390e63d89dc0052741cba313b8022761cc7913c09e84fa0089f0735dc4fc27e14080193f0e5bf8a0050600650439a122841420a1050c2861440a2c011440e62b8a2851828c1470a3852200652039aea2921490a4c011490e6b98a54011490e5d08a5052f8042901cc6714b0a58532008a587302c532008a607343453429a14e0a7053c29e14f80229c1cb5114f0a805402a21510a885442a5004544399222a5004544396f22a41530a9854c2a78032a41cd1d1540aa05502a81550aa8556008aa07308c5542aa1560ab055a008aa8730845582ac1560ab855c2ae9574aba55d2ac9564ab25592ac9564ab25592ac9564ab25592ac957)
   else
     if i < 9 then
       if i < 7 then
         (70949, 0x1d8fb9fc70dadeadb36b59269ded0d599db21d6250c091784adba5a26b2115e0ab3854e6a7e148f288b50349eb93ada7164d52965929f241e47668d3117aa2a844c48585083a0c73f9a7a88f2b9e123b4a73cce549c5b38106f0cdc39b4034f4640cc30180c2f5a5dacb9896ed2d645a94b3316252bca5690ab4952f2a4452aca39943627fc4f149c6935426364b80931922b23d846c48b9913521fa4314843104620183f487cb0f581e383b787688ec41d1637a06d78da21ac435546a40d0919f8330865a8c7c188230d06138bef17c42f545cd8b8e16ac2d2459e0b2f16442b905550a9d1520294450c09df134c26644c6097f128a24e049588f0116c21e0435885e10a2205440407fb0fdc1ed83d4879c0f1e1d5c3a507120e0a1be037586de0d4c1a6434606520c8a18e02ff05f10bc816ac2b985660ab2153029f85320a4a146027004d3098c12e42400446087210041fa03e707b40e881b4833106480c5c18502fd05e00b8c154829c051e0a0813a826804b60938120823403f807bc0f101d5039006ec0d701a10328061c0bd016d02c0054c0a301390258047c089010501f003ac06f00d1018802dc055009d0120020c03b006900b8013c02100350050006c0070001, 0x600000000000000000000000000000000000002000000000000000000024768021151b8034000000000000000000000000000000000000000000000000800000000000000002000200000000000000395900c22a3b00de00000000001000600000008200000105102300688a8f4066000000000010000000000000000040000000000812048080000060000014000ac90801c22a23020800000000000010016431101000010001108213ba14a05045442059044214400604800240204988d9e1b40c88a8740d2001000800009c438108244080266d58c88404022a1b03f8000000000000000000100200000004624a105066846255fe3101508a83c12e000000000000000000200000000600300067ca5ac0221525607fbffff8e803222a11053800000000000000200000000000000108ad0382217ae77dc5f83c1150482f400000000000000000000000400000000004012000a42880a7fc6704d11500831c0000000000800000000000000000800000002800010c554820676bb78e5090229d706880000000000000000000000000000000004000001000000000201402a80628097ff7f5232138453e20e5c000000000014001a0404348d2561c43108a76c1e201000000100000533384dc2c86b114ea83ec0000000000000000028000804141412fab88d0d422a1707fc08000800219bfbfffffc2985d114fe842c0000000000000000040000109000802001c23c4008a84c22a21000103420513fdc228771150a846c00000000000000000000000000082000223010261482144543e121000000080420002014428401744488a73c25200008010318b4f0762284539a133000000020285c06c2544540a13b01a2f8e0744888a7fc27a09001e2784521a1430000000000217037140229cb0a680000000000000000000000000000000000000000000020100028141ba2884533e153000000780442a4453ce15d000000000000000000000000000000000000000000000000002000603e1d429c4528616120000008201f80d45508a8642d20014404115f4188a7114ca85ac018b97f8211522299d0b98c05080b8b8114e385f43290202e44530217f0000000000000000000000000000000000000000000000269f8cb16c229010c18040004220905f88a3ac3125a0286008a51c3160000000000000000000000000000000000000000000000100c4190229410ca800000000000000000000000000000000000000000000000000000000003b1ea318452a21990008c0546588a7d433e08901e330452921a100000000100080371a0229790d380000000000200000000000100002ce1f06688a30c35a063781419e228bf0d880084e0606a88a6b436e0000a100e8d81147b86e687603c6b08a41437a00187008a74438609bc088da114c987140000000000000000000000000000000853712036c453861c90000000000000000000000000000000000000000000000000000000000000000000000000000108a5047088a4fc39a000000000000000000000000008368e7114b8874c00001dc0f0e411450875c0000002bf8291c6229670ed81e0307488a7043ba0041dc229030ef90700e1d8228b10f1b00a3bc4526a1e40f5e60123c8451ce1ef8080b1ec229650f98280a1f0229ef0fb810058f91147f87df0051f4228bd0fdc0107f08a64440020100000000000000241047f88a1b440a0088208a4e4416000e41c452be211004420452d2213003212228a310a8022122287310a80190c11484886e00c8708a80c442002910114f2888c0000000000000000011c8908a12c44e0088988a78c45248049111146b88a40052282292f1159e0208908a49c45e380822a22a0d1198022322285b11a802236228fd11c8b012464452c623b0701446c4531e23fc0211d114b989040084804513e243000c488453ee247040412111434891f003122114c6892cb0104884535224c127093e00c9388a56c4a60000000000000000000000000003692a114d3895e00c9508a4ac4b025b070144ac4512625e130098c780925a22931132099e0084cc4540e26a1368019351144289b480526a227fb13709c04ea0089d88a9244f027813dc0109e88a8c44fc27f0044f84501627e1410a0850828704041421149e8a2500850c4531228a1460a3c000928e229bf148c019461140c8a4400ca408a2ec527006524452ae29614b0a6853a00429a2288314e0a7854240294e114168a87008538453be2a30004151114948a905482a6153f8062a0228f91550ab05582af00455c451722b01590ac856a008ad08a61c56c2b700456c453662b815d0ae85782bf004578452422be1600b04008580452ba2c21620b140085884537a2c61630b2600cb188a6ec596008b208a2d45942ca1660b3059c2ce1680b4c01168114c28b485a42d416ac019691149d8b5d0085a4451022d616b8022d62297d16c0b605b42db0045b044fa22db0032da2296f16e8022da2289d16e0b785bc2e01700b805c68042de2299b1710b885c42e41720b905cc2e61730b9c01173114d18ba05d02e81750ba85d42ea1750ba85d82ec1760bb05d82ee1770bb85dc2ee1770bc05e12f09784bba5dd2ee9774bba5dd2ee9774bba5dd2ee9774bba5dd2ee978)
       else
         if i < 8 then
           (82774, 0x83af029dfcb3e697a88eefdd2639456e6cd889a863420669ccad58df2fef5d78b58d649abf855e2aa4d4efa9845284a3bd439a7e04ebe9b0930aa53549da9269215a3e146d08c51141223a43dc869d0b5a12c41d28040fea1eed3d52798cf109de03b327354e481c5837226a70d319a2433d265b0c9798f5317a6204c2198362f4a5980af515af2aea54d4a7894b9295851b4a1a142727dc4ec09b9133625f84ac8952926b245647c88f291aa22de44d887090a920d840d07fd0fc11f0e3d2c79f0f011de83aec7570e721c7438b46f80de31bac355c6a50d1119ae32686468c54188e303c5e80bc3176c2ea45ce0b5e16a22d1059b8b2a163a2b8c56b0a9a14c028a050d89e113a8271c4c7898212ea25a04ad892011d022b443a883c105e208840a88080ff61f0c3c5877e0e861c1c37d06bf0d641a9434c068b0cfc19c433206570c9418f431805f60bd216c42d205970ab8153c2a1050a09fa13c027184d6099212f0257847708d41174228044308160ff81f883e407ae0f281de83b007460e581c4835106320b8416a02c705740ab41500293050c09e4136025f04a4091411c022b043c084410201f7037e06c80d28198031605f80b8816402ae052809e813001f003ac06f00d1018802dc055009d0120020c03b006900b8013c02100350050006c0070001, (0x2000000000000000000000000000000000000000000000000000000000000000000000004488008a180c00e0000000000000000400000000010000000000000000004000000200000002e3e8010a1a3c02e0040000000000000001080000000200000000000c <<< 16384 ||| 0x10018102f71b601450cf203100040000000100000000000000080300000000000080400810800001056438f70222869302580000204000000000000020000001204030000808028200006801021e3cc7781314338818400000000000000000000000000000000000000800000000084000088208001020002c410a02000276fe53c0d8a19540ea0000000000000000000000000002000000000000000000000d8000412040009a559bf166ffffffc9e814143468274000000000000000000000008084098000064e4de3758e62e2f78d10462863705180000000000000000000000000000000000000000000000000000000000000000000000000004000008000000000000050001c002a9676517ddfbe3b20cc50c9a0bb0000000000006000001001000000000020011098f18027edfd5dfff1bc0c850d320cb0000000000000000000000000400000020300c00010a8ac135f7defc7004814342837c000000000000000000000000020058c2301063eee3fd85b05114354839c00000000000000000000a0008062e0430ed7bf13815c50c320e900000000c0204144a777467f8630b82866907a8000000000000000000000000a0000000200200c1cac5fff18218c50c820ff000000000000000000000000000000000000000000000000000000000000000000000000000000000000001009410082777dfc664340a197420a0000000040000000000000000000000000000000002000000400420400337787e87914345845c00000000000000000000000000000000000000000004000200000000000001045051ced648c3e0a19ec242000000000000000000800001000c0000d0723a268438a16a425e00000000000002280007518fc3288a1434884dc000000000000000000000000000000000000000020010046b4f8d111c286ab09d810a071f7e0a0470a196c28200000000001000000000010000205761f84c0a178428f020d1c3dc12895142d5852eef01827850b4a14f8149ffe0744d8a192c2b200000000000000996118540a164c2be00000000000004000aa3fbc2e8a41432485ac00000000000000580e12c580a17742de00000000000000000000000330ce2d050bda173000000000020000000000000002a607716c285db0bd8000000000000000000000000000000000480000108aa17a2854b0c2f004012182286470c6800002703a30850a8618f000000000514be0e45f0a1944326805081418e285df0cc80000000000000098218cc1431c8684000104c0f0cd14353869400000000000000000181280b833450a661a7000a02435050c421af0801702c34c50a561b304840446c0a183c37320186d0a1a1c37610048dd142d986fc1580d1ba2850b0e28000000000000000000000000000000000000237c518dc142d1872c0030e7142ac874400000000000000000000000000000000000000001bf8b11c0285290ea81080e1d4285d90ed8a00040758a175c3ba0080c1de286330f1c30058f01426687a40078111e0285270f58000000000000000000000000000000000388e1e6285070f780dc078f41433187d4010f9142c287d4000000000000000000000000000000000018911f62853d0fe8000000000000000000000000000000000000000000004245f8fc14315880400c808a18d440a0c0490014302881e005206284ef10580000000000204002c23902142818844601c838a1a0c42b0042142867d10c8022182860b10da006218284eb10efe020848a1394440223000000000000000000000185b220285611138000000000000000000000000000000000000000000000000000000000000000000487913142d388ac000000000000005080450509d222f20148b8a13cc4660042342865911b8000a2342852511b88b80e22c284e311c80223a284fd11e08fc400923e284c91218019221428b891849700649050a7e24d140412414351893c001049c50996251100c4a450d422574021291430d895c00000284b050b8a25a12fa010978a11444c612028978a131c4cb0064c850d4a268134800a4d450b3e26d40149b0a14844e30064dc50a92273000000401f2742867f13c8022762863b13c800393b1429189e40113c142e889ec0084f850cce27f00327e2856b140a010a00a1a5c50be0189f0a155c50c28978072802843b1450a3600ca30a19d4520293100c51c5088e29300452850bee29614c8c03949142568a6053429d000000000000000002124a70a14045402a30032a2284df1528010a98a1544553f00e538508962a8156801955142108ab055e008ac0a17545660004959142628ad05682b615c0af4001057850ac62be15f0b005882c4162a010b10a1a7c5902c9500c58850a3e2cb002165142e68b3401166143378b3859e8042cc284331680b485aa008b50a19b45ac2d616d0b685bbc0296b142168b7c0116f142cc8b878052da2852f1718022e0284b5171801971142e58b905c82e61740ba05d2008ba8a13ec5da008bb0a113c5dc2ef6014ba8a12e45e22018bb8a16445e42f32014bc0a163c5e82f617b0be05f02fa17e0bf05fc2fe1800c0400860050afa302182802302285af1820c1860e4029821428e8c2061030b00461050a7230a1850c3061830e1870c40622008c40a1a746243121890c5062a008c50a191462c31618c0c6063031818d0c6863831c18f80231c2863118f80231c284b318f80231c2842318f0c806403201910c886443221910c906483241920c9864c3261930ca0652008c98a15746503281940ca065432a1950ca865432a1960cb401195142e48cb265932c9964cb265532a9954caa65532a9954caa65532a9954caa65532a996))
         else
           (94598, 0x46ce8b410b5602d3ea87b02efc1d32b98071b0e02db75b6456afad2f9a2933b365bec8cd8d8b10660b4bd5973aadf258bcaf2158e2a98545aa7894a4a7d84df297c52b6a51948ae90391cba34e46228b51143223a43e2862d08ba06f40667fc0fcf1f913e9a7c48f5b1e713c4e77b4ed99d6f3a6c7244e219b8f36aa6c4cd6c9a9b34bc6700cc19949315a5f8cbca974d2e245b08b5a96a82cdc58d4afa15e72afe5184a0a140727f44f009c29346261a4c009611289249c48588ec119c22c0449487290ac20dc40c87fc0fbd1f603ddc79e0f2f1e443ba87578ea21d2a396c7270e161c1237f06f78db21af435086850cfd198831986168c2017d02ebc5bb0b3c165e2c8858a8adc15462a5852c8a4c142428144e6899412b8253c48b890a119e230845a88a810de218842a88481076200c3e587be0f0c1de43a007330e4c1c6438606d40d8e1ae835686a00d261a1833c866c0cbe194830d05e10b4e16682c685800ae614e829685200a26141827c84be0962129024b848a08a2111020603ff07e40f941ec03cb077c0ec41d2039707140df41b8036306ac0d2419e032f06440c5418402fb05dc0b8416a02c7051e0a0813a826804b609381208234044e0868106820003e607980ec81a10328061c0bd016d02c0054c0a301390258047c089010501f003ac06f00d1018802dc055009d0120020c03b006900b8013c02100350050006c0070001, (0x40000000000000000000000000000120000000000000000000000000000000000000072300045c5d200f000000000000001000000000900000000000040040000200100100401080207c00a1717080bc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000001008004004000402000200020000144010da950202e2d9022800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000040100000010200000180080028001022600a00411848a06c5c5d60630000000000004000000000 <<< 16384 ||| 0x400008000000040010000180020088080290520208f886436f5fcbe0101716381ec00000000000000100004100810020004000450801c2502014635604eefe8f10362e2bb047800000000000000000000000000000000000000002000000000000100240000001005001ef02139a8ecfcbcad82b1718182a40000000000000000000000000000000000000120000040000000008010010002810c210d5014d79f36ff15505e2e2ad05ca000000000000000000000240212800121349fd904ec578481715b833c000012050028628a0825000f8fac390501714a837400000108000003c04040603657dbafffffffe25c1c0b888c1ce0000000000000000000800000000000004000889488102023fff7ffffe3a8248b8a441ea100000080800203001a02243bfa8700d22e2b3082800000000040000005802040019a6c5c9f7f8920c62e2df0858000000010000008800209783b95b7dfff1121885c51e117800140f10bf7f06c1dc5c59a11d00000000020000000a0d63f7f61a43d8b888424e000020000000000000004000002011040a073be278428b887c2660000000000000000400802247dffe1d8430b88c427600400100000012538604c1282e28d0a08002000000008000800000802aaef0ea24c5c50a14900000408000000000000d703f3fff0ec2305c53e153000000000000000000000000000000000000002040001308b7619c2705c50e15700000000000000000000000000010020000004082f8ab14c2e2af0b180000000080004aa39109a29c5c5061670000000000000000000000000000000000000000000000000000000000000000000000000000800041082962bc2b85c5f21710000000000006000001103f8300b0170f585e400000000000000002000042013bf03b0b21710e8604000000000000100316c270b91710b861400000000001a83517c2e2c30c38008702a3045c4fe18d00000000000000000806000b8631822e2750c980000000000000000000000000000000000000000000000000000000000000000000000000088189d8c617180865c000000008000000000000000000000000000000900a919a2e2cb0d180000000000000000000000000000000000000000000800054018d219a2e2530d4800000000004000420604e1a62e2510d9808027e81e1a22e27d0db800000000000000000000000000001082ea230698b893437215bf02634c5c4361bd00000000000843fe1046a8b895438600f302636c5c3ce1c528071c02e1af0e3dc038e21714d873c08cff0303745c2ce1d30005002c3ac5c4f61dd42018131d42e1810ef80000000014e0c0758b89e43c60000000000400920f8778b86c43d200000000000000000000000400101c87a8b864c3e380187c0b8aa43ee038068f81712787e400014e0383dc5c4021fa10081000e2022e2a5103b00a4045c3fa20900000050004c40c5c54e20d18f80f2002e19f108800de050818b855442b0042142e12d10ce010850b88bc43637a038838b88e443e0064445c50222500000000000000000000000003106f2202e1c91148000100608a0b83e445a00000000000000000000000000200461f8898b84344620042342e2ff11b8400308c8b847c46e8042382e29911ece0208e0b88ec486a00e47c5c5ee245000000000000000000004026f4341191709b891fe01c8f8b85644978042462e2dd126800000000000000000000000906624c2e151129800000000000000000000000000000000001a250938b8b5c4ae0440b81824a2e1e512ce0ff8122422e1e112dd00a4b05c29625f0004010344bc5c3a626413309ac0084d45c54226d00326c2e1c5137804059371713989c84ea0000000000080c89c8b846c4ee0000000000000000000000000000000000000000000000000000000808e82742e20f13d8000080b93d170ef89f85042850021411708e8a158052802e1191438101250c5c3f228b8032862e0b31450a4400105205c2062938032922e2bd14ba00a5285c41629900452c5c21e299040414c171148a7640314d171238a8680314d170e38a8580529e2e1dd1528380a2a02e271154c01954170d68ab400105585c4ce2af000c55c5c46e2b1402156171028ac58052ae2e1bb15a0ae600cad8b88f457640295d170a98af857c2c100457c5c24a2c1e014af0b89245882c61648010b28b892c5982cd00459c5c36a2d01690b505ae500e5a45c5ce2d90045b05c48a2db0045b45c5e62dd0045b45c26a2dc16f80196f170c18b840000000030505bc5c4c22e58032e22e2fd1730b9c011741708a8bac00cba8b8bd45da0065d85c4de2ef002176170378bb85e02f417b80197a170fa8bde00cbd0b87c45f02fb78072f22e14f17e0bff0085f45c6163001808023022e26b182c01980170dc8c1401181170258c1060e008c18b86fc61030b2014c18b809461430c1870c4600cc38b89b462431218a0c50632008c58b808c632008c60b821c63431d0046385c4b631e190c0198e170db8c806443221920c9401192171788c9864c3281960cb065832e1980cc06643330046645c42a3350033322e10b19a8010cd0b85e466c33819c0ce867700666c5c0a633a19e0cf067c33e1a0a00a67c5c4ca3421a10d106883458033422e2631a30d1c011a3171778d206903481a50d2869834c1a60d3869c3501a80d406a43521a90d506a83541ab0d586ac3581ac0d606b2008d60b8c246b435a1ad0d686b835c1ae0d706bc35e1af0d786bc3601b080235e2e1131b00d806c03621b10d886c43621b10d886c83641b20d926c93649b24d926c93629b14d8a6c53629b14d8a6c53629b14d8a6c53629b2))
     else
       if i < 11 then
         if i < 10 then
           (106423, 0x2438473f8cb714ce1e4c2e082fd0015f4ebdac79acf021d42397d70f4df35b9d366f6b88ce098c4b0625f82bacd6d42d2a59b6b2415f52b965654ab555642a8053fca6994b0a8fe514a9f9d3a4a6ee4b2a94e9263247b48808fc91c722514348834d040a0343f4e7dacf961edf3d447994f0f9de73b5275ace931ca838b6701cde61b8a36a06c2cd7f1ac6351a6a00d1c19fe338a6520c881886309c603cbea179c2f1e5c74b8816d62cc256fcac2954c2a1e5358a4e146428564fb89d713a126ba499090f11e1234a46608ac914c227e4410864908c20a640607ee8fd01f863ed87bf0f711e703cac78f0f111dac3a707318e261bdc37846ea0dc71b7436086ba8d681a5c34846748cdc199e330865a8ca8193631746280c1717be2e985cc8b6116a82c705710ad5153a2a405418a7614d229705278a42146a27e84e1098a12fa25c049c08ff11e422e0455889e10cc20b84108814100e1fe83f687e00fa61e6c3c707810e921c4436c06cb0d7c1ac435206970cbe194832286380c5617c02f185d60b9216f02d785a20ad415742a805170a1413f427804e309ac12682468455089010ec21704210828101c1fd03ed07c00f4c1e303b907580e7c1c90385069a0d00199832606320c3016a02c705740ab41500293050c09e4136025f04a40914106820003e607980ec81cc037e06c80d28198031605f80b881390258047c089010501f003ac06f00d1018802dc055009d0120020c03b006900b8013c02100350050006c0070001, (0x10000000000000000000000000400000000000000000000000000000000000000000000049000219f41802c000000000000000800000000000000001100000a000042004000004800013e3ec018cfad405200000000001050004808400e00002804008c04203602b8060cfc7c08e0000000000000020000000080100800000100190202200438589c82647fa3c8068cfc640ca00008000000000000000000000000000000000000000940400030044014002500088960373b593403833ed503e8010000000000000080104252200002025880630830ec5982e19f93825400000000000000020001000100000000000000000000010324208a0c04410041003178ffdf2580ac67e2e0ab000000000000000000000000000000000800002000000004000004101a4180300ca17983a8dbfffe94305633f0f05f8 <<< 16384 ||| 0x100002000000020801214000408020e381e3c524fcffb93206433f1d0628000400000000000000001088040b86201085a67db9adfc5d84319f888374000000000000000010581480606210a024fdbb514014467d220e500000000080090400004041213dec3bffffffc4c04719f9083d40000000000000000000000000000000000000000000000000000000000000c0428040000024b10490b8a706c19f288404004000000000000000000000000000000042105340402294ffd8d10d833e710888000000000000000010000000000801000c2108a040abd7aeef19a1a467d9611900000000002000000100a8e81333b8770fa33f0b09280000000400008600aef7fd0ba1f867da212d00000000000000000000100000204cdb0ddfc254420cfc1427200000000000000200100010da8ffc3a88d19f7d850c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000004100010804d41826467de614700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000008020003ab9c313a33ea70a9800000000000200000000000000000000000000000200044000001121aff1e226c67d5215d0000000000000204002104926f86b14233dfd0b180000000000000000000000000000000000000000200000000420a360570cf9342d20000000000000000000000000000000000000090000021400084c6a8af19f6685cd000000000000a60bf0902bc67ba21792dbffe064570cfb9c306202440a8be19f34861c0000000000000000001000000050e030c67dc618f0a8f2ef03c2ec67be21970000000005f7f06c2fc67bc219b000001a81f19833e470d106940038090d219f6486b400004000000008020009835c67ed61b70000801004436867ec21bb52380f1b033ef90df8002004201305a36c67dc21c5080005090231be33dd90e580000000000000000000000000000100e0220710cfcac39e00000000000000000000000100681d233e7f0eb80000209e04a39467b761d90000000000000000000000000000000000000000000000000000000000000002000401251231d233ec70f080088110f04a3ac67eaa1e90000000000349f707c3a867e861ef0021e054790cf9e43e20028f719eed87c40028b0303d467ea21f7000000020d905c3d867b9a1fb000000000000000000000000000000000000000000000000000000000000002071071f433f5b0ff8000000010000000000000008000303b8ff19fa988240000000000000000000000000000000000000226c820cf75441a00026101c20a33ded10a8214940b90419eb3885c00000000000000010000e15c840cfcbc4372018858cf81c43a8c0490d19f81888c4044e05c850cf5cc447700e43467af6225780722033db3115805e040890cfd1c4620088d0cf6a446e280823433f3f11dd60208c8cfa6c47a00601e47867d6624300000000004000001c2411f19ef7892400ce605c8f0cf8fc49a0004000078928cf8ec49e00292719ee58944010184a067b32255c0212a19f1e896e04e03c940cf8bc4b82610044c467da626580326433f3113409ac00000913519f6e89b60084d867e9a27180327033e3913a80000000000000002c2393819ee089e40113d19edf89f4000000000000000000110a84f467c6e28100450467dfe2857a0249e0cf46c50bc0294019e808a240114619eba8a385220000000000000783c28a33f2314a0a5f00852067a1a29700000000000000083f29a33ea514f8000000000000000000000000001b0a78cf8945420042a033d85151c0195019ef28a94801ca90cf86c55200655867e762af40215519eae8abc0115819f458acc00cac8cfaec56b300e55c67c6a2b70101456c67eca2ba15d81000e2ba33e5d15f80000000000000000000000000000000000000000000000006195f19e858b0400102058067b5e2c508072c433f4b164a8062c433f151650b2c18092c633e191660b405a200296919f0a8b548052d233cc316b800396c19f898b6e00cb60cfa5c5bbc0296a19ed38b758052da33f3d1700b885c82e70045d067c522ea177c0197619f758bc05e42f217b800a5ec679562f9c0217a19eaf8bec00cbf0cf3bc5fe200e5f4679ea2ff0045fc67d8a3001800c1060c3090046106793a30a1860c3f00861467a9631018980231233d2318a0c5863031a18d0c7063e800831e33f671910c8c00cc88cf67c64a008c98cfc3465200664c67c0632819580232a33edf1960cbc0119719f728cc700865867c9233219980233233e6519a0cd867033a19d0cf067c33e1a0b00a67867d2a343004680679a634300468467b063441a30d1c011a319ece8d2400cd20cf83469434dc021a319e5d8d3069c34f0046a067d1e3530046a067a0e3521aa0d586ac3581ac0d686b6008d68cf3046b835e1af80235c33cdb1af80236033ebd1b1c019b019f448d906c83661b30da06d2008da0cfbdc6d436a1b60db06de0029b619e548db86e03701b90dc86e83750046e867c263761bb0de600cdd0cf44c6f037a1bd0de86f837d100c6f06794e37c1bf80237c33ca51bf0e007003801c10e087083841c20e1870c3861c40e2071038a1c580238833d051c50e3071838c1c70e3c011c619f088e3871c38e1c80e407203901c90e487243921c980239233ed91ca0e507283941ca0e5872c3961cb0e5872c3981cc80239633e231cc0e607303981cc4e627313989cc4e627313989cc4e627313989cc4e5a72d3969cb4e5a72d3969cc))
         else
           (119010, 0x7c80f505e2abb7274aee13dbbf36dd6cf2d7ada84b49d676ccb298f2316061dec2697b6aec55c50b7456c92d1a5974aae9482a82b4fa09be5318a6244b8695f928624ce48fa90dd1f9a3b646c68c7116fa2a144ca87610b4a12a40067f20fc71f4a3e0e7b08f3f9d7139e07128e061bd236e66cd8d7d9ac3351269f0d221a0633f266eccbf992b31e662ecc41184530165f40bcc178b2ea25c4cb8316c92d785998b1195bf2b085530a881503299251fca23143927d24d9c995931e25cc4a9094b928a24fa491490691d523324308844904a207a40107fb8fea1fba3f407e18f8a1ea43d147858ed21d303a2c7298e171bba37406e18d881af635b86b08d541a8e34e867f0cf1197232006398c661858307c6090c0517982efc5d90ba517302d785908b1415b42a845330a59149828fc50389cd138026204a80943126c23f447808e311ac227844888591042205040387fa0f801ecc3d307990f181dfc3b907650e581c7c38907050d9a1b0035986a60d321a3033f86720c7418b431006130c0c17382e085b40b4e16682c685800ae615982ac85200a26141827c84ec09be134824c848c08fe11c823284580840104c20303f907d80ec81d2839807160df81b8833906580c7c189030505f00bac16f02d105880adc155029d05200a0c13b026904b8093c12102350450086c107020103e8079c0ed01cd038006cc0d3016d02c0054c0a301390258047c089010501f003ac06f00d1018802dc055009d0120020c03b006900b8013c02100350050006c0070001, 0x2808000000e498244cce3fefc308581d05183dc0000000000000000000000000000004300122291d3adfffee8c90ae3a09907f800000000000000040000000000000088000f52fff7ff8b60ca3a13908880000000000002000000000002000804069009791ff15a1d07412211b0000000000000000000000000000000400000000200000400809ecfb8394400e84c42520000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000064000502d03e748450e84cc26a000000000000000000000000080045484bf7ff13621c742aa14300000000000000020800037bd786b1263a0b50a58217225daf782e1243a0ed0a98000000000000008000862160538e81342b60000800000000000000000000000000800002142b38ac1483a0b90b180100010801e40361563a0510b48000000000000000400020002000000000000057a6ff1622987428617700000000000000000000000000000000090000200021416c2e07434a17f0000000000000000000000000000000201034000813c580b41d06e8604000200000008a09fffc270b01d073862c0000008014f9fe0ec5b0e836431e008c07d03e300741121950000000000000000000000000000000000000000000000000000000001b778f71863a0f10cf80080000000000000400000004550721963a0850d3800000000000000001000044e0338cf1d03886b4000024b0211a63a12f0d9ef012350740e61b700000000000c009d08435c740921bf0020000cfe054360743461c70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004021d939436c740da1c9000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ec97f1c23a1a70e980000000000020000000000000000000042000004290740e86843b6000011784128e71d09a877c0000000000000000000000000000000010440778a11ca39fe50f08000000000000000000000000000000100008921e43a19f0f507bc0000068dfa0ac768e86643ea03001e3e4743261f900000040000047c1e0f71d0c787ff70103f07408620510102b01b1fa3a18d1048172040808e862c41e004038828e825441ef00e41473ff22150000b3c074830e7f0c43a029c0890a1d0948887e01c860e867444b700821e3a01711498062283a04f117800000000000000000084c2b9131d02388c400000000000058392303a13f11cb3012460741ea23b0000000000000000000000000000000000000000000000000000000000363c48d8e83144830029211d069891c00849073eee24b01601c48873f4224d080034928e85e449e00f01e490742ea2533fa034910e81dc4ae000000000000000000000000000000000000000000000000002040d82523a06312c80000000100000005a02592b1d0db898c00000000000000000000000040c0e04bc742de26784041331d03e89b70084d07407626f00000000080a49b0e808c4e3500e4d473f9a273e0149b8e7d0c4ee0089d8e7f9c4f28042763a08d13d09fc011411d0e18a1530105047429e28a1468c020a20e827451f2018a38e866c52a0000086078a48e8584536008a68e7fc453a008a70e80c453e00653c740be2a180072a03a0cf152c010a90e7efc5528029531cfeb8aac011561d0ac8ab85620042b23a02115a96020ac0e85945702b980072b83a17715e0b04000000504057c741822c505e034af0e86f4592000000000020b8b18e7e645964029651d0a68b3c011661cfa68b3d8031661cff18b485b20042d639fad16c80000050b68e823c5bb0065b473f9e2de16f80000001a2e43a17f173800000000000000001e130b78e85445d2e018b88e84f45d42eb0045d873f562ef6fc061711d0e08bd05e82f817c8022fa3a1af17e8022fc3a06b17f8022fe3a149180800630039fe118180000000000000000000000000000000000000011426047435a30700330639fff184a701260073e7630a186c019851d0818c386203121890c586370066307428a31d0046387422231e18f8010c78e7c6c6420066447407e3258021901cfe08c90652008ca0e7d246560018cb0e7e7c65f80432a3a0cd1980cc86668029991d0d88cd867033a19f0cf867c341300c67873f923421a280234439ef71a38019a41d0df8d2869434d0021a61cfee8d386a03521a98019a91cf428d506ac3581ac0d6e0086b47417635f780735439ec11af0d870086bc7424e3658033603a0191b2900a6c47401e3661b40da06d6008db0e861c6de80436a3a1731b70dbc011b71cfc88dc4011b81cf5b8dc86e837780337239f411bb0de86f437b0046f47406a37c1be80237c39f631bf80237e3a0cb1c00e00704385c021c01d0b68e1870c3881c40e2871838e1c78019c71d0418e407243921c98023923a1251ca0e5872c3961cc0e6873839d004738742fa39e1cf0e807403a300474073eb23a21d20e9074c3a61d40ea07503aa1d5c019d41d0848eb07583ac1d70ec07603b30033b03a05b1d90ec87643b41da0edc011da1d0408ed87703b81dc0ee600876c742023ba1dd0ee87783bc1de8023bc3a1191df0ef877c3c01e00f007843c21e10f087883c41e20f1078c3c61e30f1878c3c81e40f207903c81e50f287943ca1e50f287983cd8033c83a0531e60f307983cc1e60f3879c3ce1e74f3a79d3ce9e74f327993cc9e64f327993cc9e64f327993cc9e64f327993cc9e7)
       else
         if i < 12 then
           (134275, 0x6b92d51da683454672cc7a58bc313061cac28d8092fd45e78ba5d6fdadbc5aeab4a9622abe05706acd157d2ab154dca2b139b26944caa96f5297a4e9495e91cd21aa3f447628e911b2232445d28b7114c226044a687e90df2180411281350091fda3f3e7d84f8e1e3e3be075d8e969cec395471b4e1a1bf937d86eb0db81b2f35e06b8cd549a6b346267c4cdb997c327c6410c65188e310261d0c1d17fb2fdc5f84bd217682e545ba8b6e96d02d865a28b2916192bb8560caa395072990523ca2a144728164f449e2138b26a44a78932922c243e484890291cc231c455488d10e021a6431885c908020e640e88000fc71f743df87b88f641e563c787710ea81d36398c7150df21bca37606e58d911ab234806728cad1940319c62d0c4d188030205e70bc117682e9c5cd0b8d16a62d185858afe15862a2c53f0a46141c27584ce096212aa252049d892e1242245048388cf112e22284290845101a1f483e2878c0ea61d1839c872c0e3e1c4838286cd0d2a1a2033d86430c1417f42f805e30bac17242de05af0b4415a82ae85500a8614d827f04f109c8135c26504bd0960128c24b048908f811bc21b842a083a10401ec03cb077c0ec41d2039707140df41b8036306ac0d2419e032f06440c5418402fb05dc0b8416a02c705740a0813a826804b609381208234044e0868106820003e607980ec81cc037e061c0bd016d02c0054c0a301390258047c089010501f003ac06f00d1018802dc055009d0120020c03b006900b8013c02100350050006c0070001, 0x40fb81119e417ff0d880000000100000000c61306a105fcc36a0000000001022020208da20c7b86fc00000004000110150230db20baf8714000000000000000000000000001000d1e11037482f5a1cd0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000208111771ca417e70ea8000000100084b01d8e720bf087740614090ec20bde878c1ae78151d2418b10f4a140307990627c3de000080000000000000200a0b63d48310a1f5cc040f720c3f87e4000000000000000200110bf8310f520c0e880c0000000000000000000000002821bc7f905e2440e000000000000000000000007e1987f1063f4417e40490220c24884602f811202417b11098101702a41482e3621700000000000000000000000000000000000000000228af2164179110f80080000001c1790e20c28889c00000024e09c879060d44560002bc0c91020c7588be00845882e22231b7ff8132184184511c87e01a45c82e6623d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040007cc611920c3e8904000000000000000000000000000000000000000000000000000000000000000000000000000000a28048082f1a24700000000000040000000002009c3612020c5f893c000924e417a9128800000000000000000000185862248418db12a80000000000000000000001609610610c4b78fd810248418ed12f80109810606c4c6001898905bbc4ca7808260417af1358040593620c2589c41000d26e417a713909dc240513920c1c89e40c0513c20c7389fe80527e417851420a1c19c0713f20c6a8a2c0114620bf78a385260000000a04651c82d8e295800c52c82d8a29b780414920b9e8a740000000000000000000000000000000000000000020001c8c129641801151a8062a0416c3153e00a54c831ae2ad00455482d222ad0014ab10633455e40082ac416ed15880040795820b548ad40000000000000000000000000000000000000000815056482d162b70000000c15e20b4f8afc000000000000108708856c82f022c308c30132bc41831164a100596220c198b2d210185888305e2cd00072cc4185916780196820c448b4c8052ce416c11690b54140516920b9d8b6780316a20bf28b74f602cb51061d45c6080497020c338b905ce0042e84177d1758e020ba1060645e28042ee417371798280a2ee417db17a8010bd10613c5ee00297b20b328be410105f082c1e2fd40217d20b388bfc00860083146303000c60482d963041840c2c00861082c4e30b1c024c1905ff461c31218b840398a20b838c6580318b20c078c74401063482f3e31f07014630831863201910ca0652006654831ca32d0046588312a32f00332c417d7197800399920c168cd40000008208ccc1060ac66f6018cc1062bc67200028cd9059d4673840499a20bea8cf400ccf905d846820029a020c628d0868a0018d110627468e804344418991a40d2e00cd210632469a00669882f4a34f00000000000000000000000000000160fc69082d02351003352418ad1aa8019aa20c128d586b03581ad8019ad20b978d74b0106a882c0235d80335c416e71b0b00a6b882c4a3630021b120b118d906cc3681b58019b520b1d8db06db0066d882ede3710021b820b108dcc00cdd105bf46ec379000c6ec82b463781bd0df600cdf10614c700381400c70082d723850021c120b568e1070a008e1105d2c70f00670882cde38900471082cfa38a1c60e38722004390416e91c9802392418291cac019c920c558e5f80538e4157d1cb8023964177b1cc0e6e00ce59055ec73439c1ce0e7c011d020bc98e8c00874082b323a21d20ea07503aa1d58010ea905bdc7583af2014eb105b6c7603b16014eb105de4766008ec90634c7683b700476c831523b900476c82f763b900476c82b2a3b9c021db20c498ef500877082fbe3bc1de0ef877c3c01e10f0878a008f11062f478e008f110582478c3c900478c82c963c81e58023ca417651e6800a79482bc63cc1e78019e720be78f4400cf390598c7a03d21e90f507a83d61eb8023d4415e91eb8023d64188d1ec0f687ba008f6905f0c7ba0067b482a863dc1ef0f787c03e01f10f887c83e50047c88307e3e61f30fa07d03e90047d082f8e3ea1f50fb07d83ec1f70fc07e03f01f80fc87e6008fc1056ec7e43f41fa0fdc011fa20bfd8fd87ec3f61fc0fe07f03fa1fd0fe87f83fc1fe0ff07fc3fe1ff1000800400200100080440300480082b424022011010808404202101080c406203101880c408204102081200901905adc810408204102081440a205102881440aa05502a81540aa05502a81540aa055022811408a045022811408a045022811408a05)
         else
           (151471, 0x57b4ae715abab075520a49546ba89b50bea07d3e427884e6e9b3d337a62a4bb29679278a4b248ea90c9212a3e4474e8889071a079407e7f80fc31f493e227b44f4b9e5c3c4277a0ed59d673a5c73a8e559c70386c6ff8de19b88358a6ae0d3f1a44346e67d8cdd190b31fc62d8c3e9870306e5fecbf717b42f4e5db0baf97252dd45ac0b3c16392bfc5710ac4154d2a805418a6694c029665298a4c948c2898504c9ec939e26c44ca898e931026064bd897492dc259e4b0895a927b248248188fc91ec23be47488e2918d230043d485d107f20e440e88008ff41f6a3ea07cd8f8e1ea43d1479c0eff1de43ae473e0e441c6e38a870e8e101c06372c6df0d861a9a35006998cfb19dc32d86548c9c18c8315c60c0c0b17a62e6c5c70b8116e82d9c5978b2215d42ab453a8a3a140227d04f389da139a27004c209461272240447a08bc110221d0433882e1042205040387fa0fda1f803e987c60f721dfc3b907650eb01c7c37386ae0d4219a432e064f0c2e18282e885c40b6e16a82ce85900b0615d82b4855c0a9e150829a85280a36143828084c9097812bc2510495091011ec237046108a8111c21d042d0840104c20303cd07800ecc1d3039906c20d501a3833a065a0c80189830605f20bb016f82d2058a0ae0155829e05220a1013b826a04ba0940121823604520870107820203ea07a00ed81ce038206d00d3816d02c0054c0a301390258047c089010501f003ac06f00d1018802dc055009d0120020c03b006900b8013c02100350050006c0070001, 0x28201646893d7623b180411c24f7a88fc24a03c8e92792c48a0000380689092788c49600000000000410042092424f308944000000000000000000000000000000000000000000000000000000000000000000000000000993524e49e3f12b8000be060939278244ba0018979275bc4c260189792759c4ca0202899927bcc4d7000041681093024e9789bc600513624f7589cc00000006c9e1276044f60000005000000c89e127a0c4fe000000042e0a89d1278f4502b7f01e4dc939ae28500006d81b27a49f43144f00a50893eb228d0000000000000000000000000200f07728649ee9149bf01251493d6e299700729249d2714d80001a53893dca29e1508280595024eea8a9c801ca99276745560000000000000000000000000000000000000000000000000000000000000000000000000000000000029e55893e7e2af000000000000000000000000000000000000000000000000000000000000000002424ab92742c5660000000000098342b049cbd15ca010ad9273cc57600000000041495d24f3d8afc0000000104858093e822c500072c449e331638022c849e5b1658280a2c649da51668010b39272ec5a2c0296824f428b5d0052d449e3b16cc0196c24f058b74601cb59274c45ba000038b8127c745c70065c893db22e900101c5cc93e5a2eb06024b99279745da00297724f298bc50085e093bf62f50045e893c062f70014be1271b45f700297c24ea18bf4000000000000000000000000000000000088d2fe49e991810c1f00860893dae30b00218424e4d8c2861a0d01660c93b6630f000c62093c2a3130000000000000000000000000001001e4c412784462831b000102463493bee31f80331e49ccd1910c9400cc912768464e2018c912792465032d00219524eb28cb065e40299724f718cc866a00433849e9b19d800a67493de233d40219d24fa48cfc011a024f8a8d0cb80933c49d7b1a3900a688939da349c021a224eeb8d2c0031a524f598d3680534849d1d1a70d4c0086a493c5235580335249daf1ab0d606b835e1af0d8c1c051ae24e378d9400cd99274fc6d280436649c411b5900a6d493bda36f400c6d893ba23710046e093e763721ba0de06f437c1bf0df87083861c3e010e092750471380438649f331c6900a714937de38e1c80e487283961cc80239849f251cd0e740000000000000000000085539a49d211cf900a7389394e3a10014e81271ac7443a5004744937923a50033a449ce51d30ea440093a649ed51d50eb075c3b1100c75c939be3b21d90ede00ced1277047703b90033b849bd31dd80039de24f488efc011df24e1e8f007843c41e20f18796008f212730c7943cf00479893be23cf0033cc49cd11e70f407a6008f4927a8c7a83d70047ac93d5a3d81ec0f6c011ed24ef28f707be00049ee24dc48f787c2008f81278e47c6008f81270347c43e41f20f987d6008fa1275247d43ed0047d893ad63ef00073ec49c691f78023ee49cdb1f8a00a7dc93da23f38033ee49c1f1f90fd07ec3f61fc0fecc031fb24f668ff410107f09370e3fc1ff8023fc49c631ff10040120024f9a900c00540049dcf201101080a00680893d52406203102081040a206103081c40e208a01103126d6c82041220a105600d049274a482e009051272cc82f00682893dfa41820c80241849ec720d106883600906126e1483441f00341c49b4920f10808404222111088848424213109885042821410a885442a21680242a49bc721610b885c43021810c886443221910d086843421b10d887043900343649dcb21c10e087443a21d80243849b8321d10f087843c21f10f887c43e220110088044022111088844422211110888444222111088c446223111888c4482241120890448224112089280444649ecb225112889444a225112889544aa25512a89544aa25512a89544aa25512a89544aa255122891448a245122891448a25)
 else
   if i < 20 then
     if i < 16 then
       if i < 14 then
         (170426, 0x505e9fa53d527584e2a97992d4256e4a529399256247048588fbd1d92374465e8bc913fa247441687f90d3a16e426c7f8cf6a9ec83d20795cf0e9de53b4e75b4e9a1cf9397e7204e3a1c3437f06edcdd51b6d366a6ca0d749adc348a68e0cff19f1336a65e0ca018bd31066128c0817d42f8e5e2cba917142db25b30b4a16572c365780ad215642a5653cca5d948128e850eca1713f527d04eb49d0139326ae4c7897312ae24e8499c91791f7237e46c88ba1167225e43dc87510dd21a0430c845907e20e24190814101b201c3eac7b98f661e5c3bd875d0ead1d403a4c7430e481c7638b87108e141c0e372c6df0db11b4835a86988d241a2e34286680c97191431f46380c6318562fcc5f30bd917982efc5c28b78167c2c1857c8ac115682a9c5370a61144e286850689d5139026ec4c10975127824bc49109151210233446008b3114c2264446087f10e4219442c084b102620183fc87ec0f681e9c3b707350e501c6c38707010d921af035786a20d2a1a2033d866e0cc21950323863a0c5a188030985db0b9c17042da05a70b3415882aa85480a7614b829085140a0e13e827684e009a6126c247048108e8119c22d044d088010cc21303ee07c20ea41ce038f07040d2419e032f06440c5418402fb05dc0b8416a02c705740ab413a826804b6088c10b020903f807bc0f101d5039006ec0d701a10328061c0bd016d02c0054c0a301390258047c089010501f003ac06f00d1018802dc055009d0120020c03b006900b8013c02100350050006c0070001, 0x2004296068a914c95c5673ff81029c5336115b8401256ca62762bb00001ec0e159299478b053f00d2b4530e7162800000000000000000000000000000000000000000000000000000000000011f258ca64522cb6c041622986f8b3d00859ca62862d360380f2ca5325116b80d01a5a4a646a2db40216d2985d8b7dc0316c298778b840fc0716d2989b8ba7e01cb814ca2c5da100e5d4a660a2ef6004176299618bcc47e03cb914cc0c5eae00e5dca62462f70000000000000000f4be94c55c5fa008c014cb946064018c014c71c60830700000012084c094c2c4613006614a63a630f004620a64e631300000000000000000000000000000000000000000000000000000000000000000000002474c414c5ec62a000000000000000000000000000000000000000000000000001038d83105333918d0c7c0118f298f98c8600cc794c374646004326532db1948023285326719592020c994c11465a00432e53301198801999299758cd4805334532ab19c8010ce14cafc676c8083365336919f0cfc8c0519d299258d0c0031a3299978d240202cd114c23c69034d3807346530d91a7802350531351a90d55f00934c530d71ac0d6c00000000000000000000006861356530b71af0d8d0086c4a65723661b380063645300b1b3a4039b2299228dac011b6299af8dbc00000000000000000384d368533591b8e010dc14cdcc6ee0066eca63b6379c021bb298c28df6c031bb299348df87022018df14c234702006704a644638528041bf298338e14805382532091c30e2c011c5298af8e37e01ce114c1b47226018e314c454726c029c7298e18e540031cb299208e64dc051c8298a78e7600ce694c43c73e008e794c93c742008e794bf747430043a0532431d20ea400ce994c2a47503ab8033aa532fd1d70ec60053ae531c51d90ec876a4018ed14c62c772006774a66123bd004778a64b63bf00477ca61da3c14021df298908f0878a008f114c65478e008f214c7fc796008f214c1e47943cf00041e6297d88f387a2008f494c44c7aa008f514c5bc7ac3d81ec0f707be008f794c8bc7c03e21f20f95c031ef297d38f987d03eb000000000000b4fa94beb47da008fb14bf2c7dc3f10047e0a619e3f30047e0a5f1e3f3700c7d8a61fe3f41fb0fe07f43fd3c041fa2990d8ff8800400201101080b40190094cbfc81040a206103c008818a5eea40f00340e53353208104882841700220b297f9906600d0514bfb483041a20d107083e0090794c7048420090814c864844422212109885200442652fc921410ad008850a663642d004854a61d642c21780242c5318921710c0867006860a66a243421aa0110c94bf4c86c43821c802438531bd21d10f087a006878a602243e21fc01a1e2989e9100884444222111d8054405310d223112089044a225113089844e22711408a20091414c42c8a445422a11540122a297da91588b20068aca5fa24598034565313322d11688b845c22f80245c531fd22f11808c046023011888c846423311988d046823411a88d60091a94ccb48d846c23711b88dc4710048dca635a47023811c88e447223a11d08ec47623b11d88f20091d94c4b48f047823d11e88f847c23e11f08fc47f0048f8a60e247e23f80247e5331924012009004810034805331724112089044822421210908484243121890c4862448024865336524412209120092194c3e4910488244122891448a245122891448c246123091848c246123091848c247123a91d48ea47523a91948ca46523291948ca46523291948ca46523291948ca46523291948ca47)
       else
         if i < 15 then
           (191043, 0x4cd698b52f7a5b24ae891d521ba3f847768df519d22f8457289f1137a23343f086f90bb213e41fe83190462051402a7bccf0c9e0c3ba67668eb09d2439d272ace391c3938026f20ddd9bae36e66d98d969af335746ab4d369a32339666f8cd89975326e63f8c60986b30645fd8bdd177d2ee05d8cbab17492e205c0cb65168c2ca05848aec95cc2b245564aa6151229b0532ca479482289250f0a0193f627d24f709e793c227084ddc9b5133025ea4ae8941127524d048b08fa11e723b446808b3112c223e439086b909d2120415480d8fe21f4c3e647c60f541e8e3ce87810ec91d783abc7510e671c5e37d46f40db01aec35a46ae0d2319d233706678cc2191231f06378c34184e30686068c0017e62ee85c08b7416ce2cb85908b1415b62b385608ab414f629b85308a2913e227904d5899e13222564490891411b8233c46108b510fa21c04318856109220f041788220fd41f743e807c30f6c1ea43ce078f0f041dd43b4075b0e461c5838486fc0dde1b8836a86c80d761ab833a06670cb4193432006330c4c186430605ff0b8c16e42d6059f0ace15682a685400a6613ec27704e109a8131c25d04ad094011a022d844e088210d0213841a07c00ea01cd838e06ac0d2419e032f06440c5418402fb05dc0b8416a02c705740ab41500293050c09e4136025f04a4091411c022b043c08440ec81cc037e06c80d28198031605f80b881390258047c089010501f003ac06f00d1018802dc055009d0120020c03b006900b8013c02100350050006c0070001, 0x30018c71747b4642280831e5d403192a0020c9174b34652b00e648ba41a32d0c041962ea408ccc0000000000000000000000000000000000000000000000d078c93265d3b519b8a020cd174dfc676200499c2e8c88cf4e01cce174cdc68280083405d4151a280501a684ba71234900c061a22ea0f8d2da0093485d2b91a8b4039a52e8c48d486ab6018d4174b846b34029aa2e9be8d6f0086acba41e35d201b0246acba6823630046c8ba5b636706024d89748946d20066d0ba40636bc021b32e8ca8db780536a5d4251b980063725d21d1ba800000000000000000000000000000000000000000000000000000000023b0dc9744746ee00000000000000000000000000000000000000100a43785d3f91be0e0400ce0175114707006700ba71e3858033845d3291c4fc039bf2e9908e2e8053865d14d1c6ce020e117453c71e006720ba3d23930033945d2611cb8023965d2d31cc8019cd2ea158e707383a16014e79748cc7483a78033a45d31f1d4a010e99743b4757006754ba4123ae1d88100a3b05d2b71dab00a760ba86e3b70000000000020c4ed974d347743bc1e0c8063ba5d12f1e0ee020ed9751f4787006780ba72e3c508073c25d1b51e380000024080f09746ac793006794ba63a3cf100c798ba3ca3d1400c7a0ba4823d530073d05d3791eb0f607b03dc1ee8019ee2ea388f787c20067c0ba1e63e328041f02e8598f9c4031f22e8d48fa400107d0ba5663eb8033ea5d3d11f70fcc0087e4ba7523f50033f25d14b1fa0fdd0087e8ba3c63f9c021fb2e9c38ff07fa0018ff1744a47fc4030034025d3d7202101c00d01174a5c80c408206103882041310042082e8d3905082c419c0220b2e9e290770054165d24520ea00a834ba2de41f00483cba416420210109c0032122e87f909c012132e95690a085042dc022142e87e90bc00885cba6964310022182e9a790c8866002a192e8dc90d086e0044365d3c121c10ec00543a5d25521e80110f174c5c87e00687cba6ee441000c87cba0fe440221110c012212e87c911088c449004890ba54644b8034485d38d226113089c451a01513174bec8a6009141749c48a60044525d1a322a115c0122c2e9ec916f0088a8ba3c245a22e117600d1697477c8be00445e5d0e523011888c84650034645d43d23311988d2402a332e9b991a88d846c23711c08e30068dcba3ea4730034725d33523a11d08ee0068e8ba0fa47623c11e400d1e1748fc8f447c23f11fe00d1f17434c9004822418024825d3532428024825d0a7242121c00d219748ec9104882458024885d15d24580248a5d19d246123c012462e8f892389204922498024905d251249125092849624b125893049b004930ba2fe49a24e127093849e25012809444a2252129094a0092917508494c4a625412a09504aa25612b09584af0022562e8b692b895c4b025812c89644b425a12d096e006968ba67e4b625b12e09720092d973fa49704b825d12e897a0092e9745ac9784bc25f12f897c4be26013040125f2e80293009844c226113089884c50022612e8be9314012612e83d931098c4c7004988ba3364c626313209904c826413289944ca26513289984cc26613309984cc267133899c4ce26713389a04d02688024ce5d25f26813409a04d026813489a44d22698024d05d207269134a9a54d2a69534a9a54d2a69534a9a54d0a6853429a14d0a6853429a14d0a6853429a14d0a69)
         else
           (213295, 0x48768ff91f8a3b146ea8ab1136a232444a87690cf216442ae8429068a0c4411881fd02320393ff47ef4fc29f463e18785ceb61d5f3a347388e4e9c65385a6fccdf31ba837366e38dc09b4536146b48d629a8134e8699cd2d1a2033be6748ccc995e32a26464c8618d431326178c1217eb2f605e8cbb3972a2ddc5ad8b3896642c5857c8af295d82b3e5648aac954c2a265418a6694c029665298a36943527f24f009c4137b26dc4cd0993931a261a4b5096392ba250249d0933922f2444485490411cf238446208a691402266449887510b2214a426082f9052208a40e0815901e20223f607d00f931eb63d3878a8eda1d9a3a5472d8e221bd437746e80dc31b6c35f46a28d381a5633c86728cd81940324c6430c7918d8317c6290c45187030005e40bbb175c2dcc5b30b5916982cfc5990b2516302c2c5698a9a14c229505238a3a145a27d04f389da139a27004c4097b1284242847e88c5111a2200439886610b2213041f88060ff21fb03ef87d20f341e343aa87480e761cb839087140db81a90335865e0c4a186030585fe0be217902eb85ca0b7a16c02d185960b1215f02b785620aaa152029d8503099412f42580477087e10c8212841808160ff81f883b907580e7c1b3835a069a0d00199832605dc0b8416a029c051e0a08125023d0460088c10b020903f807bc0f101d5039006ec0d701a10328061c0bd016d02c0054c0a301390258047c089010501f003ac06f00d1018802dc055009d0120020c03b006900b8013c02100350050006c0070001, 0x6e01ce01a093c716a00e70cd036238c1c88b00a38c681651ca8806394681691cc8000000000000000000000000000000000074499c9340728e7550093986820f1d0a00a73cd00de3a21d28002002a748d02163a9700c748d02363ad4021d53410a8eb876a0519f02e744d02b23b70033b6682571dc0eec011dd3406f8ef077f006780d03fe3c41e38101278cd047a3cb00073c867ebb1e58023ca67ea11e68001279ccfd1a3d18021e8340558f54000000000000000000000000000000000000000000002382fcf319ff247ae000000000000000000000000000043a9eb33fe38f687be00001e7bcd035a3e10047c0d02763e300000f3e4681ab1f38023e6681df1f48023e86806b1f58010fa9a031c7d83f110041f733fbc8fc87e83f81fc80063f867ea91fdd00a7f4d03864010047fccfe2240020180400e402681a9203102081440fc0220433f70903c2402d0319f99482441700341667fc520c800a830d034a41a20d80241a680a920e107c0120f33f959086805420681ef213d00a844d02124294022143410690b400d0a99fdb485a802a153406590b885e20190b9a04fc866300e858cfeea433f00c854d039e435004868cff8643700180f43267f0f21c10f40121e3405390fd008878d040e440221111e00d111a01a489044b80344667fe3225113400d139a065c8a045100345067f8922911508ac4590034586824d22d80245a6825522e900645a680c922f801a2f33f9991840123033f9491888c8467002233340d191a08d446c237801a373404f91c08e44738034726807923b11e08f20091e1a04f48f447c23f120600d1f9a04d490448380224033ff8921580548068035243121891048d100c910cfcae48d004918cfdfe48e248124600d239a055c92449424a125893049a24ec01a4c340a192740124e340dc9278942009279a02e49404a30034a268019252800a948cfd724a62548024a667e83254e0112899f964952006954d03f64ad004958d02964ae25712c89644b30034b067f1f2598024b267f6b25a12d897200696ccfb7e4b825d12f40125d33f5a92f097c4c026013089844c2262131c01263340b793240126333fb893209944cd6015319a01249984ce26713409a04d226913509aa0093519fc349ae0069acd01364d98034d467fad26c13689b44dc26ec01a6c33ee393709bc4de270138401270340d093889c70069c0d01ee4e50049c4cfe164e42738024e4680672738024e6680c327413a09d44ea27613b09db0069d4d02a64ee27713c09e04f10049dccfd624f02798024f26801f27a13d09e84f627b13dc0127b3402393e40127b33f0e93e600d3d9a06649f44fb0034f867dc527d13f09f84fc27f13f89fc5002801400a045022821410a085042821418a0e0094119f9a4a0f006a04cfb16506284142400d4199f98ca12009421a067ca1450a2851428a1850c28680250a67e552861438a1e009431a0104a1c50e2871440a20511004a1ccfc32510288144c01288340839448a24513004a20cfcc25122891450a2851428a1450a2851628b1458a2c51628b1458a2c51828c1460a3051828c5462a31518a8c5462a31518a8c5462a2d516a8b545aa2d516a8b545aa2d516a8b545aa2d516a8c)
     else
       if i < 18 then
         if i < 17 then
           (237167, 0x435885a909921254230821102220053f987e3cfa99f143e0e7be8f769eb23cee79a8f181ded3bc07684eca1d5a3a3e716cdee9ba536d06cc0d7a9ae8355a6a80d339a5a349a6850ceb99ca33226610cbb993e320c63e4c601888309460f4c0117f52f785ebcbbb973b2e065bd8b5f16852c9858fcb1915f52bd0576cae715c12b68569cab6153429ee52f4a5814a328ce50bc9fb13bd27604e8c9b5133025f04bac96f12a524da4980929921b241c48048fa11e7235c45d48b4112d21e642e48409049202240107fb8fea1fba3f407e18f8b1efc3d107860eff1de43ae87410e751cd038bc6fa8dbd1b6035d86b48d311a48345c66f0cd11988323063f8c7218ca31606258c3e18082f245de0b8416962cf85988af915822ad05538a9a151a2a005398a6614b2288450a0a0713f427b44da89a8133625884aa8948121e240847a88e811b6233846088b4114e2268430882810361f8c3eb079e0ec21ca438e070f0daa1b2035d86ae0d42199c32d064d0c8018cc31306190c1817fc2e385ba0b5a16802c985860af215b02af85520a34143426984c6097212b024f8492090a11e0235845e08a2111021b842a083a104020183f607d20f701e783c2076a0df41b8036306ac0d2419e032f06440c5418402fb05dc0b8416a02c705740a0813a826804b609381208234044e0868106820003e607980d701a10328061c0bd016d02c0054c0a301390258047c089010501f003ac06f00d1018802dc055009d0120020c03b006900b8013c02100350050006c0070001, 0x110041f439c768fb4050187d4e79423f10047e0e71ea3f21fb0fec000000000000000000000002f1fe39d408ffc000520039e6a900c000940273ba7202c01a0139d6a901de01cff9ce4d4813e019009ce8ac81b4804a0339dcf903882841620b900a82ce772a41b6015051ce36c83441fc0220e39db7908c0000d42473cd121310a418094227394721410af008850e744a42f00150b9ce364862000000000000000000000000000000000062390b9cf03486a0000000000000000c048430738bb21b802438739cd21d8803a1c39dfa90f40121e39df690fd00543c738c3220110d80544073c93223111e00d119cec5489444c227801a2839e4e914ce01d129cef0c8a44558034547392122c11688ba0068b8e73f245f0048c0e78fa462231801a3239d69919c0123239c54919c60108c8e71ae46a237b00a8d4e769a470238801a3739c4b91c08ea0091d1cee8c8ee00191d9cf05c8f20091e9ced5c8f847f004900e78f648380347e739df241c01a4039dc69210908489180748273ae9244122091848e249124892a002a4a39c94925c0124c39d10926c001d269cebec93a00449a7389924e12789420019281ce354946009289ceb7494b006944e776e4a70034a673b7f25412a895a006954e763e4ad40225539dbe92bc0125739d1a92c09644b58034b2738cd25b8024b6739f125c12e897a0092f1ce7b497c4be2601308986006988e72024c78034c473a4f264132c0054c873a6b2658011329ce84c99b0044cc73cdd2688024ce73af72688024d073b9b2698024d07391726913509ac4d626c13689ba009371ced1c9bc4dfc0226d39df593840126f39cae93809c44e30049c8e79964e70049c8e714a4e627413ae00d399ceb449d68044e873b992768024ec73b6527713bd0089d8e75624f02798024f2739c727a13d89ee0069e8e73724f627c13ec0127d39daa93f09fc4fe27f1400a0450340228039d2b941680550073b97283141c0128339d34942600d411ce074a1050a28680250a73a5528680250c73bf32871438a1c5102891450a2851628b80251673c0928c1460a3451a28e80251c73bbf28f1478a3f006a38e76f6520291148c00d481ce064a445242931498a4c52829414a8a5452b00352a73b81296c01a9439c5394b0a5e0094b1ce4cca5c531004a5ce75b2531080752e73b89299802530739f729914d0a6a8045307381729a14d8a6c53629c80114d9ce28ca7053829d14e8a7853e29f14f8a7e0094f9cee3ca805402a01508a845422a21510a88547004a88e74ca5462a38011519ceecca905482a41520a9454a2a61530a9854c2a71538a9c54e2a81540aa05502a91548aa45522aa80255273b932aa1550aa85542ab1558aac5562ac1560ab05582ac1560ab455b004ab0e73ba55a2ad1568ab455c2ae1570ab855c2ae1570abc55f004ab8e76f255e2af1578abc55e2af1578abc560ab05582ac1560aaf557aabd55eaaf557aabd55eaaf557aabd55eaaf557aabd55eaaf557aabd55eab0)
         else
           (262607, 0x40c680a900e9fdf3fa47db8f9a9efc3d847a28f3e9e703c6a78a0ef39dda3b3e7648eab9d1f39cc72b4e391c6538586e54da31b3935fe6bc8d729ad8353a6a40d419a76347a68c0d1199e93360668ccb4995c32466458c8498d131246164c0e98102fb05f2cbc917852e965c44b8216cb2d225960b2596122c0a57e0adf95872af455b4a9a94fd29e052dca55149d28c850a8a0e941028064f2c9c8138326964cf8998932425d04b6c967129424b848888f491b0234645a48971121222843708519096211241f082190091ff83f087da8fa81ee03d8c7ab0f491e783c0c77b0ee91db83b3c7610eb51d503a6c7318e561c3c38446ec0da01b2635686910ce919b8333c6610cb51950326c6318c56189230f06178c22182a2f745e80bc3176c2df85a30b3916582c7c5890b0515f02b005598aa615322a3053f8a7214ca29605100a13140c27344e009b3134c26644b08954128e24e849689201226241846708c11112214440b07dc0f481e5c3c5077d0ee01cdc395071d0e201c0c37b06e90d601a8c34b065e0ca2191031b862a0be416e82d685a00b26156c2a705410a68149c28d04e209aa1274248048308ec11a422e044f088410d4214041b081c10041fa03e7075c0e841ca038706f40d0419a032706340c3418002f305740ab41500293050c09e4136025f04a40868106820003e607980d701a10328061c0bd016d02c0054c0a301390258047c089010501f003ac06f00d1018802dc055009d0120020c03b006900b8013c02100350050006c0070001, 0x2009132008e489f006899004ba45022a9c02113a0034c8ac45b0000000000005c8b90052245f00345e80197230801a3040064918c0088c5000c64650048cd006f646823511b400546e8001123811cc4002d1c20089c8e847760151ca0084c8f047b00151f20068c8fe0091f9ffc94902006900ffefa48300348280081242b00a9010025e486245801a45400c59234000000000000000000000018614888009324780000803291d0044249224aa01124a008d492c49824d127400549c7ffff24f12809444a70034a68034d25412a89560044aa7ff27256c01a563ffd292c09678044ae802af25a12dc00d2da0000c9704ba25e8024bc8019525f8f012971004e24c30034c28024726288064c28012d263131c012634019c93209960069950050a4cc267a01133a00cf49a60044d28030326a135c00d35a00b0c9b28044d47fff126c801a6c4012193689ba0069b4fffd64dc26f138400d382005cc9c600939200c849cc4e62748024e8800792758024ec8021f27713c400d3ba003a49e04f227a801a7a4010e93dc0089e8fff1a4f627c13e89fa0093f2008949fe002a7e4008b93f8a0200940200334a045042831424803283400ed9428a1450d002287401639444012874009e9447008a19002c2513003512802f728ac01a884011b9450a338045127ffa928cb00aa29004a651a28d14740128f401b7948400d47a00644a40522291149600d48a00b04a4f804520800a329314a6008a4d0022652a29614b4012964008894b8a5c53029914cc00d4ca00684a6853629b14e0a7053a29e14f0a7e0094fa00614a80543004a80ffd825422a2801aa14007e9514012a2400489518a93006a8d0070a54b004a95004d254d00354a802672a61530a9854e2a81540aa600954a00d84aa85542ab1558ab05582ad8025587ff592ad1570ab855f004abd00626561004abd0022a5602b11588ac85642b3159c012b34010c95a0ad056a2b515a8ad856e2b715bc012b73ffb895c0ae05730035707ffe92b915d0ae85742bb8025748000f2bb15e0af057a2bd15e8af857d004af90045a57e2bf80257e803492c080257e7fff92c0800aafcfff16581c022be4019d960c012c0401259608b045842c2161400d61200754b0c5862c31620b1058a2c5801ac43ffc49628b1858d004b15000ba58c2c71638b1c591004b1d0056e591004b1d0023a5902c81648b26009642000d4b245942ca1650b2c597004b29003a65962cb8025947ff872cb1660b305982cc1668b3459a2cd1670b3859c2ce1670b3f006b350049259e2cf1678b3c5a180359c8020f2d01680b405a02d01688b46006b410033e5a22d11688b445a42d21690b485a5004b44fff0a5a42d21698b4c5a7004b490033a5a62d31698b4c5a62d31698b505a8ad456a2b515a6ad3569ab4d5a6ad3569ab4d5a6ad3569ab4d5a6ad3569ab4d5a6ad3569ab4d5a6ad4)
       else
         if i < 19 then
           (289696, 0x38547074df01bd337346e34dc01b7336cc6d64d8f9ae735b46a84d341a2f344467a0cd699a033266618ca6991531ba61c8c329858303e6048c0297cd2f2a5e20bbd976e2ec25d50ba3973a2e5a5bc0b5c16ab2ce058c8b1295e82bb65684ab4952e2a425450a6d94a2292a5220a2714412868509c9f713e127a84e689c69354268e4ce898092f425764a04924923c240847dc8df11b1234845b089a112721de43888549071207040ac7f98fb51f503e6c7b18f561e923c447820ec81d763ab873b0e691cb8393c70b8e0a1bfa37086da8d7a1ada35806a98d461a72340467a0cbc195e32886340c5b189c30486028bf817d62f785d30b9917182dfc5b90b6516b02c785888ad815962af85588aa414d8297c5290a1a141a28004f989e6135c26844ca098712f4250849a89281236238c46b089e10c8215c425083d1060208c40b08090ff81fbc3f107d50f901eec3c187760e761cb839087140e0e1be837686e00da61b1835c86ac0d3e199832c864c0c7e18c831286180c1617f82f885b90b0015cc2b3052e0a42145028384fa09da138026984c6097212b024f8492090a11e0235845e08a2111021b842a083a104020183f607d20f701e783c2076a0df41b8036306ac0d2419e032f06440c5418402fb05dc0b8416a02c705740ab4150029304b609381208234044e0868106820003e606ec0d701a10328061c0bd016d02c0054c0a301390258047c089010501f003ac06f00d1018802dc055009d0120020c03b006900b8013c02100350050006c0070001, 0x10049551a9fa4ac2579c03a544695792c096a0069691a53a4b625d12f09804c2262a01130a34fbc98e00931a3580c9904cd0034cc8d49f267801a6746b7d934600d33a356749a44d34022684697993548054d48d38526c13709bc4df8034dc8d4752708024e28d6792728024e48d5e1273800000000001606a9c11a9ea4e827513bc00d3b234d7c9dc4f027a8024f28d2ed27a8024f48d28527b13e09f44fe27f1408a045042848c03a8146953942401284469fa9428a1a002a8746b8594441010a191a85251028a9003a8846a4d9450a320045188d64328d80251a8d57528e900aa311a67e51c28e147c00d47a34adca42006a411a79a52229314a7008a491a4c652a29614b0a5e006a5d1a91253029814cc008a651aa2653429bc01a9a4693094e0a7453d80353a8d59929f150400d50235074a868045408d7052a28025428d48f2a2151c012a3469f49520a97006a8d1a5aa54a2a6153c012a746a9d9544012a746a139540aa600954a3521caa85570035568d4df2ac8025588d5092adc01aac46b6a9570aba00957235484abe100855c8d3692b01588ac600958a350b4ac85642b48025688d6e52b515adc032b14691e95a8ad8571004add1a94e5702b915c8aea0095d235b1caec5762bc800aaf11ab7657a2bd800aaf51a7c257c2bf15f8afc5802c08025808d2552c11614012c246ae99618b0c589c022c14697b9620b1458bf00cb051a69658c2c71640b24593004b211a8425922ca1658b2c59a2cd166d008b2d1a7ca59a2ce801ace46b9e9678b3c5a02d0168c012d04692f9688b485a5004b491ab9a5a62d316a0b505a9004b511a8aa5aa2d616b0b5c5b1004b5d1aada5b02d816c8b660096ca3541cb685b7004b691ada65b70022da469ee96d8b705b82dd16e8b745bc2de16f8b7c5be2e01700b8200970235444b845c320157023552cb885c42e21718b905c82e41728b945cc2e61730b9a006b991ab6e5ce2e71738b9c5d02e91748ba45d42ea8025d28d3d92ea801ae9468d79750bac5d7004ba91a59a5d62ec1760bb05da2ed1768bb45dc2ee1770bbc5de2ef1778bc05e02f01780bc05e22f11788bc45e42f21790bc85e62f38025e48d50f2f31798bcc5e62f417a0bd05e82f417a8bd45ea2f517a8bd45ec2f617b0bda0097aa34cccbd85ec2f617b8bdc5ee2f717b8bde0097b2348e4bdc5ee2f817c0be05f02f817c0be05f0af857c2be15f0af857c2be15f0af857c2bdd5eeaf757babdd5eeaf757babdd5eeaf757babdd5eeaf8)
         else
           (318313, 0x371e6d50d8c1adf354c69b4d1a9a2834366788cd5199d32ca6560ca5993e326263e0c6018b3314c61b4c1a18272fde5ec8bd297982eb45d34b8a97082df65bb8b5b16a92ce25990b2b964a2c245814ae695c02b0655d8a9e152f29ea52f4a58147728d450c89fc13eb27644e949b3132e26424c5096d92ce252c49789289218241647388e091b422f845bc8b1112a223a439486c109f20ca4160825903e2062409080b900a1fa43f147c68f801ee63cec7970f211dce3ab87508e941d0e39e87208e341c4e38686f10dd51b3a35906ab8d4a1a7a34c067c0ceb19bc33446620cb7195432746480c8318ec31a46188c2417d82ec85d28b6d16c02d4c5a30b3916582c7c5890b0515f02bac5598aa61532298452a0a1c141e275c4cf8992130a25344a00933124c246448608ff11e4239446c08cb1126221843c886c1068209c40d080d10001f1c3dd07820eea1cec39707210e281c1c37d06c10d681a9c34d068d0ca8191c31d062d0c40184c30305f90bd8177c2e905c50b7016ac2cf05910b0815dc2b5055d0aa0150c29b04fb09dc138426a049b091c120423a046708b41134220040807f60fb81f083d4078e0ee81d683a007260e181bc836c06be0d481a2833806560c78188830405ee0ba816e82d005860ad8154829c04c8095c125023d0460088c10b020903f807bc0f101d5039006ec0d701a10328061c0bd016d02c0054c0a301390258047c089010501f003ac06f00d1018802dc055009d0120020c03b006900b8013c02100350050006c0070001, 0xa13402a824da6f942c0032854d931943400d43a6d5b4a23006a1d366ce5130035149b4b728b8025169b4c928c1468a3b006a35368e651f004a3d364ea5202918025249b3d929314a0a5052c296c01a954d9f894bc012984da9994c8a685378035349b63329cc01a9a4d92c94e0a7a0094f26d334a7e200ea79367ae5402a1151ff010a713676a5462a48025489b28f2a51530a9c551004aa13698e5522aa8025549b59d2ab1560ab055b004ab93695a55e2af80255e9b3b12b0158c001d58a6c9a4ac8567c022b14d95d95a0ad70045689b2b72b680256c9b33d2b715c600d5ba6d7f4ae4573004ae536cba575c022b84db1395d8aee006af1366be57a2be83012af13641657f004afd369ba5802c0160c00d60a6d48cb08585004b05362fe585004b0d36ca25882c4c01ac44da259630b1a100eb153682e58e2c81654012c94d90a9650b2c597004b2d3671e5982cd80259a9b5e12ce167400d6726cb54b3e00459e9b4072d01688b445a42d316a0b545ab004b55366965ac2d68025ac9b1e92d716c8b660096ca6d57cb685b42da80116da6cd44b73006b6d36b1e5ba2dd16f0b785c18035bc9b4412e01708b845c5004b85363165c42e38025c69b6852e4c01ae24d88b9720b945cc2e61734012e64da2b9738ba05d02e91750ba85d62eb1760bb05da2ed8025da9b27b2ee177c012ef4db189786008bb9366ba5e02f08025e09b35b2f11790bc85e62f317a0bd05ea2f517b0bde0097b26d204bdc5f02f88025f09b6b32f917cc012f84d8f797c8bea0097ca6c91cbea0097d26d9f4bec5f62fb8025f69b1d72fc17e8bf45fc2fe17f8bfc5fe3001808c060098026c96cc04604302181c013024d9c69818c0c608304182600d81a6d014c1460b004c1536b7e60c306a0118226c61cc1860e3071840c206110036109b67b3091848c2861430ac01b094dabc9858c2c61630c1860c3061830d1868c3861c30e1878c3c61e3101880c406203111888c4462540158826d154c48624312189c00d8926d144c4c62631318a0c5062831518ac013144da2498a8c5462a31618b0c5862c31618b8c5c62e31718c0c6063031818c0c6063231918c8c6463231a18d0c6863431a18d4013194d8ab98d0c6c63631b18d8c6c63631b18e0c7063831c18e0c7063831c18e0c7063a31d18e8c7563ab1d58eac7563ab1d58e2c71638b1c58e2c71638b1c58e2c71638b1c58e2c71638b1c58e2c71638b1d)
   else
     if i < 23 then
       if i < 21 then
         (348501, 0x34d46974d111a1534106734cca9988329e6458c8498fc31de6388c55189d31206160c0f97e42fae5f28bde97822e905cecb9716f52d7a5a14b3c166b2cbc5898af715e12b4c55b0a9914fa298452d4a3e944228104fec9de93b027464e589c4937c26de4cd897b12e925b84b3c96112b525504a6c9471254243648388ea119b231c46048ba1167225e448888a910821f6430885a90a82136423882b101d2020400c7fb0fbd1f063d2479e0f2f1dee3afc7590ea51d303a2c7298e461c1a37406cb8d5f1aa4351469c0d2b19e2339066b8cca197a32c06518c96191231f06208c3417f82fbc5f10bd517902eec5c10b7516d02cbc57a0ae715b42a8854a8a8814f629b85308a54148e28e851689f313cc27644e609bf136426944cc098b12fc25c44b2092c123e239c46d08cd118022cc45308991118214c42308391058207c40908050ff01fac3d987a60f321e303bf87470e741cb437a86e80db61b3836086b40d4e1a6834686800ce6199832c864c0c7e181c2fd05ed0bc0174c2e3058d0b0015cc2b305590a9814fc29905250a301380254049b091c120423a046708b411342200433084c106420603ff07e40f941ec03cb077c0ec41d2039707140df41a2833806560c78188830405ee0ba816e82d005860ad8154829c051e0a0813a826804b60938120823403f807bc0f101d5039006ec0d701a10328061c0bd016d02c0054c0a301390258047c089010501f003ac06f00d1018802dc055009d0120020c03b006900b8013c02100350050006c0070001, 0x900aabd53c4a5622b2800aacd5453e5682b515b400556eaa1552b8802570aa1bd2b915d400d5caa74e4aeb006ae9544ea5782bd15e8afc581004b01543c25822c21614012c254f9d961c00d622a84c4b16402ac454fe49630b1c58e2c8a00ab1d53a6e5934022c854ea49650b3059b803598a9f992ce80259aa9d792ce80259ca9edd2cf1688b445a5004b49542d65a7004b4d541365a82d5900ab51544465ad0022d6550f896bf008b515421e5af004b5d53ffa5b1004b655450a5b42da8025b4aa1df2dbf00ab615437e5b9c022da5509e96e8b7610085baaa24b2df16f8b805c22e21718b8e006b8d544425c901014b8d544925ca2e51738ba05d22ea1750ba85d70022eb550dd976600d752a7f8cbb05db0022ed5502d977400d772a787cbbc5e02f01788bce009792a74c4bcc5e82f417a8bdb006bd55448e5ee2f717c0be45f3004be5543725f58035f0a9d6b2fa17d8bf05fb0035faa9fd52fe80117f2a890cbff8045f8aa0492ff1800c06009802a7a14c0600980aa7e5cc086063031820c16009822a7914c1460d00360aa9cf13068c03b0555120984400d83aa8164c22009842a88ecc2461230a1850c2e004614a9dcb30b1860c3461a30e1870c3c61e30f188780561aa9f8531118940131154f789890c4862631418a0c57006c4d5399662a31618be00d8aaa790cc5e002b1654f0c98b8c60633004c6153a4e63231a18d0c6c63631c18e0c7463a31e80118eaa751cc7863e31f1900c806423211908c84644323191c01323550eb9920c92009922a88e4c9464a3251930c9864e327194400d93aa808cca06523291948ca865432a1958cae009952a7504cac65832c1960cb6009962a784ccb465c32e80265aa9e3532e1978cbc65e3301980cc46623311988cc86643321990cce009992a740cccc66833419a0cd466b003668a9ea533519a8cd866c33619b8cdc66e33719c4013375505699c40133754f2599c0ce067233919c8ce867433a19d0ce867633b19d8cec67633c19e0cf067833c19e8cf467a33d802678a9cd333d19f0cf867c33e19f0cf867e33f19f8cfc67e33f19f8d006803401a00d006803401a0401340550e39a08d046823411a08d046823411a08d086843421a10d09684b425a12d09684b415a0ad05682b415a0ad05682b415a0ad05682b415a0ad05682b415a0ad05682b42)
       else
         if i < 22 then
           (380288, 0x3928716ce111c1537b86e90db61b33364c6bb0d591aa534da68d0cfe19c13368669cccd196132a8651cc869900319062ecc571872307460b4bfa17bc2f5e5e88bca97582e965cf8b8196c92d785abcb51166a2cba5880b0996062b9656f8ad895a42b2e5570aa795422a6a54a0a7794e2294a51b4a301453288c50e4a0093c927224d5c9a5133d26604c8c97492b125484a5c9451252248a48e0915921e242247648d09194230e453488a1107219e430885a907b207e40c88128fec1fbe3e9c7cd0f621e543bc07718eab1d3c399472c0e1f1bce36bc6d10d951b1035406a18d361a5234706720cd7199432f46580ca3192c322463e0c6f18c4315460e8c1018062fd85f48bdc179e2e5c5c50b7d16e02d8c5ab0b4916782c0c57b0abd15602a8c5348a5c149e290851a8a28143627884d50972127424b44900913120c23e447608df11a4231445c08ab113c22444420877107c20c441208170fbc1f443e2078b0efc1dc439c872c0de61b9836c86cc0d7e1ac833d06420c6a18a02f805e30bac17242de05af0b4416542c4057b0adc15842aa05470a1e140826504bd0960128c24b048908a2111021b842a083a104020183f607d20f701d2039707140df41b8033806560c78188830405980afc15902a505300a2c13f027104c8095c125023d0460088c10b020903f807bc0f101d5039006ec0d701a10328061c0bd016d02c0054c0a301390258047c089010501f003ac06f00d1018802dc055009d0120020c03b006900b8013c02100350050006c0070001, 0x16f400d6f2e669cb7f006b7972fbe5c02e1c01ae05caa09714012e35cbf99724012e45cc5c972e00d722e655cb985cfc022e55cd3d9744008ba1732625d22e98025d4b96d12ebc01aea5cc1c9764012eb5cae297678055d2b95752ed1770bbc5e18035deb95572f11790bce0045e4b959d2f317ac012f55cd0c97b0bdc5f1f00cbd172fc25f3004be172b765f22fa801afa5cafd97dc012fb5cc2b97e0bf45fa2ff9803afd5cd1f9800c006030015802e595cc06804600b959b3021820c1060b004c157314660c3078c03b045cacc9838c24613001584ae558cc2861630c1868c36c02b0a5caca9868c3861e311188e00d88ae6a4cc4c6271807620b9529313802626b98c131418a8c5462a31680262cb96fb31780262eb9513318802630b985d31980118c2e55fcc6463431c18e0c76004638b96dd31d80263ab983131e18f8c7c641004c81732c26423211910c88646324802648b989532580264ab9a773261930c9e00464cb9611327c01b265cba49940ca6009942e53b4ca465432ba01194ae61b4cafe01993ae5614cb065a32dc01b2c5cd049970cba00997ae6b3ccc0661004cbd72986661004cc17313e66340232f5caae9988cca00998ae556ccc8667003666b984733419a600d99ae5d6ccd60099aae6b14cda0099aae6614cd866c33719bc013375cc4e99c0ce467233a19d4013395cac899d0cec67633c19e8cf867c33e19f0cfc680340802680b94ab3411a08d086843431a18d12009a1ae5754d1068a3451a30d1868e3471a3c00da3ae685cd2069180368cb96893481a48d2a804690b98e334a1a50d2c69634c1a60d33006d2d7303669b004d35735c669d004d357359669d004d3572fa269c34e1a78d3c6a03501a88d446a23511a90d486a43531a98d4e006d4d731c26a83541aa0d57006d4d72b1a6aa3561ab400daaae5414d586ae3578026acb967f3571abe00dab2e69d4d606b03581ac0d646b3004d657317e6b5004d657316e6b435a1adc0135a5cc969ad8d6c6b635c1ae0d706b835d1ae8d746ba35e1af0d7a009aeae516cd786bd004d797316a6be35f1af8d806c03608026beb96db3601b00d846c23611b08d846c43621b14013615cb069b10d886c43631b1c013625cbce9b18d8c6c63631b24013635cc6e9b20d906c83641b28d946ca3651b28d946ca3651b28d986cc3661b30d986cc3661b30d9c6ce3671b38d9c6ce3671b3ad9d6ceb675b3ad9d6ceb675b3ad9d6ceb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb67)
         else
           (413605, 0x35f86bbcd5a9aa834dc68d8d149a1c33c466a4cb71961324e6468c7098d431366238c409848307660b8c1097e22f505e6cbb1972a2de45ae4b4096472c1e575cacf15912ab0552ca8894d9299852fca5914a528d650cca13141927c04f4c9e313b927584e7c9c9138526f04d00999932626324c3097f92f225ca4b609501268246047e08e011b3234c45b48b01153228c443886b10c9217842bc8511095211041348201033204c40647f00fa61f323e307bf8f721e723c0477a0ebc1d5e3a887350e5d1ca0390c71b0e291be237906eb8d9f1b2435686a68d131a0c333864b0c5e18a2311061b8c2a17e42f945ec0bcb177c2ec45d20b6c16be2d4858d0ae115a82b1c55d0aad15402a4c52d0a4d148028cc5130a19141827fc4e389ba135a26804b28958129624f849888f911d8237c46908c5117022ac44f0891110821dc41f88070f9e1f083da87a80ede1d883aa87480e761cb839087140e0e1be837686b40d4e1a6834686800ce6199832c864c0c7e18c831285ed0bc0174c2e305b90b58167c2c905850a9a150029985260a32143027f84f209ca136026584be090a11e02358433084c106420603ff07e40f941ec03cb077c0ec41d2039707140df41b8036306ac0d2419e032f06440c5418402d005860a2c13f027104c8095c125023d0460088c10b020903f807bc0f101d5039006ec0d701a10328061c0bd016d02c0054c0a301390258047c089010501f003ac06f00d1018802dc055009d0120020c03b006900b8013c02100350050006c0070001, 0x1850c2f004614c9c4730c186c008c35934ae61d004c3d93b6e620311188c008c4593606625803622c9b77313800ac4d9350e62831580118b327c04c5c62f80362cc9e4b31818ce00d8bb26e4cc6463431bc01b1a64cad98e0c7463c31e84012c7993e3264180231e64cc89900c8600991327c2cc8f006c8993d1e649004c8d938de649003648c9e8132580264ac9d59326a01192326714c9a00993326ac4c9e00993b275b4ca2006ca193a9265232a801b2964ce59950cae804652c996332b802656c98f932c1970cb865e330e01197327604cc600998326a54cc4664333c01b3264db099a0cd466c33619b0cdc67033819d40133a64ef199d8cf067833d19e8cf867c33e19fc0133f64d609a040134064c959a0c0134164e639a140134164cf29a140134264cdd9a18d1468b00368ac9eff3461a30d1c691004d1d937c6691004d2193d4e6923491a50d2c69634b1a66805694c9a4534d1a70d3c69e350c01b4e64cf09a85008d3d932be6a23521a90d4c6a78036a4c99573548026a8c9c853551aac0135564f3f9ab0d586af004d5d93c0e6b03581ac8d646b435a8026b4c9d5735b1ae0d72009ae327804d746bb004d71933866ba35ea011ae326704d786bf004d79932ee6bf004d7d9381e6c1004d7d9315a6c03611b08d886c5004d8993dde6c63631b20d946ca3661b340136564c549b30d9c6d1004da193e266d38036cec9f113691b48da46d436a1b58dae006da9930ee6d636c1b60db46da36e1b70dba009b7327844dbc6de36f1b840056e0c9f3b3711b88dc86e43728026e4c9ec73731b98dcc6e83741ba0dd46ea3761bb0dda009bb326f0cdde009bb326c3cdde009bb32668cddc6f03781bc400dbc327914de46f23791bd0de86f437b1bd8df06f837c801b7c64f819be8df46fa37d1bf0df86fc37e1bf0dfc6fe3808026fec9ced3801c00e007023811c08e08704382802702c99b93821c18e0c7063831c18e107083841c20e1470b803706c9a213851c28e1a009c2b2790ce1870c3861c30e1870e3871c38e1c70e3881c40e207103881c40e247123891c48e2471238a1c540138964e5c9c50e2a009c4b26aace2871438a1c50e2c71638b1c58e2c71638b1c58e3071838c1c60e3071838c1c60e3071838c1c62e31718b8c5c62e31718b8c5c62e31718b8c5c62e31718b8c5c62e31718b8c5c62e31718b8c5c62e31718b8d)
     else
       if i < 25 then
         if i < 24 then
           (448502, 0x33f46704cc4997c32de64d0c7b98bf316461e4c1f18313048605cc0517fd2fe05f8cbeb17c92f785ebcbd117692eb85c8cb8b16dd2da05b0cb5b167e2ce25990b2b964a2c245814afc15eb2b6655e8ab6953529fa5314a5c147f28e450e8a0093f427ce4f689d0139326b24d3099f9332264a4c6098592d3252c4960925923e240a47e08e01188229c450489a11272234443486a90c82120420c83b106920623fe07f58fde1fa23f107db8faa1f3a3e407ac0f4b1e7c3cc477c0eeb1d663a9874c8e8c1cfe39c871d0e001be636ec6d70d751ad0356c6a70d161a1233f06620cb7195432746480c57189430f46180c23182c30245fe0bc417102dec5b70b6116a82d1c59d0b2d16402c4c5830af915d82b7c5530a9914c228a050d89e3135626784c88958129624f848308f911d822d0453889a111a2154424081010061fd83f487b10f481e5c3c5077d0ee01d8c3ab07490e781cbc39107150dba1b4034c068b0cfc19c433206570c9418f431806230c2c18242fe05ef0bc417542e405bb0b5c16842ca05870a9a150029985260a32143027f84f209ca136026584be0962129024b848a08fa11c021b842a083a104020183f607d20f701e783c2076a0ea01cd838e07020dd01b3835a069a0d00199832606320c3017f82f205ca0b601658293050c09e41360234044e0868106820003e607980ec81cc037e06c80d2816d02c0054c0a301390258047c089010501f003ac06f00d1018802dc055009d0120020c03b006900b8013c02100350050006c0070001, 0x66d00366adaa7333680266edafc533819c8cea002b3a6d61599dee01d9bb6b694cf20099e36bb8ccf467b00367adaae733e900acf5b549a67e3401a10d086863441a20d1468c3471a40d20693003692dac4334a1a5e00da536b6c4d3069b803698dad1934e1a70d3c6a1004d41b5f266a23511a90d4c6a9004d4db54966a83551aa8d5a009abb6ba8cd62006d5db57f66b03598026b2dafcf35a8026b2da99735a8026b4dad6335b1ae400dadb6a9a4d706bd004d75b54926bd8036badab2335f1b00d806c10023606d5d49b08d8b8046c0dab7b3631b20d946ca3661b30d9e009b336ac74d9e000ed99b52a26cf00043676d4f49b40da46d58036d2dae5536b1b5c0136b6d5cc9b640136c6d5209b6f008dadb5aaa6dc36e1b78dbc6e03718026e0dab8f3711b94013716d4929b90dcc6e63748026e8dae51375c01b746d7a89bb0dd86ee3771bc0de46f437a1bd40137a6d65c9bd8dec6f837d801b7c6d55f9be8dfa009beb6a95cdf86fe3801c00e00703004e05b5ed6705c0237f6d6a79c10e0e009c136a9bce0c709803704daa233841c28e1470b004e15b5a6a70c3861c3c013866d48c9c38e207103891c4c00dc4b6b59ce2871438b1c58e3071838d1c6c0138d6d7509c7400338d6d4a79c70e3c7203901c80e407223911c90e487243931c98e52006e4db548e728395802728dac6d395c01b936d5219ca8e5a009cab6b774e5a009cab6a8fce5872e397801b976d74a9cc0e60733004e61b58d67323991cd4013996d5a39cd0e6c73639b802734da94739b1ce40139b6d4749ce0e7473a39e80273adaf1b39e1cf0e7873c39f1cf8e7c7403a01d00e847423a1802742dad893a21d14013a16d4a69d10e8c7463a31d20e907483a41d28e9474a3a51d30e9874c3a71d38e9c74e3a81d40ea280474cda9d33a81d48ea47523a91d48ea87543aa1d50eac7563ab1d58eac7583ac1d6400dd5b6ada4eb07583ac1d68eb475a3ad1d68eb875c3ae1d70eb875c3af1d78ebc75e3af1d78ec07603b01d80ec07603b01d80ec2009d836bda4ec47623b11d8c013b06d6279d88ec47623b11d88ec47643b21d90ec87643b2802762daba53b25d92ec9764bb25d92ec9764bb25d92ec9762bb15d8aec5762bb15d8aec5762bb15d8aec5762bb15d8aec5762bb2)
         else
           (484975, 0x302a6020be697c02f0e5de8ba017062df25bb0b59967b2c8458d4b1415ee2bc256a4ace158f2b045524a9e150229ea53a0a6d94ce292a5220a3d946e28c25150a23943a28024f249c8135526324c3097f92f225744ab49501293250c49e4936125f244e47bc8db11a922e0458c8ab111e21cc43648661092210a41e0835905e20a241108060fd41f8e3ee87d68f741ece3d687a68f401e083bdc75f8eb21d4a3a607458e7e1ce2399072b8e4a1c2438146e60dbf1b6436946cc0d8b1afc35c46b20d571a9434f46828cf819d633786530c99191831fc6230c391858307c6090c0517f02fac5ef0ba517302e2c5bf0b7116c82d5c58e8b1016062bd85748adc159e2b085450a52148a283450009f313cc26b84d08994130e25e84b6896012a6251849c890111e8239c46d08a210d42174428081710141ff43e287b80f561e783c887840e981cfc39907250e301c2c37f06f10d721ab034f86920d0a19e032006330c4c186430605ff0be417942ec05cb0b7c16c42bc056b0abc15442a205370a54147428804d8099612f825884a4092e122823e847008c61158224843c085e108820a840807f60fb81f083d4078e0ee81d683a007260e181bc836c06be0c9c18d030d06000bcc17302d905980afc15902a505300a2c13f027104c8095c125023d0460088c10b020903f807bc0f101d5039006ec0d701a10328061c0bd016d02c0054c0a301390258047c089010501f003ac06f00d1018802dc055009d0120020c03b006900b8013c02100350050006c0070001, 0x3611b148056c2ecba93631b2400db23b2c4cd946cd402365765699b3d008d99d98e66d03681b4c00db4bb2204daa009b53b3294dae006dadd90526d836d1b6f008dadd919a6dc36e8026dcec82736f1b88dc86e50036e4ecbf53731b9f008dc5d8e8e6e83751bb0ddc6f10036eeec74d3781bc8de86f437b1be0df46fd0036faec89737e8026fcec9b537f801b7e7646a9bfc0056feec91b3808006700ec7433811c10e08707004e0dd93b27083841c28e1870e3881c40e26009c43b2954e26009c4bb3334e2a006e25d8e4271438bc01b8a763cb9c60e3471d004e35d8da671d004e39d963671e38f1c85008e39d910e7203901c88e487263931ca4013947654c9cac01395764c99cb0e5872e397c01b967653a9cc0e6473239a1cd54033987650d9cd8e6e009cdbb300ce7073839d1cf0e7873e3a01d00e84745004e85d94ce7443a3c01ba1764a19d18e8c7483a51d28e9474c3a71d38ea07503a9802750ec6d13a91d50ea8757004ea9d8bfe7563ac1d60eb7006eadd941675a3ad1d70eb875e3af1d80ec0763003760ec73d3b11d88ec87663b31da0ed2004766ec7f93b41da8ed876c3b71db8edc76f004eddd9552771004eddd8e627703b9802770ec7013b91dd0ee8775004ee9d94b27763bb1dd8ef07783bc1de8ef477c3be80277ceccad3bf1df8efc781004efdd91a2781004efdd8c4a7803c11e0c00de03b185cf047843c2802784ecb853c31e18f0c7883c41e24013c37630a9e20f1478a3c51e30f1878c3c780278cec98d3c71e38f1c7903c81e44013c8765399e48f247923ca1e50f287943cb1e58f2c7963ccc01bca7639d9e60f3079a3cd1e68f3479c3ce1e74013cd763fa9e70f3c79e3cf1e78f3c7a03d01e80f407a03d11e88f447a23d21e90f487a43d21e90f487a63d31e98f4c7a63d41ea0f52009e9bb2454f507a83d41ea0f547aa3d51ea8f547aa3d51eb0f587ac3d61eb0f587ac3d61eb8f5c7ae3d71eb8f5c7ae3d71eb8f5c7ae3d81ec0f607b0bd85ec2f617b0bd85ec2f5d7aebd75ebaf5d7aebd75ebaf5d7aebd75ebaf5d7aebd75ebaf5d7aebd75ebaf5d7aebd8)
       else
         if i < 26 then
           (522982, 0x344c6864cee99a4332e6628ca919193218634cc6318b9315861d0c1d982e30425fa4bee17a32ed45cc4b7c16eb2dbc5a94b3696602ca65918b1c962c2bdc56ccabc956c2abe5548a8c94e029a65264a30945428365038a0093f427784ebc9bb136926b84c9097612df25a44b1495c12ab24e6499891712212428481c8e691c0236645e88b69134224e4468886910021e642e88569075207a40c0811901620123ff07f78fe21f4c3db87b08f541e8e3ce87968f201e263c1877c8eec1dbe3b487628eb81cfe39187070e011be8379c6ed0dcd1b2636186bc8d6c1abe35486a28d381a5634786728cd81996324c6430c7918d8317c6290c45187030ac5f88bb817562e785b28b2d16402c4c5830ace15822ad05538a9a151a295450e8a10140627244de09af134425a44ae094f128424d4494091b121c240447a08e7115c228443488311048205c40507fd0fe01f8c3eb07c90f781ebc3d1076a0eba1d4038b870a0dfa1bc037186ab0d3c1a4434206770cd4197432806430c6c18a42f805e30bac17242c885840aee14fc29905250a30142c27f04f109c8135c26504bd0960128c24b048908f811bc2310455089010ec21704210828101c1fd03ed07c00f4c1cd838e07020dd01b3835a069a0d00199832605dc0ad813f027104c8095c125023d0460088c10b020903f807bc0f101d5039006ec0d701a10328061c0bd016d02c0054c0a301390258047c089010501f003ac06f00d1018802dc055009d0120020c03b006900b8013c02100350050006c0070001, 0x71838cf806710feee138d801b8d7f7759c70e3c723004e41fdeaa723803720ff14b3921c9e00dc93fd474e5072a3951cbc013967f8869cbe00dcb3fd72ce60730399802730fef4d3991cde00dcd3fd36ce73006e69fe162739003738ff46b39dc01b9b7f8489ce8e7873f00373eff2cd3a0802740ff3053a11d10e887463a41d24f010e81fe54e74b0015d23fbc3ce96804748fefe13a61d38ea075180374eff53b3a9c01ba77f73f9d48eae004754ff1a33ab802756ff5453ac1d6600dd5bfc22ceb475c3af1d7c013af7f8a99d80ec6006ec5feaa67643b21d94013b27fab49d9c013b27f7dd9d98ed076a3b61db8ede009dbbfd544ee0771004ee1fe9ae7723b91dc8eeb804770ff4e33bb1de0ef2006eedfdcf27783bdc01bbc7f7469df0efc77e3c01e00f07006efdfdd5a7823c2802784ff5073c3802784ff0993c31e20f107883c51e30f1c78f000cf1dfe77a791004f1dfe3767903c91e50f287963cb1e58f3079a3cd1e68f3879e3cf1e8400de7bfc684f43006f39fdcb67a1004f41fe3727a23d11e90f4c7a63d4e011e8bfc95cf507a83d41ea8f547ac3d61eb8f5c7af0037aeff2113d81ec8f66009ec3fbbf4f647b43db1ed8f6c7b63dc1ee8f768047b8ff2153dec01bdc7f9079ef0f787bd0037bcff2853df8027bcfef0b3df1f00f807c3004f81fe17a7c23e11f10f887c43e38027c4ff0833e38027c4feec53e31f20f928047c6ff3bb3e51f28f947cd0037caff0c53e61f38f9c7ce3e81f40fa07d23e91f48faa006fa5fe5067d43ea8027d4ff3b73eb8027d4ff3033eb1f58fac7d83ec1f60fb07da3ed1f68fb87dd004fb5fe10e7dc3ef1f7c00df73fbe7cfbc7e03f01f80fc2009f83fd59cfc47e23f11f88fc47e43f21f98fcc7e63f3c01bf17f7739f98fd07e83f48027e6fefa73f41fa0fd6009fa3fc834fd47ea3f51fb0fd87ec3f61fb8fdc7ee3f71fb8fe07f03f81fc0fe07f03f81fc8fe47f23f91fc8fe47f43fa1fd0fea009fcbfbec4fe87f43fa1fd8fec7f63fb1fd8fec7f7004fedfe8ea7f9004fedfe7ca7f9004fedfe6767f83fc1fe0ff07f83fc1fe0ff47fa3fd1fe8ff47fa3fd1fe8ff47fa3fe1ff0ff87fcbfe5ff2ff97fabfd5feaff57fabfd5feaff57fabfd5feaff57fabfd5feaff57fabfd5feaff57fabfd5feaff57fabfe)
         else
           (635801, 0x2d105934b2016332bf257b0aef95d22b8a5634aaa15192a1853fca7914b92958527ca331459289850fca0313f927d84f7c9d3139927184dfc9a2930c25fe4bc895c92ac253e4a48942927824d649789289218241647f88e291b8235646788c8918422ee45a88ae9150228644d889490f021c642a884e9090210641d8834902e1fec3ef87c30f791ed83d7c7a90f451e703cac78f0f111e083bdc7750edd1d4a3a607458e7e1ce2399072b8e4a1c7a38c06fc0deb1b6035e06b58d5e1aa234646860cff19e433946568ca018d0316c6118c1618122ff05f78be217aa2e745c80b8316ec2da45ae0b4f16842cd45940b1b161c2b585648abc155e2a8854a8a8814f6290851a8a28143628384eb09c9137826bc4d10995131025ec4b70961125223c447208d7119422f4458087710d421744280843106c20a440e080f10041fd43f407db0f9c1f043da07a70f341e343c007730e761cb837a86e80db61b3836086b40d4e1a6833106550c3a184030185cb0b7c16142bc056b0abc15442a205370a541474288050309ec13a426e04cf098412d4254049b091c120423a046708b411342200433084c0fb81f083d4078e0ee81d683a007260e181bc836c06be0d481a2833806560c78188830405ee0ba816e82d005860ad8154829c051e0a0813a82680460088c10b020903f807bc0f101d5039006ec0d701a10328061c0bd016d02c0054c0a301390258047c089010501f003ac06f00d1018802dc055009d0120020c03b006900b8013c02100350050006c0070001, 0x200f8057fb36249401200900600480134ca1401200900480240180280132f1f401801c0099403a00d8057fd3255d401200900480300380130cf540120090060070025f8ba80240120090060070025d3ca802401200900600700259ece80240120090068047ff2badf401801c0095ba2a0090048030038012a7e140120090048024012009004802401c01bff93dc3a00900480300380126add401200900480240120090048024012009004802401801c00915cfa00900600700244c8e8024012009004802401d00affa413e680300500240e0a803005002408468030050023faea8024012009004802401200900480240120090048024018028011c24d40120090048024012009004802401200c014008cb8da009006c02bfe8c68fa00c014008c4d0a009004802401802801178ff4012009004802401802801168e9401200c014008b12ca00900600a004565c50048024012009004802401802801143954012009004802401200900480240120090048030050022328e80240120090048024012009007006ffe2050e80240120090048030050021e24e802401200900480240120090048024018028010d5f14018028010d0c34012009004802401200c00e0043024d0048024012009004802401200900480240120090048024012009004802401200900600a0042328d0048038037ff08921401200900480240120090048030050020ec8a8024018028010738b401200900600a0041b86d0048030038010680f4012009004802401200900480240120090048024012009004802401200900480240120090048024012009004803005002072b28024012009004802401200900480240120090048024012009004802401200900480240120090048024012009004802401200c0140080ae2a009004802401200900480240120090048024012009004802bff5ffaffd7febff5ffaffd7febff5ffaffd7febff5ffaffd7febff5ffaffd7febff5ffaffd7febff5ffaffd7fec00)


set_option maxRecDepth 40000 in
set_option maxHeartbeats 1200000000 in
lemma late_ok (i : ℕ) (h : i < 53) : check (reverseStep lab) late i = true := by
  interval_cases i <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1600000000 in
lemma early_ok : bands (late 53).2.seen snap 26 := by
  intro i hi
  interval_cases i <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1600000000 in
lemma proved : ∀ n, 1 ≤ n → n ≤ 300 → Result n := by
  have lateDone : sweep (reverseStep lab) 0 base (B-K) = (late 53).2 := by
    apply telescope _ _ _ _ _ (by rw [← beq_iff_eq]; decide +kernel) (by decide +kernel) late_ok
  refine certify lab snap 26 border _ lateDone (by decide +kernel) (by decide +kernel)
    (by decide +kernel) early_ok ?_
  intro i hi
  exact checks_ok (m:=300) (by decide +kernel) hi hi.2

end Quasi

theorem OMA.solution : OMA.R_oeis_a399907_R2_H1_R1_H2_R1.H1 := by
  intro n hlo hhi
  exact Quasi.proved n (by omega) hhi (by omega)
