import OMAReductions.R_Erdos11_erdos_11_variants_finite_bound2_R2_H1_R1
import Mathlib

-- Credit: @mjkang-estrella
-- Erdős 11 https://www.erdosproblems.com/11 and Formal Conjectures authors
-- https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66/FormalConjectures/ErdosProblems/11.lean
-- Odlyzko and Hercher established computational representation bounds
-- (see the source above). Here we count representations with exponents 1…18.
-- Multiples-of-three split by @Deldor14
-- https://github.com/lefttosolve2/open-math-agents/pull/240526
-- Related doubling masks for smaller ranges, credit @LordMike and contributors
-- https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos11.erdos_11.variants.finite_bound2.R2.H1.R1.H1.R1.lean
-- The threshold circuit adapts my own earlier proof for primes ≥ 11 below 2^32
-- https://lefttosolve.com/p/Erdos11.erdos_11.variants.finite_bound2.R2.H2.R2.H2
-- and the prime-counting sieve used for Sun's conjecture
-- https://lefttosolve.com/p/OeisA38098.conjecture1.R1.H3

/-!
Each odd multiple of three in (2^18, 2^34) has at least nine representations
with exponent between 1 and 18 inclusive. This minimum is attained at 853273737.
We represent all the odd multiples of three by one index each. For every prime
square q with prime at least five we have q ≡ 1 mod 6, so 6t + a is a multiple
of q precisely for t ≡ a ⌊q/6⌋ mod q. Two sieves (a = 1 or 5) thus suffice for
the eighteen shifts. A parallel threshold circuit detects ten or more bad bits
at one index. Python prepared a list of primes below 16384 and found an extremal
example. For larger primes we enumerate possible square divisors using the
bound of 63 on the cofactor.
Lean checks coverage of the list and proves both bounds.
-/

namespace ThirdWindows
open scoped Classical

private def D : ℕ := 4194304
private def W : ℕ := 4237995
private def rep : ℕ → ℕ → ℕ
  | _,0 => 1
  | p,j+1 => (fun z => Nat.lor z (Nat.shiftLeft z (Nat.shiftLeft p j))) (rep p j)

private lemma rep_bits (p j i : ℕ) (hp : 0 < p) :
    (rep p j).testBit i = true ↔ i < p * 2^j ∧ p ∣ i := by
  induction j generalizing i with
  | zero =>
    simp only [rep,pow_zero,mul_one, Nat.testBit_one_eq_true_iff_self_eq_zero]
    constructor
    · intro he
      subst i
      exact ⟨hp,dvd_zero p⟩
    intro h
    by_contra hn
    exact h.1.not_ge (Nat.le_of_dvd (by omega) h.2)
  | succ j ih =>
    rw [rep]
    show (rep p j ||| (rep p j <<< (p <<< j))).testBit i = true ↔ _
    rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,
      decide_eq_true_eq,Nat.shiftLeft_eq,ih,ih,pow_succ,← mul_assoc]
    by_cases h : p * 2^j ≤ i
    · rw [Nat.dvd_sub_iff_left h (dvd_mul_right p _)]
      omega
    omega

private def skip (a s q : ℕ) := Nat.mod (Nat.sub (Nat.add s q) (Nat.mul a (Nat.div q 6))) q
private def depth (q : ℕ) := Nat.log2 (W/q+1)+1
private def first (q h : ℕ) := bif Nat.beq h 0 then 0 else Nat.sub q h
private def plug (a s q v : ℕ) : ℕ :=
  let h := skip a s q
  bif Nat.ble W q then
    let i := first q h
    bif Nat.blt i W then ((Nat.shiftLeft 1 i) ||| v) else v
  else ((Nat.shiftRight (rep q (depth q)) h) ||| v)

private def mask (f : ℕ → ℕ) (a s n : ℕ) : ℕ :=
  Nat.rec 0 (fun j v => plug a s (Nat.mul (f j) (f j)) v) n

-- If p ≥ 16384 and p² divides a number below 2^34, its cofactor is < 64.
-- For each such cofactor z, all possible p in a window lie between two
-- integer square roots. This avoids traversing every large prime per window.
private def flag (a s z p v : ℕ) : ℕ :=
  let x := Nat.mul (Nat.mul p p) z
  bif Nat.beq (Nat.mod x 6) a then
    let t := Nat.div x 6
    bif Nat.ble s t then ((Nat.shiftLeft 1 (Nat.sub t s)) ||| v) else v
  else v

private def low (s z : ℕ) := max 16384 (Nat.sqrt (6*s/z))
private def high (s z : ℕ) := Nat.sqrt ((6*(s+W)+5)/z)

private def scan (a s z l n v : ℕ) : ℕ :=
  Nat.rec v (fun i b => flag a s z (l+i) b) n

private def oneline (a s z v : ℕ) :=
  let u := low s z
  scan a s z u (high s z + 1 - u) v

private def large (a s count : ℕ) : ℕ :=
  Nat.rec 0 (fun i v => oneline a s (6*i+a) v) count

private def together (f : ℕ → ℕ) (a s n : ℕ) :=
  Nat.lor (mask f a s n) (large a s 11)

private def limit := Nat.sub (Nat.shiftLeft 1 D) 1

private def offset (i : ℕ) := (2^i+1)/3
private def res (i : ℕ) := if i % 2 = 0 then 1 else 5
private def threshold (f : ℕ → ℕ) (n : ℕ) : ℕ → ℕ :=
  Nat.rec (fun r => bif Nat.beq r 0 then limit else 0)
    (fun i prev r => bif Nat.beq r 0 then limit
      else Nat.lor (prev r) (Nat.land (prev (Nat.sub r 1))
        (Nat.shiftRight (f i) (Nat.sub 43691 (offset i))))) n

private def pick (f : ℕ → ℕ) (s m i : ℕ) :=
  bif Nat.beq (res i) 1 then together f 1 s m else together f 5 s m

private def clear (f : ℕ → ℕ) (m s : ℕ) : Bool :=
  Nat.beq (threshold (pick f (Nat.mul D s) m) 18 10) 0

private def batch (f : ℕ → ℕ) (m t : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => clear f m (t+i) && batch f m t i

private def primes (i : ℕ) :=
  Nat.land (Nat.shiftRight 0x3ffffff7ff1ffaffe9ff77fd3ff37fbffeb7f91fe2ff7dfde7f67fd97f5ffd67f41fcf7f3bfcdff0dfc2fefffbbfee7fb87edbfb5fec9fb17ec3faffebdfae7ea1fa1fe81f9dfe65f98fe57f907e33f8bfe29f88fe1df847e0ff827e05f7cfdcff727dc1f6efdb5f6bfdabf677d97f647d85f5efd79f5d7d73f5bfd43f4ffd37f4cfd2df487d1ff46fd19f437d03f3dfcf1f37fcddf347cc7f2ffcb5f29fc97f227c85f1c7c6bf197c5bf14fc4ff10fc35f0a7c1ff05fc11f037c01efffbf5ef8fbe1ef5fbd1ef2fbc3eee7bb7eeb7ba7ee97b9fee6fb89ee07b7bedc7b5fed67b53ed17b39ecb7b23ec87b1bec47b03ebf7af3ebafae5eb87ad5eb37ab7eaa7aa5ea1fa79e9b7a67e98fa5be947a4be8c7a2be89fa1fe857a13e80f9fbe7bf9ebe7979dde7379bfe6ef9b3e6bf9a7e68799be657991e62f983e5f7979e5af95be537941e4f792fe4a7925e48f91de4078ffe38f8e1e3778d7e3578cfe3278c5e2df8a7e26788fe1f7871e1bf865e17f857e14f84be11f841e0d7833e08780be0177f7dfcf7f1df7f7d5df277abdea77a3de3777fddd7761dd7774fdd27745dcff71bdc1f703dc076f7dba76e3db476cddaef6b9dabf6adda3f68bd9b766bd987659d94f64fd93763bd8df635d8c7623d847607d8175efd79f5ddd7575c3d6ff5bdd6df5a1d66f599d63f58dd60757dd5ef577d5c756fd597551d50753bd4cf52dd477517d4274ffd3c74e1d34f4c9d2ef4afd29749dd25f491d22f481d1b7469d18f457d157445d0df41bd067413d03f401cff73f1cfaf3d3cf2f3c1cee73adce8f3a1ce0f37fcde7373cdaf367cd7f35bcd1f341ccd732fccaf325cc1f2f9cbcf2edcba72d1cb3f2cbcb272b7cacf2adca9f29fca6728dc9ef277c9d726fc9af263c977259c8d7229c877217c857209c7ff1f7c7b71dbc7571c7c70f1b1c6a719fc667191c5ff173c5b7167c58715dc52f145c50f139c4b7127c487119c427103c3f70fbc3bf0e5c37f0d7c3470cbc31f0bfc2e70a9c28f095c247085c1f7079c1c7067c16f059c15703bc0df029c08f00dc006ff9bfd6fedbf9efddbf6efd1bf3efc3becefabbe96f83be06f7dbdd6f6fbd5ef51bd36f4bbd16f41bca6f27bc46f0bbc26f05bbaeee7bb4eecdbb0eec1badeeb1ba96ea3ba76e97ba4ee85b9fee79b9bee5bb95ee3fb8e6e37b8cee2db896e1fb866e0db81ee03b806ddfb74edc7b716db5b6ceda9b686d9db626d71b596d61b536d49b50ed3bb47ed1db41ecffb3bece9b38ece1b36eccfb32ecb7b2cecadb27ec93b21ec81b1dec69b166c57b106c39b0d6c2fb08ec17b03ec09aff6bf9afcebebaf9ebcdaef6ba9ae96ba3ae66b97ae36b7badbeb6dada6b55ad3eb4bacfeb3dacceb31ac9eb13abeeaf1abaeae3ab76acdab16abbaae6a9daa5ea8baa26a83a9cea6da9aea65a97ea55a93ea2fa896a1da84ea01a7ce9eda7a69e3a75e9d5a70e9bfa6ae9a7a68699ba63e987a60e975a5be969a59695da51e93fa48e921a446905a40e8f7a3b68dfa36e8d9a3568c1a2f68bba27e897a206875a19e861a17685ba146849a0fe83da0c6821a07e81ba04e80da01e8039fbe7e39f467c59f067b99ece7af9e9e79d9e6e7959dfe7779dce76d9dae75f9d567539d367379cd67199c5e6f59bbe6dd9b566cb9b266c39ace6ad9a7e69b9a3e6839a0667b99be6699996659994e64b98fe63b98d6629989e615983e60b98165f997de5e197665cf97365bd96c65ab967e59d965e593963658195ce54f952e54394f6531949e519944e50794064fb93de4f5937e4dd93664d793364cb93164bb92d64af928649b921647f91f647991ae467917e44d910e44190f64299066417902e4058fe63f38fbe3e38f763d58f263c58efe3b18eb63a78e5638f8e0e36b8d8e3598d4e3518d163358cce32f8ca63278c2e3098c0e2f78bb62e58b862db8af62b78a8e29f8a762918a1e28589fe27589ce267898e24f892e23988c622b8896221886e20f882620387ee1f587c61e987961dd875e1c787061b586ce1af8686197865618585f6173857e15b856614f852614184d611384360ff83ee0ef83b60e7838e0c5830e0b982c60ab828608981f607781a6065818e05f814604d811e03380b6029809e01d806e0117ffdff37fadfe77f85fd37eedfb57ebdfa57e75f997e5df917e15f7b7dd5f677d45f4b7d25f397c6df0f7c35f017bf5ef77bbdee37b75ecb7b1dec57b05ebb7ab5ea17a55e8f7a25e7179b5e4f7935e4978f5e2f78ade25785de13782de077805df977d5de1776ddd77715db776cdda77695d9f7665d957625d8775f5d7b75d5d7175a5d637575d53752dd4174fdd3974d5d237485d1b7425cf973cdce17325cb772d5ca5728dc997235c8b7205c737155c4f712dc4570f5c3370b5c2b709dc19704dc096fddbef6f65bd76f45bc56efdba76e75b916e0db7f6dcdb6b6d95b596d55b4f6d1db416cedb376cc5b2f6c95b236c15aff6bedaf36b8dad76b55acf6b25ab96ac5aad6aadaa76a4da896a1da7d69eda6b69a5a516935a3f68d5a2f68b5a236885a176845a05680d9fd67b59db673d9c766d59b166ad9a9668d999665d9936605979656d951652594564cd931646d91563f58f563ad8e5637d8d9635d8d1631d8c162e58b362b58a7627589b623d88561fd87d61dd871619d8556135849610d83b60dd8356075813601d7ff5fd57f35fa57e15f557cb5f257bf5ee57b35e9579f5e6d7955e3577b5ddd7635d757415ccd7275c8d70f5c256f95bdd6ed5bad6e55b856db5b656d35b3d6c35af56b55abd6a95a7d6975a4d67559bd66d59a5655593d64558f563958cd625586d6195855613583d609581d5f7575d5cd57155c156ed5b5566d597564558f560d57f55f556b559d565557d549550d54154f553754ad529549551f545d511542d505539d4e353554cb52f54b752c54a1527d499523547551c546f51ad459513544550ed43350bd421506d3ff4fe53f34fb53eb4f7d3d94f553c34eed3af4e7d39d4e4d3914e2d3874e0537b4db53694d9d35d4d5d34f4d253454d0d3374cb53274c6530d4c1d2fd4b7d2d14b352c14afd2b94ad52b34abd2974a3d27d49e527349c525f494d247490523748c522b48a5223487d21d48351fb47d51ef479d1d747451c5470d1ab469d1a5468519b4635183460516f45a5163457d159451d14544e512d449d115442d10543f50f343c50e743250c142ed0b142bd0a5428d09d424d091421d08541ed07941cd069414503f40f503940ad025408501f403d0033ff4ffb3fbcfe93f64fd33f44fbb3ed4fb33eb4fa73e8cfa13e54f7f3dacf673d6cf593d4cf4f3d34f473d0cf313ca4f253c5cf0d3c2cf073be4eef3bb4edb3b54ed13b0ceb93adceb13a6ce953a3ce8739f4e7539c4e6b3974e59395ce4b38ece3538bce273884e1d385ce0937fcdfd37ccde73794ddb3754dd33734dc9371cdbd36dcdab368cd8d362cd873614d8135e4d693554d4f34fcd3d34b4d2b3484d1f344cd0f340cd0133eccf733c4ceb3394ce3331ccbb32e4cb532ccc9d3254c913224c8331dcc7331b4c61317cc5b3104c3130bcc253044c0b301cbfb2fd4be92f84bdd2f3cbcb2f0cbb92edcb9b2e64b932e34b892decb6f2d94b5d2d5cb512d1cb3f2cb4b292c8cb1b2c54b112c0caf32bc4aed2b9cae52b64acf2b04abd2ad4aab2aa4a9f2a64a972a4ca8b2a14a8129fca7b29d4a6f299ca632984a572924a3d28e4a312884a1f284c9fd27dc9f527bc9eb278c9d9271c9ad26a49a3266c98f262498525dc97125ac95f2564955253c94d252494324d492f24ac925248c91d241c90523e48f523bc8e923848dd236c8cb230c8bf22f48ad229489f226c88321c4869217c85d2164853214484120fc83320a4827208c821205480f20147f71fb47eb1f847db1f4c7cf1f347c91f0c7bb1ed479f1e7478d1e2c7791dcc76d1d847571d547511d3c74b1d147371c9c71f1c4c7091bf46fb1bdc6f11b7c6d91b4c6cd1b146bb1ae46ad1a8c6a11a746851a0c67f19e4665196c655194c64d1924647190463d18bc62b188c61f185c611183460717ec5f3179c5db17545d1173c5cb17245bf16cc5ad16ac5a7167c5991654593163c58115dc5651574557154452f14a4527146c5171454511142c509140c4ff13f44eb13844d5133c4cd131c4c112f44b112a44a31274493122c48111fc469118c45d115444f1124445110c43f10b4427109441b106440f10244070ff43fb0fd43f10f943df0f5c3d10f2c3c70ee43b30eb43a90e843970e3c38b0ddc3730dc436d0d7c35b0d643550d1c33d0cec3370cd432b0ca431d0c4c3050c042f90bd42ef0b9c2e30b742d70b3c2c50af42b30aac2a50a842950a4c28d0a1c2830a0427709ac269099425f0964257094424b090423b08e423308b4223087420b08241fd07dc1f307ac1e7077c1d3073c1cd07241c106ec1b706c41af06941a30664191063418505fc17b05d416f059c161057415b054414b04f413904dc133049411b0464115043c10d041c10103ec0f103bc0e903940e3037c0d3031c0c503040bf02d40b302b40a7028c09d025c095022c089020c07f01c406d01ac06701940610164053013c049011c04300f403b00d402f00ac029009401f0074017004c011003400b001c005 (Nat.mul 14 i)) 16383
private def m := 1899

private lemma offset_ok {a s q i : ℕ} (hq : q % 6 = 1) (ha : a = 1 ∨ a = 5)
    (hd : q ∣ 6*(s+i)+a) : q ∣ skip a s q + i := by
  have hc : Nat.Coprime q 6 := by rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_comm,Nat.gcd_rec,hq];decide
  have he : 6*((s+q-a*(q/6))+i) = (6*(s+i)+a)+(6-a)*q := by
    rcases ha with rfl|rfl <;> omega
  have hl : q ∣ s+q-a*(q/6)+i := by
    apply hc.dvd_of_dvd_mul_left
    rw [he]
    exact dvd_add hd (dvd_mul_left q _)
  exact Nat.modEq_zero_iff_dvd.mp
    (((Nat.mod_modEq (s+q-a*(q/6)) q).add_right i).trans hl.modEq_zero_nat)

private lemma space {q : ℕ} (hq : 0 < q) : W + q ≤ q * 2^depth q := by
  have h : W/q+1 < 2^depth q := by
    rw [depth,Nat.log2_eq_log_two]
    exact Nat.lt_pow_succ_log_self (by decide) _
  have ht := Nat.mul_le_mul_left q (show W/q + 1 + 1 ≤ 2^depth q from h)
  rw [Nat.mul_succ,Nat.mul_succ] at ht
  have := Nat.mod_add_div W q
  have := Nat.mod_lt W hq
  omega

private lemma one_period {q h i : ℕ} (hh : h < q) (hi : i < q)
    (hd : q ∣ h+i) : first q h = i := by
  have ht : h+i = 0 ∨ h+i = q := by
    obtain ⟨m,he⟩ := hd
    have hm : m < 2 := by
      by_contra! hn
      have := Nat.mul_le_mul_left q hn
      omega
    interval_cases m <;> simp_all
  by_cases hx : h = 0
  · rw [first,Nat.beq_eq.mpr hx,cond_true]
    omega
  rw [first,show Nat.beq h 0 = false by simp [← Bool.not_eq_true,Nat.beq_eq,hx],cond_false]
  change q-h = i
  omega

private lemma plug_ok {a s q v i : ℕ} (hi : i < W)
    (h : v.testBit i = true ∨ (q % 6 = 1 ∧ (a = 1 ∨ a = 5) ∧ q ∣ 6*(s+i)+a)) :
    (plug a s q v).testBit i = true := by
  rcases h with h|⟨ho,ha,hd⟩
  · cases h₁ : Nat.ble W q <;> cases h₂ : Nat.blt (first q (skip a s q)) W <;>
      simp only [plug,h₁,h₂,cond_true,cond_false,Nat.testBit_or,h,Bool.or_true]
  have hq : 0 < q := by omega
  have hb : skip a s q < q := Nat.mod_lt _ hq
  have hs := offset_ok ho ha hd
  by_cases ht : W ≤ q
  · have he := one_period hb (hi.trans_le ht) hs
    simp only [plug,Nat.ble_eq.mpr ht,cond_true,he,Nat.blt_eq.mpr hi]
    change ((1 <<< i) ||| v).testBit i = true
    simp [Nat.shiftLeft_eq]
  rw [plug,show Nat.ble W q = false by simp [← Bool.not_eq_true,Nat.ble_eq,ht],cond_false]
  change (((rep q (depth q)) >>> (skip a s q)) ||| v).testBit i = true
  rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftRight,rep_bits _ _ _ hq]
  have := space hq
  exact Or.inl ⟨by omega,hs⟩

private lemma mask_ok {a s i n : ℕ} {f : ℕ → ℕ} (hi : i < W)
    (h : ∃ j < n, (f j * f j) % 6 = 1 ∧ (a = 1 ∨ a = 5) ∧ f j * f j ∣ 6*(s+i)+a) :
    (mask f a s n).testBit i = true := by
  induction n with
  | zero => obtain ⟨j,hj,_⟩ := h;omega
  | succ n ih =>
    change (plug a s (f n*f n) (mask f a s n)).testBit i = true
    apply plug_ok hi
    obtain ⟨j,hj,hj'⟩ := h
    by_cases he : j = n
    · subst j
      exact Or.inr hj'
    exact Or.inl (ih ⟨j,by omega,hj'⟩)

private lemma base_bit {j : ℕ} (hj : j < D) : limit.testBit j = true := by
  change ((1 <<< D) - 1 : ℕ).testBit j = true
  rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hj

private lemma threshold_ok {g : ℕ → Bool} {f : ℕ → ℕ} {j n r : ℕ} (hj : j < D)
    (h : ∀ i < n, g i = true → (f i).testBit (43691-offset i+j) = true)
    (hr : r ≤ (List.range n).countP g) : (threshold f n r).testBit j = true := by
  induction n generalizing r with
  | zero =>
    simp at hr
    subst r
    exact base_bit hj
  | succ n ih =>
    cases r with
    | zero => exact base_bit hj
    | succ r =>
      change ((threshold f n (r+1)) ||| ((threshold f n r) &&&
        (f n >>> (43691-offset n)))).testBit j = true
      rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_and,Bool.and_eq_true,
        Nat.testBit_shiftRight]
      have he := fun i (hi : i < n) => h i (by omega)
      by_cases hs : g n = true
      · simp [List.range_succ,hs] at hr
        exact Or.inr ⟨ih he hr,h n (by omega) hs⟩
      simp [List.range_succ,hs] at hr
      exact Or.inl (ih he hr)

-- It suffices to check that each gap in the sorted list has no prime in it.
-- The final endpoint is 16383.
private def excluded (p : ℕ) : Bool :=
  if p ≤ 128 then decide (¬p.Prime) else !(Nat.beq (Nat.gcd p (Nat.factorial 128)) 1)

private lemma includePrime {p : ℕ} (hp : p.Prime) : excluded p = false := by
  by_cases h : p ≤ 128
  · simp [excluded,h,hp]
  have h₁ := hp.coprime_iff_not_dvd.mpr (mt hp.dvd_factorial.mp h)
  simp [excluded,h,h₁.gcd_eq_one]

private def gap (b : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => excluded (b+i+1) && gap b i

private lemma gap_ok {b k p : ℕ} (h : gap b k = true) (hp : p.Prime) (h₁ : b < p) :
    b+k < p := by
  induction k with
  | zero => simpa using h₁
  | succ k ih =>
    rw [gap,Bool.and_eq_true] at h
    have hl := ih h.2
    by_contra! hu
    rw [show b+k+1 = p by omega,includePrime hp] at h
    cases h.1

private def prev (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 4
  | i+1 => f i

private def listed (f : ℕ → ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => gap (prev f i) (f i - prev f i - 1) && listed f i

private lemma listed_ok {f : ℕ → ℕ} {n p : ℕ} (h : listed f n = true)
    (hp : p.Prime) (h₁ : 5 ≤ p) (h₂ : p ≤ prev f n) :
    ∃ i < n, f i = p := by
  induction n with
  | zero => simp only [prev] at h₂;omega
  | succ n ih =>
    rw [listed,Bool.and_eq_true] at h
    rw [prev] at h₂
    by_cases hl : p ≤ prev f n
    · obtain ⟨i,hi,he⟩ := ih h.2 hl
      exact ⟨i,by omega,he⟩
    have := gap_ok h.1 hp (by omega)
    exact ⟨n,by omega,by omega⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 50000 in
private lemma allPrimes {p : ℕ} (hp : p.Prime) (h₁ : 5 ≤ p) (h₂ : p < 16384) :
    ∃ i < m, primes i = p := by
  apply listed_ok (by decide +kernel : listed primes m = true) hp h₁
  rw [show prev primes m = 16383 by decide +kernel]
  omega

private lemma flag_ok {a s z p v i : ℕ} (ha : a < 6)
    (h : v.testBit i = true ∨ p*p*z = 6*(s+i)+a) :
    (flag a s z p v).testBit i = true := by
  rcases h with h|h
  · cases h₁ : Nat.beq (Nat.mod (Nat.mul (Nat.mul p p) z) 6) a <;>
      cases h₂ : Nat.ble s (Nat.div (Nat.mul (Nat.mul p p) z) 6) <;>
      simp only [flag,h₁,h₂,cond_true,cond_false,h,Nat.testBit_or,Bool.or_true]
  have hh : Nat.mul (Nat.mul p p) z = 6*(s+i)+a := h
  have he : Nat.mod (6*(s+i)+a) 6 = a := by change (6*(s+i)+a)%6 = a;omega
  have hf : Nat.div (6*(s+i)+a) 6 = s+i := by change (6*(s+i)+a)/6 = s+i;omega
  simp only [flag,hh,he,hf,Nat.beq_eq.mpr (rfl : a = a),
    Nat.ble_eq.mpr (Nat.le_add_right _ _),cond_true]
  change ((1 <<< (s+i-s)) ||| v).testBit i = true
  simp [Nat.shiftLeft_eq]

private lemma scan_ok {a s z l n v i : ℕ} (ha : a < 6)
    (h : v.testBit i = true ∨ ∃ p, l ≤ p ∧ p < l+n ∧ p*p*z = 6*(s+i)+a) :
    (scan a s z l n v).testBit i = true := by
  induction n with
  | zero =>
    rcases h with h|⟨p,h₁,h₂,_⟩
    · exact h
    omega
  | succ n ih =>
    change (flag a s z (l+n) (scan a s z l n v)).testBit i = true
    apply flag_ok ha
    rcases h with h|⟨p,h₁,h₂,h⟩
    · exact Or.inl (ih (Or.inl h))
    by_cases he : p = l+n
    · exact Or.inr (he ▸ h)
    exact Or.inl (ih (Or.inr ⟨p,h₁,by omega,h⟩))

private lemma large_ok {a s i n : ℕ} (ha₀ : 0 < a) (ha : a < 6) (hi : i < W)
    (h : ∃ j < n, ∃ p, 16384 ≤ p ∧ p*p*(6*j+a) = 6*(s+i)+a) :
    (large a s n).testBit i = true := by
  induction n with
  | zero => obtain ⟨j,hj,_⟩ := h;omega
  | succ n ih =>
    change (oneline a s (6*n+a) (large a s n)).testBit i = true
    unfold oneline
    apply scan_ok ha
    obtain ⟨j,hj,p,hp,h⟩ := h
    by_cases he : j = n
    · subst j
      let z := 6*n+a
      have hz : 0 < z := by unfold z;omega
      have h₀ : low s z ≤ p := by
        apply max_le hp
        have he : 6*s/z ≤ p*p := by
          apply Nat.div_le_of_le_mul
          rw [mul_comm z]
          change 6*s ≤ p*p*(6*n+a)
          omega
        apply Nat.le_of_lt_succ
        rw [Nat.sqrt_lt]
        nlinarith only [he]
      have h₁ : p ≤ high s z := by
        rw [high,Nat.le_sqrt,Nat.le_div_iff_mul_le hz]
        change p*p*(6*n+a) ≤ _
        omega
      unfold z at h₀ h₁
      exact Or.inr ⟨p,h₀,by omega,h⟩
    exact Or.inl (ih ⟨j,by omega,p,hp,h⟩)


private lemma pick_ok {a : ℕ} (ha : a = 1 ∨ a = 5) (f : ℕ → ℕ) (s n : ℕ) :
    (bif Nat.beq a 1 then together f 1 s n else together f 5 s n) = together f a s n := by
  rcases ha with rfl|rfl <;> rfl

private lemma combined {s i a p : ℕ} (ha : a = 1 ∨ a = 5)
    (hi : i < W) (hp : p.Prime) (h₁ : 5 ≤ p) (h₂ : (p*p)%6 = 1)
    (hd : p*p ∣ 6*(s+i)+a) (hu : 6*(s+i)+a < 2^34) :
    (together primes a s m).testBit i = true := by
  change (mask primes a s m ||| large a s 11).testBit i = true
  rw [Nat.testBit_or,Bool.or_eq_true]
  by_cases hh : p < 16384
  · obtain ⟨j,hj,hj'⟩ := allPrimes hp h₁ hh
    apply Or.inl
    apply mask_ok hi
    refine ⟨j,hj,?_⟩
    rw [hj']
    exact ⟨h₂,ha,hd⟩
  obtain ⟨z,hz⟩ := hd
  have hz₁ : z < 64 := by
    by_contra! h
    have := Nat.mul_le_mul (Nat.mul_le_mul (le_of_not_gt hh) (le_of_not_gt hh)) h
    omega
  have hz₂ : z%6 = a := by
    have ht := congrArg (fun x : ℕ => x%6) hz
    change (6*(s+i)+a)%6 = (p*p*z)%6 at ht
    rw [Nat.mul_mod (p*p),h₂,one_mul,Nat.mod_mod] at ht
    omega
  apply Or.inr
  apply large_ok (by omega) (by omega) hi
  refine ⟨z/6,by omega,p,by omega,?_⟩
  rw [show 6*(z/6)+a=z by omega]
  exact hz.symm

private lemma batch_ok {f : ℕ → ℕ} {d t k : ℕ} (h : batch f d t k = true) :
    ∀ s, t ≤ s → s < t+k → clear f d s = true := by
  induction k with
  | zero => intro s hl hu;omega
  | succ k ih =>
    rw [batch,Bool.and_eq_true] at h
    intro s hl hu
    by_cases hs : s = t+k
    · exact hs.symm ▸ h.1
    exact ih h.2 s hl (by omega)

private def rangeOK (a b : ℕ) : Prop :=
  ∀ s, a ≤ s → s < b → clear primes m s = true

private lemma join {a b c : ℕ} (h : rangeOK a b) (h' : rangeOK b c) :
    rangeOK a c := by
  intro s hl hu
  by_cases hs : s < b
  · exact h s hl hs
  exact h' s (by omega) hu

private lemma interval (t k : ℕ) (h : batch primes m t k = true) :
    rangeOK t (t+k) := batch_ok h


private def marked (n i : ℕ) : Bool := decide (¬ Squarefree (n - 2^(i+1)))

private lemma excludes {n j s i : ℕ} (hj : j < D)
    (he : n = 6*(D*s+43691+j)+3) (hu : n < 2^34)
    (hi : i < 18) (hb : marked n i = true) :
    (pick primes (D*s) m i).testBit (43691-offset i+j) = true := by
  have hl : ∀ a : Fin 18, (res a = 1 ∨ res a = 5) ∧ offset a ≤ 43691 ∧
      2^(a.val+1) + res a = 6*offset a + 3 := by decide +kernel
  obtain ⟨ha,hh,hx⟩ := hl ⟨i,hi⟩
  change res i = 1 ∨ res i = 5 at ha
  change offset i ≤ 43691 at hh
  change 2^(i+1) + res i = 6*offset i + 3 at hx
  have he' : n - 2^(i+1) = 6*(D*s+(43691-offset i+j))+res i := by omega
  have hw : 43691-offset i+j < W := by
    have := Nat.sub_le 43691 (offset i)
    unfold W
    unfold D at hj
    omega
  unfold marked at hb
  have hbad := of_decide_eq_true hb
  rw [Nat.squarefree_iff_prime_squarefree] at hbad
  push Not at hbad
  obtain ⟨p,hp,hpd⟩ := hbad
  have hm : p ∣ n - 2^(i+1) := dvd_trans (dvd_mul_right p p) hpd
  have hp₁ : 5 ≤ p := by
    by_contra! hh'
    have h₂ := hp.two_le
    interval_cases p
    · omega
    · omega
    · exact (by decide : ¬ Nat.Prime 4) hp
  have hp₃ : (p*p)%6 = 1 := by
    have ht : ¬ 2 ∣ p := fun h => (show p ≠ 2 by omega)
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm
    have hy : ¬ 3 ∣ p := fun h => (show p ≠ 3 by omega)
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm
    rw [Nat.mul_mod]
    rcases (show p%6 = 1 ∨ p%6 = 5 by omega) with h|h <;> rw [h]
  rw [pick,pick_ok ha]
  apply combined ha hw hp hp₁ hp₃
  · rw [← he']
    exact hpd
  rw [← he']
  exact (Nat.sub_le _ _).trans_lt hu

private lemma upper (checked : rangeOK 0 683) (n : ℕ) (ho : Odd n) (hl : 2^18 < n)
    (hu : n < 2^34) (hd : 3 ∣ n) : (List.range 18).countP (marked n) ≤ 9 := by
  obtain ⟨l,he⟩ := ho
  let s := (n/6-43691)/4194304
  let j := (n/6-43691)%4194304
  have hj : j < D := by unfold j D;omega
  have hs : s < 683 := by unfold s;omega
  have hn : n = 6*(D*s+43691+j)+3 := by unfold D s j;omega
  have h := checked s (Nat.zero_le s) hs
  rw [clear,Nat.beq_eq] at h
  change threshold (pick primes (D*s) m) 18 10 = 0 at h
  by_contra! hc
  have hb : (threshold (pick primes (D*s) m) 18 10).testBit j = true :=
    threshold_ok hj (fun i hi => excludes hj hn hu hi) hc
  rw [h] at hb
  simp at hb

private def primeChoice (i : ℕ) : ℕ :=
  [0,13,11,0,0,61,67,0,5,29,37,0,0,0,7,0,0,19][i]?.getD 0

private def witness (i : ℕ) : Bool :=
  let p := primeChoice i
  decide (p.Prime ∧ p*p ∣ 853273737 - 2^(i+1))

private lemma attained : 9 ≤ (List.range 18).countP (marked 853273737) := by
  have h : 9 ≤ (List.range 18).countP witness := by decide +kernel
  refine h.trans (List.countP_mono_left ?_)
  intro i _ hi
  unfold witness at hi
  unfold marked
  apply decide_eq_true
  rw [Nat.squarefree_iff_prime_squarefree]
  obtain ⟨hp,hd⟩ := of_decide_eq_true hi
  exact fun he => he _ hp hd

private def usable (n i : ℕ) := !marked n i

private lemma tally (n : ℕ) (l : List ℕ) :
    l.countP (marked n) + l.countP (usable n) = l.length := by
  induction l with
  | nil => simp
  | cons i l ih =>
    cases h : marked n i <;> simp only [List.countP_cons,usable,h,List.length_cons] <;>
      simp <;> omega

private lemma many (checked : rangeOK 0 683) (n : ℕ) (ho : Odd n) (hl : 2^18 < n)
    (hu : n < 2^34) (hd : 3 ∣ n) : 9 ≤ (List.range 18).countP (usable n) := by
  have h := tally n (List.range 18)
  rw [List.length_range] at h
  have := upper checked n ho hl hu hd
  omega

private lemma one (checked : rangeOK 0 683) (n : ℕ) (ho : Odd n) (hl : 2^18 < n)
    (hu : n < 2^34) (hd : 3 ∣ n) : ∃ k l : ℕ, Squarefree k ∧ n = k + 2^l := by
  have hh := many checked n ho hl hu hd
  by_contra! hn
  have hz (l : List ℕ) (hl' : ∀ i ∈ l, i < 18) : l.countP (usable n) = 0 := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      have h : 2^(i+1) ≤ n :=
        (Nat.pow_le_pow_right (by decide) (hl' i (by simp))).trans hl.le
      have hh' := hn (n-2^(i+1)) (i+1)
      have hh'' : ¬ Squarefree (n-2^(i+1)) := by
        intro hs
        exact hh' hs (Nat.sub_add_cancel h).symm
      simp only [List.countP_cons,ih (fun a ha => hl' a (by simp [ha]))]
      simp [usable,marked,hh'']
  rw [hz _ (fun _ h => List.mem_range.mp h)] at hh
  omega


set_option maxHeartbeats 100000000 in
set_option maxRecDepth 50000 in
private lemma verify0 : rangeOK 0 342 :=
  (join (join (join (join (join (join (join (join 
    (interval 0 1 (by decide +kernel)) 
    (interval 1 1 (by decide +kernel))) (join 
    (interval 2 1 (by decide +kernel)) (join 
    (interval 3 1 (by decide +kernel)) 
    (interval 4 1 (by decide +kernel))))) (join (join 
    (interval 5 1 (by decide +kernel)) 
    (interval 6 1 (by decide +kernel))) (join 
    (interval 7 1 (by decide +kernel)) (join 
    (interval 8 1 (by decide +kernel)) 
    (interval 9 1 (by decide +kernel)))))) (join (join (join 
    (interval 10 1 (by decide +kernel)) 
    (interval 11 1 (by decide +kernel))) (join 
    (interval 12 1 (by decide +kernel)) (join 
    (interval 13 1 (by decide +kernel)) 
    (interval 14 1 (by decide +kernel))))) (join (join 
    (interval 15 1 (by decide +kernel)) (join 
    (interval 16 1 (by decide +kernel)) 
    (interval 17 1 (by decide +kernel)))) (join 
    (interval 18 1 (by decide +kernel)) (join 
    (interval 19 1 (by decide +kernel)) 
    (interval 20 1 (by decide +kernel))))))) (join (join (join (join 
    (interval 21 1 (by decide +kernel)) 
    (interval 22 1 (by decide +kernel))) (join 
    (interval 23 1 (by decide +kernel)) (join 
    (interval 24 1 (by decide +kernel)) 
    (interval 25 1 (by decide +kernel))))) (join (join 
    (interval 26 1 (by decide +kernel)) 
    (interval 27 1 (by decide +kernel))) (join 
    (interval 28 1 (by decide +kernel)) (join 
    (interval 29 1 (by decide +kernel)) 
    (interval 30 1 (by decide +kernel)))))) (join (join (join 
    (interval 31 1 (by decide +kernel)) 
    (interval 32 1 (by decide +kernel))) (join 
    (interval 33 1 (by decide +kernel)) (join 
    (interval 34 1 (by decide +kernel)) 
    (interval 35 1 (by decide +kernel))))) (join (join 
    (interval 36 1 (by decide +kernel)) (join 
    (interval 37 1 (by decide +kernel)) 
    (interval 38 1 (by decide +kernel)))) (join 
    (interval 39 1 (by decide +kernel)) (join 
    (interval 40 1 (by decide +kernel)) 
    (interval 41 1 (by decide +kernel)))))))) (join (join (join (join (join 
    (interval 42 1 (by decide +kernel)) 
    (interval 43 1 (by decide +kernel))) (join 
    (interval 44 1 (by decide +kernel)) (join 
    (interval 45 1 (by decide +kernel)) 
    (interval 46 1 (by decide +kernel))))) (join (join 
    (interval 47 1 (by decide +kernel)) 
    (interval 48 1 (by decide +kernel))) (join 
    (interval 49 1 (by decide +kernel)) (join 
    (interval 50 1 (by decide +kernel)) 
    (interval 51 1 (by decide +kernel)))))) (join (join (join 
    (interval 52 1 (by decide +kernel)) 
    (interval 53 1 (by decide +kernel))) (join 
    (interval 54 1 (by decide +kernel)) (join 
    (interval 55 1 (by decide +kernel)) 
    (interval 56 1 (by decide +kernel))))) (join (join 
    (interval 57 1 (by decide +kernel)) (join 
    (interval 58 1 (by decide +kernel)) 
    (interval 59 1 (by decide +kernel)))) (join 
    (interval 60 1 (by decide +kernel)) (join 
    (interval 61 1 (by decide +kernel)) 
    (interval 62 1 (by decide +kernel))))))) (join (join (join (join 
    (interval 63 1 (by decide +kernel)) 
    (interval 64 1 (by decide +kernel))) (join 
    (interval 65 1 (by decide +kernel)) (join 
    (interval 66 1 (by decide +kernel)) 
    (interval 67 1 (by decide +kernel))))) (join (join 
    (interval 68 1 (by decide +kernel)) (join 
    (interval 69 1 (by decide +kernel)) 
    (interval 70 1 (by decide +kernel)))) (join 
    (interval 71 1 (by decide +kernel)) (join 
    (interval 72 1 (by decide +kernel)) 
    (interval 73 1 (by decide +kernel)))))) (join (join (join 
    (interval 74 1 (by decide +kernel)) 
    (interval 75 1 (by decide +kernel))) (join 
    (interval 76 1 (by decide +kernel)) (join 
    (interval 77 1 (by decide +kernel)) 
    (interval 78 1 (by decide +kernel))))) (join (join 
    (interval 79 1 (by decide +kernel)) (join 
    (interval 80 1 (by decide +kernel)) 
    (interval 81 1 (by decide +kernel)))) (join 
    (interval 82 1 (by decide +kernel)) (join 
    (interval 83 1 (by decide +kernel)) 
    (interval 84 1 (by decide +kernel))))))))) (join (join (join (join (join (join 
    (interval 85 1 (by decide +kernel)) 
    (interval 86 1 (by decide +kernel))) (join 
    (interval 87 1 (by decide +kernel)) (join 
    (interval 88 1 (by decide +kernel)) 
    (interval 89 1 (by decide +kernel))))) (join (join 
    (interval 90 1 (by decide +kernel)) 
    (interval 91 1 (by decide +kernel))) (join 
    (interval 92 1 (by decide +kernel)) (join 
    (interval 93 1 (by decide +kernel)) 
    (interval 94 1 (by decide +kernel)))))) (join (join (join 
    (interval 95 1 (by decide +kernel)) 
    (interval 96 1 (by decide +kernel))) (join 
    (interval 97 1 (by decide +kernel)) (join 
    (interval 98 1 (by decide +kernel)) 
    (interval 99 1 (by decide +kernel))))) (join (join 
    (interval 100 1 (by decide +kernel)) (join 
    (interval 101 1 (by decide +kernel)) 
    (interval 102 1 (by decide +kernel)))) (join 
    (interval 103 1 (by decide +kernel)) (join 
    (interval 104 1 (by decide +kernel)) 
    (interval 105 1 (by decide +kernel))))))) (join (join (join (join 
    (interval 106 1 (by decide +kernel)) 
    (interval 107 1 (by decide +kernel))) (join 
    (interval 108 1 (by decide +kernel)) (join 
    (interval 109 1 (by decide +kernel)) 
    (interval 110 1 (by decide +kernel))))) (join (join 
    (interval 111 1 (by decide +kernel)) (join 
    (interval 112 1 (by decide +kernel)) 
    (interval 113 1 (by decide +kernel)))) (join 
    (interval 114 1 (by decide +kernel)) (join 
    (interval 115 1 (by decide +kernel)) 
    (interval 116 1 (by decide +kernel)))))) (join (join (join 
    (interval 117 1 (by decide +kernel)) 
    (interval 118 1 (by decide +kernel))) (join 
    (interval 119 1 (by decide +kernel)) (join 
    (interval 120 1 (by decide +kernel)) 
    (interval 121 1 (by decide +kernel))))) (join (join 
    (interval 122 1 (by decide +kernel)) (join 
    (interval 123 1 (by decide +kernel)) 
    (interval 124 1 (by decide +kernel)))) (join 
    (interval 125 1 (by decide +kernel)) (join 
    (interval 126 1 (by decide +kernel)) 
    (interval 127 1 (by decide +kernel)))))))) (join (join (join (join (join 
    (interval 128 1 (by decide +kernel)) 
    (interval 129 1 (by decide +kernel))) (join 
    (interval 130 1 (by decide +kernel)) (join 
    (interval 131 1 (by decide +kernel)) 
    (interval 132 1 (by decide +kernel))))) (join (join 
    (interval 133 1 (by decide +kernel)) 
    (interval 134 1 (by decide +kernel))) (join 
    (interval 135 1 (by decide +kernel)) (join 
    (interval 136 1 (by decide +kernel)) 
    (interval 137 1 (by decide +kernel)))))) (join (join (join 
    (interval 138 1 (by decide +kernel)) 
    (interval 139 1 (by decide +kernel))) (join 
    (interval 140 1 (by decide +kernel)) (join 
    (interval 141 1 (by decide +kernel)) 
    (interval 142 1 (by decide +kernel))))) (join (join 
    (interval 143 1 (by decide +kernel)) (join 
    (interval 144 1 (by decide +kernel)) 
    (interval 145 1 (by decide +kernel)))) (join 
    (interval 146 1 (by decide +kernel)) (join 
    (interval 147 1 (by decide +kernel)) 
    (interval 148 1 (by decide +kernel))))))) (join (join (join (join 
    (interval 149 1 (by decide +kernel)) 
    (interval 150 1 (by decide +kernel))) (join 
    (interval 151 1 (by decide +kernel)) (join 
    (interval 152 1 (by decide +kernel)) 
    (interval 153 1 (by decide +kernel))))) (join (join 
    (interval 154 1 (by decide +kernel)) (join 
    (interval 155 1 (by decide +kernel)) 
    (interval 156 1 (by decide +kernel)))) (join 
    (interval 157 1 (by decide +kernel)) (join 
    (interval 158 1 (by decide +kernel)) 
    (interval 159 1 (by decide +kernel)))))) (join (join (join 
    (interval 160 1 (by decide +kernel)) 
    (interval 161 1 (by decide +kernel))) (join 
    (interval 162 1 (by decide +kernel)) (join 
    (interval 163 1 (by decide +kernel)) 
    (interval 164 1 (by decide +kernel))))) (join (join 
    (interval 165 1 (by decide +kernel)) (join 
    (interval 166 1 (by decide +kernel)) 
    (interval 167 1 (by decide +kernel)))) (join 
    (interval 168 1 (by decide +kernel)) (join 
    (interval 169 1 (by decide +kernel)) 
    (interval 170 1 (by decide +kernel)))))))))) (join (join (join (join (join (join (join 
    (interval 171 1 (by decide +kernel)) 
    (interval 172 1 (by decide +kernel))) (join 
    (interval 173 1 (by decide +kernel)) (join 
    (interval 174 1 (by decide +kernel)) 
    (interval 175 1 (by decide +kernel))))) (join (join 
    (interval 176 1 (by decide +kernel)) 
    (interval 177 1 (by decide +kernel))) (join 
    (interval 178 1 (by decide +kernel)) (join 
    (interval 179 1 (by decide +kernel)) 
    (interval 180 1 (by decide +kernel)))))) (join (join (join 
    (interval 181 1 (by decide +kernel)) 
    (interval 182 1 (by decide +kernel))) (join 
    (interval 183 1 (by decide +kernel)) (join 
    (interval 184 1 (by decide +kernel)) 
    (interval 185 1 (by decide +kernel))))) (join (join 
    (interval 186 1 (by decide +kernel)) (join 
    (interval 187 1 (by decide +kernel)) 
    (interval 188 1 (by decide +kernel)))) (join 
    (interval 189 1 (by decide +kernel)) (join 
    (interval 190 1 (by decide +kernel)) 
    (interval 191 1 (by decide +kernel))))))) (join (join (join (join 
    (interval 192 1 (by decide +kernel)) 
    (interval 193 1 (by decide +kernel))) (join 
    (interval 194 1 (by decide +kernel)) (join 
    (interval 195 1 (by decide +kernel)) 
    (interval 196 1 (by decide +kernel))))) (join (join 
    (interval 197 1 (by decide +kernel)) 
    (interval 198 1 (by decide +kernel))) (join 
    (interval 199 1 (by decide +kernel)) (join 
    (interval 200 1 (by decide +kernel)) 
    (interval 201 1 (by decide +kernel)))))) (join (join (join 
    (interval 202 1 (by decide +kernel)) 
    (interval 203 1 (by decide +kernel))) (join 
    (interval 204 1 (by decide +kernel)) (join 
    (interval 205 1 (by decide +kernel)) 
    (interval 206 1 (by decide +kernel))))) (join (join 
    (interval 207 1 (by decide +kernel)) (join 
    (interval 208 1 (by decide +kernel)) 
    (interval 209 1 (by decide +kernel)))) (join 
    (interval 210 1 (by decide +kernel)) (join 
    (interval 211 1 (by decide +kernel)) 
    (interval 212 1 (by decide +kernel)))))))) (join (join (join (join (join 
    (interval 213 1 (by decide +kernel)) 
    (interval 214 1 (by decide +kernel))) (join 
    (interval 215 1 (by decide +kernel)) (join 
    (interval 216 1 (by decide +kernel)) 
    (interval 217 1 (by decide +kernel))))) (join (join 
    (interval 218 1 (by decide +kernel)) 
    (interval 219 1 (by decide +kernel))) (join 
    (interval 220 1 (by decide +kernel)) (join 
    (interval 221 1 (by decide +kernel)) 
    (interval 222 1 (by decide +kernel)))))) (join (join (join 
    (interval 223 1 (by decide +kernel)) 
    (interval 224 1 (by decide +kernel))) (join 
    (interval 225 1 (by decide +kernel)) (join 
    (interval 226 1 (by decide +kernel)) 
    (interval 227 1 (by decide +kernel))))) (join (join 
    (interval 228 1 (by decide +kernel)) (join 
    (interval 229 1 (by decide +kernel)) 
    (interval 230 1 (by decide +kernel)))) (join 
    (interval 231 1 (by decide +kernel)) (join 
    (interval 232 1 (by decide +kernel)) 
    (interval 233 1 (by decide +kernel))))))) (join (join (join (join 
    (interval 234 1 (by decide +kernel)) 
    (interval 235 1 (by decide +kernel))) (join 
    (interval 236 1 (by decide +kernel)) (join 
    (interval 237 1 (by decide +kernel)) 
    (interval 238 1 (by decide +kernel))))) (join (join 
    (interval 239 1 (by decide +kernel)) (join 
    (interval 240 1 (by decide +kernel)) 
    (interval 241 1 (by decide +kernel)))) (join 
    (interval 242 1 (by decide +kernel)) (join 
    (interval 243 1 (by decide +kernel)) 
    (interval 244 1 (by decide +kernel)))))) (join (join (join 
    (interval 245 1 (by decide +kernel)) 
    (interval 246 1 (by decide +kernel))) (join 
    (interval 247 1 (by decide +kernel)) (join 
    (interval 248 1 (by decide +kernel)) 
    (interval 249 1 (by decide +kernel))))) (join (join 
    (interval 250 1 (by decide +kernel)) (join 
    (interval 251 1 (by decide +kernel)) 
    (interval 252 1 (by decide +kernel)))) (join 
    (interval 253 1 (by decide +kernel)) (join 
    (interval 254 1 (by decide +kernel)) 
    (interval 255 1 (by decide +kernel))))))))) (join (join (join (join (join (join 
    (interval 256 1 (by decide +kernel)) 
    (interval 257 1 (by decide +kernel))) (join 
    (interval 258 1 (by decide +kernel)) (join 
    (interval 259 1 (by decide +kernel)) 
    (interval 260 1 (by decide +kernel))))) (join (join 
    (interval 261 1 (by decide +kernel)) 
    (interval 262 1 (by decide +kernel))) (join 
    (interval 263 1 (by decide +kernel)) (join 
    (interval 264 1 (by decide +kernel)) 
    (interval 265 1 (by decide +kernel)))))) (join (join (join 
    (interval 266 1 (by decide +kernel)) 
    (interval 267 1 (by decide +kernel))) (join 
    (interval 268 1 (by decide +kernel)) (join 
    (interval 269 1 (by decide +kernel)) 
    (interval 270 1 (by decide +kernel))))) (join (join 
    (interval 271 1 (by decide +kernel)) (join 
    (interval 272 1 (by decide +kernel)) 
    (interval 273 1 (by decide +kernel)))) (join 
    (interval 274 1 (by decide +kernel)) (join 
    (interval 275 1 (by decide +kernel)) 
    (interval 276 1 (by decide +kernel))))))) (join (join (join (join 
    (interval 277 1 (by decide +kernel)) 
    (interval 278 1 (by decide +kernel))) (join 
    (interval 279 1 (by decide +kernel)) (join 
    (interval 280 1 (by decide +kernel)) 
    (interval 281 1 (by decide +kernel))))) (join (join 
    (interval 282 1 (by decide +kernel)) (join 
    (interval 283 1 (by decide +kernel)) 
    (interval 284 1 (by decide +kernel)))) (join 
    (interval 285 1 (by decide +kernel)) (join 
    (interval 286 1 (by decide +kernel)) 
    (interval 287 1 (by decide +kernel)))))) (join (join (join 
    (interval 288 1 (by decide +kernel)) 
    (interval 289 1 (by decide +kernel))) (join 
    (interval 290 1 (by decide +kernel)) (join 
    (interval 291 1 (by decide +kernel)) 
    (interval 292 1 (by decide +kernel))))) (join (join 
    (interval 293 1 (by decide +kernel)) (join 
    (interval 294 1 (by decide +kernel)) 
    (interval 295 1 (by decide +kernel)))) (join 
    (interval 296 1 (by decide +kernel)) (join 
    (interval 297 1 (by decide +kernel)) 
    (interval 298 1 (by decide +kernel)))))))) (join (join (join (join (join 
    (interval 299 1 (by decide +kernel)) 
    (interval 300 1 (by decide +kernel))) (join 
    (interval 301 1 (by decide +kernel)) (join 
    (interval 302 1 (by decide +kernel)) 
    (interval 303 1 (by decide +kernel))))) (join (join 
    (interval 304 1 (by decide +kernel)) 
    (interval 305 1 (by decide +kernel))) (join 
    (interval 306 1 (by decide +kernel)) (join 
    (interval 307 1 (by decide +kernel)) 
    (interval 308 1 (by decide +kernel)))))) (join (join (join 
    (interval 309 1 (by decide +kernel)) 
    (interval 310 1 (by decide +kernel))) (join 
    (interval 311 1 (by decide +kernel)) (join 
    (interval 312 1 (by decide +kernel)) 
    (interval 313 1 (by decide +kernel))))) (join (join 
    (interval 314 1 (by decide +kernel)) (join 
    (interval 315 1 (by decide +kernel)) 
    (interval 316 1 (by decide +kernel)))) (join 
    (interval 317 1 (by decide +kernel)) (join 
    (interval 318 1 (by decide +kernel)) 
    (interval 319 1 (by decide +kernel))))))) (join (join (join (join 
    (interval 320 1 (by decide +kernel)) 
    (interval 321 1 (by decide +kernel))) (join 
    (interval 322 1 (by decide +kernel)) (join 
    (interval 323 1 (by decide +kernel)) 
    (interval 324 1 (by decide +kernel))))) (join (join 
    (interval 325 1 (by decide +kernel)) (join 
    (interval 326 1 (by decide +kernel)) 
    (interval 327 1 (by decide +kernel)))) (join 
    (interval 328 1 (by decide +kernel)) (join 
    (interval 329 1 (by decide +kernel)) 
    (interval 330 1 (by decide +kernel)))))) (join (join (join 
    (interval 331 1 (by decide +kernel)) 
    (interval 332 1 (by decide +kernel))) (join 
    (interval 333 1 (by decide +kernel)) (join 
    (interval 334 1 (by decide +kernel)) 
    (interval 335 1 (by decide +kernel))))) (join (join 
    (interval 336 1 (by decide +kernel)) (join 
    (interval 337 1 (by decide +kernel)) 
    (interval 338 1 (by decide +kernel)))) (join 
    (interval 339 1 (by decide +kernel)) (join 
    (interval 340 1 (by decide +kernel)) 
    (interval 341 1 (by decide +kernel)))))))))))

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 50000 in
private lemma verify342 : rangeOK 342 683 :=
  (join (join (join (join (join (join (join (join 
    (interval 342 1 (by decide +kernel)) 
    (interval 343 1 (by decide +kernel))) (join 
    (interval 344 1 (by decide +kernel)) (join 
    (interval 345 1 (by decide +kernel)) 
    (interval 346 1 (by decide +kernel))))) (join (join 
    (interval 347 1 (by decide +kernel)) 
    (interval 348 1 (by decide +kernel))) (join 
    (interval 349 1 (by decide +kernel)) (join 
    (interval 350 1 (by decide +kernel)) 
    (interval 351 1 (by decide +kernel)))))) (join (join (join 
    (interval 352 1 (by decide +kernel)) 
    (interval 353 1 (by decide +kernel))) (join 
    (interval 354 1 (by decide +kernel)) (join 
    (interval 355 1 (by decide +kernel)) 
    (interval 356 1 (by decide +kernel))))) (join (join 
    (interval 357 1 (by decide +kernel)) (join 
    (interval 358 1 (by decide +kernel)) 
    (interval 359 1 (by decide +kernel)))) (join 
    (interval 360 1 (by decide +kernel)) (join 
    (interval 361 1 (by decide +kernel)) 
    (interval 362 1 (by decide +kernel))))))) (join (join (join (join 
    (interval 363 1 (by decide +kernel)) 
    (interval 364 1 (by decide +kernel))) (join 
    (interval 365 1 (by decide +kernel)) (join 
    (interval 366 1 (by decide +kernel)) 
    (interval 367 1 (by decide +kernel))))) (join (join 
    (interval 368 1 (by decide +kernel)) 
    (interval 369 1 (by decide +kernel))) (join 
    (interval 370 1 (by decide +kernel)) (join 
    (interval 371 1 (by decide +kernel)) 
    (interval 372 1 (by decide +kernel)))))) (join (join (join 
    (interval 373 1 (by decide +kernel)) 
    (interval 374 1 (by decide +kernel))) (join 
    (interval 375 1 (by decide +kernel)) (join 
    (interval 376 1 (by decide +kernel)) 
    (interval 377 1 (by decide +kernel))))) (join (join 
    (interval 378 1 (by decide +kernel)) (join 
    (interval 379 1 (by decide +kernel)) 
    (interval 380 1 (by decide +kernel)))) (join 
    (interval 381 1 (by decide +kernel)) (join 
    (interval 382 1 (by decide +kernel)) 
    (interval 383 1 (by decide +kernel)))))))) (join (join (join (join (join 
    (interval 384 1 (by decide +kernel)) 
    (interval 385 1 (by decide +kernel))) (join 
    (interval 386 1 (by decide +kernel)) (join 
    (interval 387 1 (by decide +kernel)) 
    (interval 388 1 (by decide +kernel))))) (join (join 
    (interval 389 1 (by decide +kernel)) 
    (interval 390 1 (by decide +kernel))) (join 
    (interval 391 1 (by decide +kernel)) (join 
    (interval 392 1 (by decide +kernel)) 
    (interval 393 1 (by decide +kernel)))))) (join (join (join 
    (interval 394 1 (by decide +kernel)) 
    (interval 395 1 (by decide +kernel))) (join 
    (interval 396 1 (by decide +kernel)) (join 
    (interval 397 1 (by decide +kernel)) 
    (interval 398 1 (by decide +kernel))))) (join (join 
    (interval 399 1 (by decide +kernel)) (join 
    (interval 400 1 (by decide +kernel)) 
    (interval 401 1 (by decide +kernel)))) (join 
    (interval 402 1 (by decide +kernel)) (join 
    (interval 403 1 (by decide +kernel)) 
    (interval 404 1 (by decide +kernel))))))) (join (join (join (join 
    (interval 405 1 (by decide +kernel)) 
    (interval 406 1 (by decide +kernel))) (join 
    (interval 407 1 (by decide +kernel)) (join 
    (interval 408 1 (by decide +kernel)) 
    (interval 409 1 (by decide +kernel))))) (join (join 
    (interval 410 1 (by decide +kernel)) (join 
    (interval 411 1 (by decide +kernel)) 
    (interval 412 1 (by decide +kernel)))) (join 
    (interval 413 1 (by decide +kernel)) (join 
    (interval 414 1 (by decide +kernel)) 
    (interval 415 1 (by decide +kernel)))))) (join (join (join 
    (interval 416 1 (by decide +kernel)) 
    (interval 417 1 (by decide +kernel))) (join 
    (interval 418 1 (by decide +kernel)) (join 
    (interval 419 1 (by decide +kernel)) 
    (interval 420 1 (by decide +kernel))))) (join (join 
    (interval 421 1 (by decide +kernel)) (join 
    (interval 422 1 (by decide +kernel)) 
    (interval 423 1 (by decide +kernel)))) (join 
    (interval 424 1 (by decide +kernel)) (join 
    (interval 425 1 (by decide +kernel)) 
    (interval 426 1 (by decide +kernel))))))))) (join (join (join (join (join (join 
    (interval 427 1 (by decide +kernel)) 
    (interval 428 1 (by decide +kernel))) (join 
    (interval 429 1 (by decide +kernel)) (join 
    (interval 430 1 (by decide +kernel)) 
    (interval 431 1 (by decide +kernel))))) (join (join 
    (interval 432 1 (by decide +kernel)) 
    (interval 433 1 (by decide +kernel))) (join 
    (interval 434 1 (by decide +kernel)) (join 
    (interval 435 1 (by decide +kernel)) 
    (interval 436 1 (by decide +kernel)))))) (join (join (join 
    (interval 437 1 (by decide +kernel)) 
    (interval 438 1 (by decide +kernel))) (join 
    (interval 439 1 (by decide +kernel)) (join 
    (interval 440 1 (by decide +kernel)) 
    (interval 441 1 (by decide +kernel))))) (join (join 
    (interval 442 1 (by decide +kernel)) (join 
    (interval 443 1 (by decide +kernel)) 
    (interval 444 1 (by decide +kernel)))) (join 
    (interval 445 1 (by decide +kernel)) (join 
    (interval 446 1 (by decide +kernel)) 
    (interval 447 1 (by decide +kernel))))))) (join (join (join (join 
    (interval 448 1 (by decide +kernel)) 
    (interval 449 1 (by decide +kernel))) (join 
    (interval 450 1 (by decide +kernel)) (join 
    (interval 451 1 (by decide +kernel)) 
    (interval 452 1 (by decide +kernel))))) (join (join 
    (interval 453 1 (by decide +kernel)) 
    (interval 454 1 (by decide +kernel))) (join 
    (interval 455 1 (by decide +kernel)) (join 
    (interval 456 1 (by decide +kernel)) 
    (interval 457 1 (by decide +kernel)))))) (join (join (join 
    (interval 458 1 (by decide +kernel)) 
    (interval 459 1 (by decide +kernel))) (join 
    (interval 460 1 (by decide +kernel)) (join 
    (interval 461 1 (by decide +kernel)) 
    (interval 462 1 (by decide +kernel))))) (join (join 
    (interval 463 1 (by decide +kernel)) (join 
    (interval 464 1 (by decide +kernel)) 
    (interval 465 1 (by decide +kernel)))) (join 
    (interval 466 1 (by decide +kernel)) (join 
    (interval 467 1 (by decide +kernel)) 
    (interval 468 1 (by decide +kernel)))))))) (join (join (join (join (join 
    (interval 469 1 (by decide +kernel)) 
    (interval 470 1 (by decide +kernel))) (join 
    (interval 471 1 (by decide +kernel)) (join 
    (interval 472 1 (by decide +kernel)) 
    (interval 473 1 (by decide +kernel))))) (join (join 
    (interval 474 1 (by decide +kernel)) 
    (interval 475 1 (by decide +kernel))) (join 
    (interval 476 1 (by decide +kernel)) (join 
    (interval 477 1 (by decide +kernel)) 
    (interval 478 1 (by decide +kernel)))))) (join (join (join 
    (interval 479 1 (by decide +kernel)) 
    (interval 480 1 (by decide +kernel))) (join 
    (interval 481 1 (by decide +kernel)) (join 
    (interval 482 1 (by decide +kernel)) 
    (interval 483 1 (by decide +kernel))))) (join (join 
    (interval 484 1 (by decide +kernel)) (join 
    (interval 485 1 (by decide +kernel)) 
    (interval 486 1 (by decide +kernel)))) (join 
    (interval 487 1 (by decide +kernel)) (join 
    (interval 488 1 (by decide +kernel)) 
    (interval 489 1 (by decide +kernel))))))) (join (join (join (join 
    (interval 490 1 (by decide +kernel)) 
    (interval 491 1 (by decide +kernel))) (join 
    (interval 492 1 (by decide +kernel)) (join 
    (interval 493 1 (by decide +kernel)) 
    (interval 494 1 (by decide +kernel))))) (join (join 
    (interval 495 1 (by decide +kernel)) (join 
    (interval 496 1 (by decide +kernel)) 
    (interval 497 1 (by decide +kernel)))) (join 
    (interval 498 1 (by decide +kernel)) (join 
    (interval 499 1 (by decide +kernel)) 
    (interval 500 1 (by decide +kernel)))))) (join (join (join 
    (interval 501 1 (by decide +kernel)) 
    (interval 502 1 (by decide +kernel))) (join 
    (interval 503 1 (by decide +kernel)) (join 
    (interval 504 1 (by decide +kernel)) 
    (interval 505 1 (by decide +kernel))))) (join (join 
    (interval 506 1 (by decide +kernel)) (join 
    (interval 507 1 (by decide +kernel)) 
    (interval 508 1 (by decide +kernel)))) (join 
    (interval 509 1 (by decide +kernel)) (join 
    (interval 510 1 (by decide +kernel)) 
    (interval 511 1 (by decide +kernel)))))))))) (join (join (join (join (join (join (join 
    (interval 512 1 (by decide +kernel)) 
    (interval 513 1 (by decide +kernel))) (join 
    (interval 514 1 (by decide +kernel)) (join 
    (interval 515 1 (by decide +kernel)) 
    (interval 516 1 (by decide +kernel))))) (join (join 
    (interval 517 1 (by decide +kernel)) 
    (interval 518 1 (by decide +kernel))) (join 
    (interval 519 1 (by decide +kernel)) (join 
    (interval 520 1 (by decide +kernel)) 
    (interval 521 1 (by decide +kernel)))))) (join (join (join 
    (interval 522 1 (by decide +kernel)) 
    (interval 523 1 (by decide +kernel))) (join 
    (interval 524 1 (by decide +kernel)) (join 
    (interval 525 1 (by decide +kernel)) 
    (interval 526 1 (by decide +kernel))))) (join (join 
    (interval 527 1 (by decide +kernel)) (join 
    (interval 528 1 (by decide +kernel)) 
    (interval 529 1 (by decide +kernel)))) (join 
    (interval 530 1 (by decide +kernel)) (join 
    (interval 531 1 (by decide +kernel)) 
    (interval 532 1 (by decide +kernel))))))) (join (join (join (join 
    (interval 533 1 (by decide +kernel)) 
    (interval 534 1 (by decide +kernel))) (join 
    (interval 535 1 (by decide +kernel)) (join 
    (interval 536 1 (by decide +kernel)) 
    (interval 537 1 (by decide +kernel))))) (join (join 
    (interval 538 1 (by decide +kernel)) 
    (interval 539 1 (by decide +kernel))) (join 
    (interval 540 1 (by decide +kernel)) (join 
    (interval 541 1 (by decide +kernel)) 
    (interval 542 1 (by decide +kernel)))))) (join (join (join 
    (interval 543 1 (by decide +kernel)) 
    (interval 544 1 (by decide +kernel))) (join 
    (interval 545 1 (by decide +kernel)) (join 
    (interval 546 1 (by decide +kernel)) 
    (interval 547 1 (by decide +kernel))))) (join (join 
    (interval 548 1 (by decide +kernel)) (join 
    (interval 549 1 (by decide +kernel)) 
    (interval 550 1 (by decide +kernel)))) (join 
    (interval 551 1 (by decide +kernel)) (join 
    (interval 552 1 (by decide +kernel)) 
    (interval 553 1 (by decide +kernel)))))))) (join (join (join (join (join 
    (interval 554 1 (by decide +kernel)) 
    (interval 555 1 (by decide +kernel))) (join 
    (interval 556 1 (by decide +kernel)) (join 
    (interval 557 1 (by decide +kernel)) 
    (interval 558 1 (by decide +kernel))))) (join (join 
    (interval 559 1 (by decide +kernel)) 
    (interval 560 1 (by decide +kernel))) (join 
    (interval 561 1 (by decide +kernel)) (join 
    (interval 562 1 (by decide +kernel)) 
    (interval 563 1 (by decide +kernel)))))) (join (join (join 
    (interval 564 1 (by decide +kernel)) 
    (interval 565 1 (by decide +kernel))) (join 
    (interval 566 1 (by decide +kernel)) (join 
    (interval 567 1 (by decide +kernel)) 
    (interval 568 1 (by decide +kernel))))) (join (join 
    (interval 569 1 (by decide +kernel)) (join 
    (interval 570 1 (by decide +kernel)) 
    (interval 571 1 (by decide +kernel)))) (join 
    (interval 572 1 (by decide +kernel)) (join 
    (interval 573 1 (by decide +kernel)) 
    (interval 574 1 (by decide +kernel))))))) (join (join (join (join 
    (interval 575 1 (by decide +kernel)) 
    (interval 576 1 (by decide +kernel))) (join 
    (interval 577 1 (by decide +kernel)) (join 
    (interval 578 1 (by decide +kernel)) 
    (interval 579 1 (by decide +kernel))))) (join (join 
    (interval 580 1 (by decide +kernel)) (join 
    (interval 581 1 (by decide +kernel)) 
    (interval 582 1 (by decide +kernel)))) (join 
    (interval 583 1 (by decide +kernel)) (join 
    (interval 584 1 (by decide +kernel)) 
    (interval 585 1 (by decide +kernel)))))) (join (join (join 
    (interval 586 1 (by decide +kernel)) 
    (interval 587 1 (by decide +kernel))) (join 
    (interval 588 1 (by decide +kernel)) (join 
    (interval 589 1 (by decide +kernel)) 
    (interval 590 1 (by decide +kernel))))) (join (join 
    (interval 591 1 (by decide +kernel)) (join 
    (interval 592 1 (by decide +kernel)) 
    (interval 593 1 (by decide +kernel)))) (join 
    (interval 594 1 (by decide +kernel)) (join 
    (interval 595 1 (by decide +kernel)) 
    (interval 596 1 (by decide +kernel))))))))) (join (join (join (join (join (join 
    (interval 597 1 (by decide +kernel)) 
    (interval 598 1 (by decide +kernel))) (join 
    (interval 599 1 (by decide +kernel)) (join 
    (interval 600 1 (by decide +kernel)) 
    (interval 601 1 (by decide +kernel))))) (join (join 
    (interval 602 1 (by decide +kernel)) 
    (interval 603 1 (by decide +kernel))) (join 
    (interval 604 1 (by decide +kernel)) (join 
    (interval 605 1 (by decide +kernel)) 
    (interval 606 1 (by decide +kernel)))))) (join (join (join 
    (interval 607 1 (by decide +kernel)) 
    (interval 608 1 (by decide +kernel))) (join 
    (interval 609 1 (by decide +kernel)) (join 
    (interval 610 1 (by decide +kernel)) 
    (interval 611 1 (by decide +kernel))))) (join (join 
    (interval 612 1 (by decide +kernel)) (join 
    (interval 613 1 (by decide +kernel)) 
    (interval 614 1 (by decide +kernel)))) (join 
    (interval 615 1 (by decide +kernel)) (join 
    (interval 616 1 (by decide +kernel)) 
    (interval 617 1 (by decide +kernel))))))) (join (join (join (join 
    (interval 618 1 (by decide +kernel)) 
    (interval 619 1 (by decide +kernel))) (join 
    (interval 620 1 (by decide +kernel)) (join 
    (interval 621 1 (by decide +kernel)) 
    (interval 622 1 (by decide +kernel))))) (join (join 
    (interval 623 1 (by decide +kernel)) (join 
    (interval 624 1 (by decide +kernel)) 
    (interval 625 1 (by decide +kernel)))) (join 
    (interval 626 1 (by decide +kernel)) (join 
    (interval 627 1 (by decide +kernel)) 
    (interval 628 1 (by decide +kernel)))))) (join (join (join 
    (interval 629 1 (by decide +kernel)) 
    (interval 630 1 (by decide +kernel))) (join 
    (interval 631 1 (by decide +kernel)) (join 
    (interval 632 1 (by decide +kernel)) 
    (interval 633 1 (by decide +kernel))))) (join (join 
    (interval 634 1 (by decide +kernel)) (join 
    (interval 635 1 (by decide +kernel)) 
    (interval 636 1 (by decide +kernel)))) (join 
    (interval 637 1 (by decide +kernel)) (join 
    (interval 638 1 (by decide +kernel)) 
    (interval 639 1 (by decide +kernel)))))))) (join (join (join (join (join 
    (interval 640 1 (by decide +kernel)) 
    (interval 641 1 (by decide +kernel))) (join 
    (interval 642 1 (by decide +kernel)) (join 
    (interval 643 1 (by decide +kernel)) 
    (interval 644 1 (by decide +kernel))))) (join (join 
    (interval 645 1 (by decide +kernel)) 
    (interval 646 1 (by decide +kernel))) (join 
    (interval 647 1 (by decide +kernel)) (join 
    (interval 648 1 (by decide +kernel)) 
    (interval 649 1 (by decide +kernel)))))) (join (join (join 
    (interval 650 1 (by decide +kernel)) 
    (interval 651 1 (by decide +kernel))) (join 
    (interval 652 1 (by decide +kernel)) (join 
    (interval 653 1 (by decide +kernel)) 
    (interval 654 1 (by decide +kernel))))) (join (join 
    (interval 655 1 (by decide +kernel)) (join 
    (interval 656 1 (by decide +kernel)) 
    (interval 657 1 (by decide +kernel)))) (join 
    (interval 658 1 (by decide +kernel)) (join 
    (interval 659 1 (by decide +kernel)) 
    (interval 660 1 (by decide +kernel))))))) (join (join (join (join 
    (interval 661 1 (by decide +kernel)) 
    (interval 662 1 (by decide +kernel))) (join 
    (interval 663 1 (by decide +kernel)) (join 
    (interval 664 1 (by decide +kernel)) 
    (interval 665 1 (by decide +kernel))))) (join (join 
    (interval 666 1 (by decide +kernel)) (join 
    (interval 667 1 (by decide +kernel)) 
    (interval 668 1 (by decide +kernel)))) (join 
    (interval 669 1 (by decide +kernel)) (join 
    (interval 670 1 (by decide +kernel)) 
    (interval 671 1 (by decide +kernel)))))) (join (join (join 
    (interval 672 1 (by decide +kernel)) 
    (interval 673 1 (by decide +kernel))) (join 
    (interval 674 1 (by decide +kernel)) (join 
    (interval 675 1 (by decide +kernel)) 
    (interval 676 1 (by decide +kernel))))) (join (join 
    (interval 677 1 (by decide +kernel)) (join 
    (interval 678 1 (by decide +kernel)) 
    (interval 679 1 (by decide +kernel)))) (join 
    (interval 680 1 (by decide +kernel)) (join 
    (interval 681 1 (by decide +kernel)) 
    (interval 682 1 (by decide +kernel)))))))))))

private lemma checked : rangeOK 0 683 :=
  (join verify0 verify342)

private theorem sharp : (List.range 18).countP (usable 853273737) = 9 := by
  have h := tally 853273737 (List.range 18)
  rw [List.length_range] at h
  have := many checked 853273737 (by decide) (by decide) (by decide) (by decide)
  have := attained
  omega

end ThirdWindows

theorem OMA.solution : OMA.R_Erdos11_erdos_11_variants_finite_bound2_R2_H1_R1.H1 :=
  ThirdWindows.one ThirdWindows.checked
