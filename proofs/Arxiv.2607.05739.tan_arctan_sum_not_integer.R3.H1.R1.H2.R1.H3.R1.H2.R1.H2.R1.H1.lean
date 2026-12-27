import OMAReductions.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R3_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open Finset


namespace PhaseLogCertificate

def scale : ℕ := 10 ^ 200 * 10 ^ 200 * 10 ^ 200 * 10 ^ 105
def fine : ℕ := scale * 1000000

private theorem mul_num_cast (x : ℕ) : ((x*1000000 : ℕ) : ℝ) = (x : ℝ)*1000000 := by
  push_cast
  norm_num

theorem fine_cast : (fine : ℝ) = (scale : ℝ)*1000000 := mul_num_cast scale

private theorem fine_pos : 0 < fine := by unfold fine scale; positivity

private def term (a b i : ℕ) : ℕ :=
  (2*fine*a^(2*i+1)) / (b^(2*i+1)*(2*i+1))

private def chunk (a b start : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => chunk a b start n + term a b (start+n)

private theorem chunk_add (a b s m n : ℕ) :
    chunk a b s (m+n) = chunk a b s m + chunk a b (s+m) n := by
  induction n with
  | zero => simp [chunk]
  | succ j ih =>
    rw [Nat.add_succ, chunk, chunk, ih]
    simp only [Nat.add_assoc]

private theorem term_bounds (a b i : ℕ) (hb : 0 < b) :
    ((term a b i : ℕ) : ℝ) ≤
      (fine : ℝ) * (2*((a : ℝ)/b)^(2*i+1)/(2*(i:ℝ)+1)) ∧
    (fine : ℝ) * (2*((a : ℝ)/b)^(2*i+1)/(2*(i:ℝ)+1)) ≤
      (term a b i : ℝ)+1 := by
  let u := 2*fine*a^(2*i+1)
  let v := b^(2*i+1)*(2*i+1)
  have hv : 0 < v := by unfold v; positivity
  have hvr : (0 : ℝ) < v := by exact_mod_cast hv
  have he : (u : ℝ)/(v : ℝ) =
      (fine : ℝ) * (2*((a : ℝ)/b)^(2*i+1)/(2*(i:ℝ)+1)) := by
    simp only [u, v, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, div_pow]
    simp only [div_eq_mul_inv, mul_inv_rev, inv_pow]
    ring
  rw [← he]
  change ((u/v : ℕ) : ℝ) ≤ (u : ℝ)/v ∧ (u : ℝ)/v ≤ ((u/v : ℕ) : ℝ)+1
  constructor
  · apply (le_div_iff₀ hvr).mpr
    exact_mod_cast Nat.div_mul_le_self u v
  · apply (div_le_iff₀ hvr).mpr
    exact_mod_cast (by simpa only [Nat.mul_comm] using (Nat.lt_mul_div_succ u hv).le : u ≤ (u/v+1)*v)

private theorem chunk_bounds (a b n : ℕ) (hb : 0 < b) :
    ((chunk a b 0 n : ℕ) : ℝ) ≤
      ∑ i ∈ range n, (fine : ℝ) * (2*((a : ℝ)/b)^(2*i+1)/(2*(i:ℝ)+1)) ∧
    (∑ i ∈ range n, (fine : ℝ) * (2*((a : ℝ)/b)^(2*i+1)/(2*(i:ℝ)+1))) ≤
      (chunk a b 0 n : ℝ)+n := by
  induction n with
  | zero => simp [chunk]
  | succ n ih =>
    rw [chunk, Nat.zero_add, sum_range_succ]
    push_cast
    obtain ⟨h₁, h₂⟩ := term_bounds a b n hb
    constructor <;> linarith only [ih.1, ih.2, h₁, h₂]

private theorem log_bounds (a b n : ℕ) (hab : a < b)
    (he : (fine : ℝ) * (2*((a : ℝ)/b)^(2*n+1)/(1-((a : ℝ)/b)^2)) ≤ 1) :
    ((chunk a b 0 n : ℕ) : ℝ) ≤
      (fine : ℝ) * Real.log ((1+(a : ℝ)/b)/(1-(a : ℝ)/b)) ∧
    (fine : ℝ) * Real.log ((1+(a : ℝ)/b)/(1-(a : ℝ)/b)) ≤
      ((chunk a b 0 n : ℕ) : ℝ)+n+1 := by
  let x := (a : ℝ)/b
  have hb : 0 < b := by omega
  have hx₀ : 0 ≤ x := by dsimp [x]; positivity
  have hx₁ : x < 1 := (div_lt_one (by exact_mod_cast hb)).mpr (by exact_mod_cast hab)
  have hf : 0 ≤ (fine : ℝ) := by positivity
  have h₁ := mul_le_mul_of_nonneg_left (Real.sum_range_le_log_div hx₀ hx₁ n) (show 0 ≤ (fine : ℝ)*2 by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (Real.log_div_le_sum_range_add hx₀ hx₁ n) (show 0 ≤ (fine : ℝ)*2 by positivity)
  have heq : ((fine : ℝ)*2) * (∑ i ∈ range n, x^(2*i+1)/(2*(i:ℝ)+1)) =
      ∑ i ∈ range n, (fine : ℝ)*(2*x^(2*i+1)/(2*(i:ℝ)+1)) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  rw [heq] at h₁
  rw [mul_add, heq] at h₂
  obtain ⟨hl, hu⟩ := chunk_bounds a b n hb
  change (fine : ℝ) * (2*x^(2*n+1)/(1-x^2)) ≤ 1 at he
  have herr : (fine : ℝ)*2*(x^(2*n+1)/(1-x^2)) ≤ 1 := by convert he using 1 <;> ring
  change _ ≤ (fine : ℝ)*Real.log ((1+x)/(1-x)) ∧
    (fine : ℝ)*Real.log ((1+x)/(1-x)) ≤ _
  constructor <;> linarith only [hl, hu, h₁, h₂, herr]

private def two0 : ℕ := 0x292134db4cd811a73592e340635a135e302ecf94c26a7df2cdf3e175f5265eaae38c0443f07a8375ea0c9fa2c1f7c01e30b107bb3c8b609ff2fd00036fd9a1751bbf34fc0029552cb3ba179d0be0f8ec0d7d4fc2fc06ddf23feae1fd47a3da74bb2692612e4bc9ad042afa0789535d683d55da91dd578ffea3f89a7f992648a08d1fa7d249413b22d943a39a1b3d6984abce92735d7c587e8217aea2a8ea835686b095e3d2983d0a87eb76a97eb8e60764b7dc2c51f2156d68d0994f834ddb46d60889b188e2b907f9cd625b041438b9a220c42e710814d8d6b9ef3923c90cb42e929564649883f17ec81d01c6d073d7a5b0818669f88b49abbec75dfafb282d7725b6a9708213ffd1b3128761707860b40e77a5e3083c58a514eb9d420ced289c995d4e6428b55
private theorem twoSpec0 : chunk 1 3 0 32 = two0 := by
  decide +kernel

private def two32 : ℕ := 0x4077db5b9e3cd0c3a7d8d9e6dbda95fa3745e5a76eecebd5b3320a15d237f32742b1c5e72f074e4fba78179eb33f7a3798f68cea63569cbfe05d0105f3f18b17c7b7929e14ef46c13700cdcc1b148a7f7cac68d2b9a13f50653c4be5c8ee843b87450d60578d102c83bd1229d2f7642c53346d013504b651e84217c369ae7a345853370628399cfffab00a99ce51cdb4e0bfbb74d4832810c01ebeb69c325b1c8b543ee734c38214ec026b29ba5a58db32c291a3b402ed60c677cc4bc57d7f6825fcd33a4f59ae3a85221f4a9ab2d1a38cc3b97e1c9ba68c0fc43e3485680d9e839e247654f3d1075677baa73f7f33a521fc96e3be505ec2ddcfcebf698c55812b9e7a17a19c9a06433d57a9784c82b2febd84310300b6a87583
private theorem twoSpec32 : chunk 1 3 32 32 = two32 := by
  decide +kernel

private def two64 : ℕ := 0xc03a0a36aec687a0beab27e8e930a2d053362b31c95b43078cedfb666fcacc7810d5eb3a10600b2a6d422784a2ecc3d81a96705b51fbf31f8ada460252e5942308f6743a21947ea40a3c7e24549b395d8a68ab95cc8a86c04122b0ca5327d2982a69f6387983c5a526af32837a23a75ee9ade85ab867e8d3eb45bb5858e2b3191b6d292e8905539b4f1d90494ed85b2e96337db36b884dca623853d6b707bbbf0f291dba10622786b9bd18745bf782577554c10a12bde024da3faf88b27574e4dcac630a050b465a96fdd2ac7397ff2b648aca8e35b5f59127ee1d3d5b8f1ed83f79ea304b0b6bbb6ced0bedb4fcdac98b68291dad325229a7cd71bb045a200c8a569c6a03d7446bdc5c259b76
private theorem twoSpec64 : chunk 1 3 64 32 = two64 := by
  decide +kernel

private def two96 : ℕ := 0x2f768e4300bc28d8558c590237f319e1a392dd4603a777100187d8319b3806d4096c2644177018789ee87ee49c75fa61fbc629864adfec10cb4b93827750aaa3b3a758973386ae85cb0ef32f0c5bee9efbc4abf008029ef9626a4f00dd49741f4058de66ee94d6fcdf61170b607e672d4f1e42fbde743eacd33260b0a60e3d92b71eaecb7ea1390e6b9d1ee1640ae3a89264e6c164d2d7525bb0b5730ad75bb93ab1c92924ef22e2f9e4976434b0a27cfcd661ca1434f35cde3844c6c7892bdae4de0d87014d8e488599a8af9ee2a0a3c98b8510190a88df2bb6f3cb6dfb7f31940e3394beef2f245c54d5c027d4348ae2442aba44b493fdbe44dc3f55aeaf57b
private theorem twoSpec96 : chunk 1 3 96 32 = two96 := by
  decide +kernel

private def two128 : ℕ := 0xd29be1800460b30288ed521322bc4eadfcb8c59b39cc1c31f23b8059ac1e313305601eec298f8a990f6bde597bee00ba256f44b46fbe38d4b6f5eeb953f3e0087511b72c2c0da49c69515ccf829c5343ee34290240e094ec12116236be1eedd261ef38684623dcdcf69af8f134ff536d666c954ac4bd54f7b65eb15f8d6dc826efa34d6d1bf213cea00d656aa7c37e266c6677ed764d7f0c827aabd5dcdd7f297d0ae0ce1f5a95d985d9bed4603f187280a99edd1c74c89c861114a2d4228e2853fe5700cd93f6e908762b64c8cf72b9e2660a2e16ecc5c611dc8b75beb22d607473ead54749b46366aa5e968ed2736dc82b2d8
private theorem twoSpec128 : chunk 1 3 128 32 = two128 := by
  decide +kernel

private def two160 : ℕ := 0x3e4336db4ff8ee19839e9aad3d21c46dda0a7fc95a4e07b94d866d857f5296d92bdb5f5baca569e74b23605102bafa9a72d21074a36248875e917c8eb1a63cd277d9e0c3164cf12accb36629fab63be7ee6bed026b949d2eb591c5cc425deb9c7d23a3956b02492fdd2bd798bc273b188c2d146c16609648c3bfc5bd95db4fd7238cab7ca5d0247d5b3ae5248da13e98af13b46a8ee811059f10b81b5a6153a7e36bfbbf7df1bf4ae0902fe217cffe964b1cabfe508c173f8281d07d617c2d3710526ab436bd5947daf458c66061cffc3b1b52c44bb7420bb9729bf5a536ad5938bec69dfd0431
private theorem twoSpec160 : chunk 1 3 160 32 = two160 := by
  decide +kernel

private def two192 : ℕ := 0x132ae2c2a1b203df82484e17ff5e97625876bd4ce2999014ac500376fc1a49c04a10a0721e4c7a30a00eb78868a81224b9962717fa32c14fc26294d3405848e3fce03adcabfd3da08a867515008bc4fa8e935c49e0428cb079642b6befc93980777fbbca663f2614b83c3c75ce3c57a68572ede9246dfea9914a3dbeac2ad8aed62500c4a61338743ba902a76ff0e87b5338c8136bea2dc6e7b621f338dea3d0a5287854defaab27209b973ec30da6df408f4dd17f1961ea5b96c4ead0da3e650b1b372a149cf71051e1c9c58a706ba91a099e9e79862897107d4
private theorem twoSpec192 : chunk 1 3 192 32 = two192 := by
  decide +kernel

private def two224 : ℕ := 0x61175170357343f37c268ce4bfd2a9e78c928ecdf18803eb608231a678566d41a23c19251d5346f8e1ac14e97fe342969e4ba0b0299ec29c73b090caa98312a4178e5901b82aaa909e96fd32efa0c467d65291346965d620f29a743d5a39df56c0182f8214c792853b3ae9a608605f50d38504d81cf20a96873fc061b317112dc82f5216be57d34b25036e1fae0d93d61c3adc12d89fd85f2e0f6f31101efec4aaaa3a1e0911696d36dbb68f51ab032440708c49322b08ebffabd4a9d49920c661d0c28c087ec799adfae2f44e1
private theorem twoSpec224 : chunk 1 3 224 32 = two224 := by
  decide +kernel

private def two256 : ℕ := 0x1f5fe2597b84ee3c17639ce8c495d05f1645b717cdc1a6efe13157aa046f4df0b355ffc5f837d5f7ca1b991b7e167f1874c65eae3f6ed39402a450bcf6c9394c0dfacb510cd2a408c6786fe8749746c243452233a6c99bc39f71fc5ca6fc265d9a73e18fa3c6b196a2c79fae20f2bbdc1a0dc8f03b553c427e31501d909ddb20e42adc5b9d217ca242895ad755eb43ede01d73633c1ec54037755dd61736e7163a78315e0acaf89cbba7e04176887d09d0d9e5209e0b1e3c49d6f8fef65a79429e
private theorem twoSpec256 : chunk 1 3 256 32 = two256 := by
  decide +kernel

private def two288 : ℕ := 0xa4c7649331509b4732ee2acbe7f19bf813f87ca00476a4ed326642e71caf8424eb5ecf1ce7506184194c99c3f82d3f7d7fa80b8cc53388f7941716544dee6151e454e7e523bbae08e6494f76963e1a6bd8c3cc2da76c817c44131c379c54e98dc546fb2251d1250132e1e5a826cd126b573110ece4a1705331c93cf06a593cdd05a647ad8c1af2d424ee95c6c4f12af22c9205acf88426db78058be736cecb309ced5d19114dcb63009344d83a052e387d387ae4
private theorem twoSpec288 : chunk 1 3 288 32 = two288 := by
  decide +kernel

private def two320 : ℕ := 0x36c30155e7a2940b9d7fb8c28e6742f60c2b38a4726d06e1d576a7ee9cd5dfb7f0cef9d891ad88a1b6f9f5d54d1c80cc1548d680a6614a1d88606f115d5e374812fe2612143b62a51e3b48aed9d605ae1713d657b7624d1dd177c6fea21ab875bf54fff74aaff6ef868c7aac658a98d6717b81a3c2c9322a76e8ef15e6ae36f4d98bcd545ab6b3456c1dbe7de490f505e2bec084eb53d6e247cc345e253f25808d494371a62cf6a
private theorem twoSpec320 : chunk 1 3 320 32 = two320 := by
  decide +kernel

private def two352 : ℕ := 0x1261e0b5833d2ffda6c628ea7de4c6f80ade8fb1772e3aa088b95c9214735a8b76e0c08d442ff6a8d02ffbfab0a1cffb9b672caac379ba8321ef1be44d2e8092d4481495a02f5b0929e91cb07852fd7aa7c2e3c54c07c63b25483d9dba2b4daad8b0c1802bc22f6a2c67a3367b685720823e53b901e1ba3a458bd02a87ba0a83cb8671e3311bd6743f71201c1b5e5f5532874900dbf9123a62f15e
private theorem twoSpec352 : chunk 1 3 352 32 = two352 := by
  decide +kernel

private def two384 : ℕ := 0x638c753fe01be49204d9da26fae44e28cc0e97efdeee1241e9d1cdbaabcfe787cbeebb1b21b6a08fee37e7263bb7704156ca67fa4be07255f7f6b85b59ab9aa9268b6b544723b5760d39a6f0792f17f78b8caa9cffb032a4564db757abe4963791ac5f201463e6b9945284734c0d255acc5cd4adee41ecd9cb9049a72fd2b6b216357a7379ac62b990ff65c59f86
private theorem twoSpec384 : chunk 1 3 384 32 = two384 := by
  decide +kernel

private def two416 : ℕ := 0x21edbd3fef3c117242a8b0433d033c4bdccc014eec01165887c3e30e567fda3f93929dc8f9923c19c0935ba726a74e84d02187e6cc2842134048feba7f3f808895177fbfa444ae3a71332db8d004c451aa545826b1759deab089ec7567b197e501a87f876691cb32a8b6935d4a427198ea66ffaeac130a5ef68e9f403a9ea76318f
private theorem twoSpec416 : chunk 1 3 416 32 = two416 := by
  decide +kernel

private def two448 : ℕ := 0xba1e2731efb01775395633893cc933a036d7a1c785ca1a8f5a2a71b6eabe6057ea62aac16be0d5cdd9732867f13fc7679760ea85964c7616138a1978f40dfd3fe14632e1875298761bb4967c3bcaed6fb8ed9d2ed043b13da64be474d8199284bb6fc20deb312f492929a9898d38a5fde719d24e9
private theorem twoSpec448 : chunk 1 3 448 32 = two448 := by
  decide +kernel

private def two480 : ℕ := 0x4022e7992b2fffdaf247f4d8f44e858433df11942faa2948ebb7afaf556457e42666992a920f90eccd33b93a12697c14b395bf2d25f89d9df7c547cbb200957788af42b0122f1ee1bdf7ec39dff7154f518b14714f3a7adc5f26f4c3a6e905b0838ea5018b97ed62
private theorem twoSpec480 : chunk 1 3 480 32 = two480 := by
  decide +kernel

private def two512 : ℕ := 0x163329508d2280ce9110db39c27a32e8c37fcba16fb06526a5a80b3cdd638a8d1ce7394a6564f68eaea1451999c6bc29453de2a309907464f558129db17bd3d3a49c8a0f00a55fed81ab73f3541c0a9f859cfef97161e98e109fb2f
private theorem twoSpec512 : chunk 1 3 512 32 = two512 := by
  decide +kernel

private def two544 : ℕ := 0x7b6d67b7ffc460dc4ad36efbb903bb7833e5f78a4c8544018094326cd50a9e7627bb351a537129402975c91008e829077483b6183bbb3e99b12f542d319aa343d13d1ccc878be5088eca973e8a9e6
private theorem twoSpec544 : chunk 1 3 544 32 = two544 := by
  decide +kernel

private def two576 : ℕ := 0x2b09cc083fb722e9c8bdc914f5426381e5854ac289c392cfe36bec03c88442051c5c2fdef14313fdff6339ac52eae474043e4327de104806d15f9bf0efb7cd6f717d
private theorem twoSpec576 : chunk 1 3 576 32 = two576 := by
  decide +kernel

private def two608 : ℕ := 0xf0db2b8852b0c13b945c3468fe2d0ba064f5c66266c9b58840908dbae9c1556e989bfa1b0fd3c9d3eb26145df300c937ac396fa828
private theorem twoSpec608 : chunk 1 3 608 32 = two608 := by
  decide +kernel

private def two640 : ℕ := 0x547a5481ed3345e42d8838dc62e971f1e94857d6b559183703925ca4f99fedd7007bf6fc53ee7c2fb
private theorem twoSpec640 : chunk 1 3 640 32 = two640 := by
  decide +kernel

private def two672 : ℕ := 0x1db4309faca6d14f09ac23f61c0938e4ce411b613953b75b7f4a0df7
private theorem twoSpec672 : chunk 1 3 672 32 = two672 := by
  decide +kernel

private def two704 : ℕ := 0xa77d45af6177a6b25176b7b6e885e4
private theorem twoSpec704 : chunk 1 3 704 32 = two704 := by
  decide +kernel

private def two736 : ℕ := 0x3b259
private theorem twoSpec736 : chunk 1 3 736 14 = two736 := by
  decide +kernel

private def twoTotal : ℕ := 0x292134db4cd811a73592e340635e1adbe5e8b361cea4fb806c61ab22f56d3df5a67cfefd605445590c250b561347e025cfad7337c6f33241b0edae0ea26b33f89990c4f0d85ecdb1ce8322535a9c69a72b700734fcfc1cdf127ffb4051f50c177b51bbf6bda9b38e20efa6384391164e75b3c0e13225ad58108774a7598a1bcad840b2418b4a59f53137bd079b9a7301c10c83872c4e4b1b2696e73fccdfeec2d01ca4dd706ddc8e829a1c985e0f9ead4fb0c847609d8efce48dc518f8caa4d15364214e3e0ef175fade0c44a97e8a158a459f8ce7a91bd58f5af5554cce331f567bb88041df5530a0aed88d1535783d932f51d6684486e7a125811fb4d713bdd961435fcb539f5d0ee1a61a11574a45761c15d96be835529e9991f5e379fc29847066750f3bf1a
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem twoTotalSpec : chunk 1 3 0 750 = twoTotal := by
  rw [show 750 = 32+718 by decide, chunk_add, twoSpec0]
  change two0 + chunk 1 3 32 718 = twoTotal
  rw [show 718 = 32+686 by decide, chunk_add, twoSpec32]
  change two0 + two32 + chunk 1 3 64 686 = twoTotal
  rw [show 686 = 32+654 by decide, chunk_add, twoSpec64]
  change two0 + two32 + two64 + chunk 1 3 96 654 = twoTotal
  rw [show 654 = 32+622 by decide, chunk_add, twoSpec96]
  change two0 + two32 + two64 + two96 + chunk 1 3 128 622 = twoTotal
  rw [show 622 = 32+590 by decide, chunk_add, twoSpec128]
  change two0 + two32 + two64 + two96 + two128 + chunk 1 3 160 590 = twoTotal
  rw [show 590 = 32+558 by decide, chunk_add, twoSpec160]
  change two0 + two32 + two64 + two96 + two128 + two160 + chunk 1 3 192 558 = twoTotal
  rw [show 558 = 32+526 by decide, chunk_add, twoSpec192]
  change two0 + two32 + two64 + two96 + two128 + two160 + two192 + chunk 1 3 224 526 = twoTotal
  rw [show 526 = 32+494 by decide, chunk_add, twoSpec224]
  change two0 + two32 + two64 + two96 + two128 + two160 + two192 + two224 + chunk 1 3 256 494 = twoTotal
  rw [show 494 = 32+462 by decide, chunk_add, twoSpec256]
  change two0 + two32 + two64 + two96 + two128 + two160 + two192 + two224 + two256 + chunk 1 3 288 462 = twoTotal
  rw [show 462 = 32+430 by decide, chunk_add, twoSpec288]
  change two0 + two32 + two64 + two96 + two128 + two160 + two192 + two224 + two256 + two288 + chunk 1 3 320 430 = twoTotal
  rw [show 430 = 32+398 by decide, chunk_add, twoSpec320]
  change two0 + two32 + two64 + two96 + two128 + two160 + two192 + two224 + two256 + two288 + two320 + chunk 1 3 352 398 = twoTotal
  rw [show 398 = 32+366 by decide, chunk_add, twoSpec352]
  change two0 + two32 + two64 + two96 + two128 + two160 + two192 + two224 + two256 + two288 + two320 + two352 + chunk 1 3 384 366 = twoTotal
  rw [show 366 = 32+334 by decide, chunk_add, twoSpec384]
  change two0 + two32 + two64 + two96 + two128 + two160 + two192 + two224 + two256 + two288 + two320 + two352 + two384 + chunk 1 3 416 334 = twoTotal
  rw [show 334 = 32+302 by decide, chunk_add, twoSpec416]
  change two0 + two32 + two64 + two96 + two128 + two160 + two192 + two224 + two256 + two288 + two320 + two352 + two384 + two416 + chunk 1 3 448 302 = twoTotal
  rw [show 302 = 32+270 by decide, chunk_add, twoSpec448]
  change two0 + two32 + two64 + two96 + two128 + two160 + two192 + two224 + two256 + two288 + two320 + two352 + two384 + two416 + two448 + chunk 1 3 480 270 = twoTotal
  rw [show 270 = 32+238 by decide, chunk_add, twoSpec480]
  change two0 + two32 + two64 + two96 + two128 + two160 + two192 + two224 + two256 + two288 + two320 + two352 + two384 + two416 + two448 + two480 + chunk 1 3 512 238 = twoTotal
  rw [show 238 = 32+206 by decide, chunk_add, twoSpec512]
  change two0 + two32 + two64 + two96 + two128 + two160 + two192 + two224 + two256 + two288 + two320 + two352 + two384 + two416 + two448 + two480 + two512 + chunk 1 3 544 206 = twoTotal
  rw [show 206 = 32+174 by decide, chunk_add, twoSpec544]
  change two0 + two32 + two64 + two96 + two128 + two160 + two192 + two224 + two256 + two288 + two320 + two352 + two384 + two416 + two448 + two480 + two512 + two544 + chunk 1 3 576 174 = twoTotal
  rw [show 174 = 32+142 by decide, chunk_add, twoSpec576]
  change two0 + two32 + two64 + two96 + two128 + two160 + two192 + two224 + two256 + two288 + two320 + two352 + two384 + two416 + two448 + two480 + two512 + two544 + two576 + chunk 1 3 608 142 = twoTotal
  rw [show 142 = 32+110 by decide, chunk_add, twoSpec608]
  change two0 + two32 + two64 + two96 + two128 + two160 + two192 + two224 + two256 + two288 + two320 + two352 + two384 + two416 + two448 + two480 + two512 + two544 + two576 + two608 + chunk 1 3 640 110 = twoTotal
  rw [show 110 = 32+78 by decide, chunk_add, twoSpec640]
  change two0 + two32 + two64 + two96 + two128 + two160 + two192 + two224 + two256 + two288 + two320 + two352 + two384 + two416 + two448 + two480 + two512 + two544 + two576 + two608 + two640 + chunk 1 3 672 78 = twoTotal
  rw [show 78 = 32+46 by decide, chunk_add, twoSpec672]
  change two0 + two32 + two64 + two96 + two128 + two160 + two192 + two224 + two256 + two288 + two320 + two352 + two384 + two416 + two448 + two480 + two512 + two544 + two576 + two608 + two640 + two672 + chunk 1 3 704 46 = twoTotal
  rw [show 46 = 32+14 by decide, chunk_add, twoSpec704]
  change two0 + two32 + two64 + two96 + two128 + two160 + two192 + two224 + two256 + two288 + two320 + two352 + two384 + two416 + two448 + two480 + two512 + two544 + two576 + two608 + two640 + two672 + two704 + chunk 1 3 736 14 = twoTotal
  rw [twoSpec736]
  decide +kernel

private def ratio0 : ℕ := 0x117e912217f080c918a7f12865e3a5b3785afdf2002a896d62efead666692206122aa625680ba0c5ad6563e1f40dbeca2299d7975a773212fbe35882c3846925f406d0410ccc53e0733bffbf29f9d68ff65dc5caaa05d5d6a65698234142ca50152705a6e02da343571b3f01ff6da0b714bc6919a1af395fae8d29e79df5d6573db81462252d802bf70859d51a12638fae93229f30aed03dd58a58eab2f4828bec7e19e1dde42516f04eded199bbfcb4e1e80782d1ccf22dcdeabb00f5b68735b5db540d39b60a8a0e05af8647aed739485e06371b0bb49eef1c1147c2da41c2a4b8736b6a323832c0f12b44dba38f532af0324e56fb77f9250db7edf220e664611c080442758ddd0f51199eb15c4dbc119bb206413374cf994c1d0df70d333350820f54070d5d4
private theorem ratioSpec0 : chunk 2809 19193 0 32 = ratio0 := by
  decide +kernel

private def ratio32 : ℕ := 0x19cd75d298842b9f35fa58ab16c395260db3892eba116247eb26c301a927927b39d5f59c51acad9f7e32314def9b81078afd2141d4fac7c94f1c5a30e65c3e120d7275da76063aa5924c848236ca0f212730a9ca0a1354c25ae9e5358d48c9b499a94f5415606f75ced5f58a02056dda72e9ad39e2ad2486c1bf35cf62f1d7dab1b0f4a046d6f75cbf78ff9d5147d445545ed5468d7168c94f8b5ec236809a9ac53a5d885dfa62bee2f70b79bc17ce8a1fbcb3747501bbeff8dabae413e315b0e5fffb61466db2330c17b7d3138336d9db80b1a1d27433974c14919899f1befccc61eedebd7c147cdb09dd0828941440b81e062dd69f0702d4d14028e998f4e7f95f610d784e68775bddb2bffe5dfd5af
private theorem ratioSpec32 : chunk 2809 19193 32 32 = ratio32 := by
  decide +kernel

private def ratio64 : ℕ := 0x4cdbcd5347fba3ceb4b5e36d541f8946739463b2a07963a86003f97127b738ab9ee4b34de2085cf5f4b608a76e8a62d270d4c7b091c17a34b855b887237121604de3bb5a735ceadd7bf15c723500139973f550c2a3d27c3519bf55c36c5fd37f74e1090bd9b56dfc960c6319a2cad45148273a22d5bbdaf776367f34e3b095d51bc6405cf66d84661e03320bf73239a488b67352075eda0179315ac0bf65ee820ef8331402cb24df607d42d295b1348a098046f1a04feab5c1d380794f20e5bb380869bc084a42371d797148b49562ba722952274940212e79cf8dfc9599994f79ed47b38439cb9ec59194b2c2dcae6e20b2f0a34e9173a0ce9a
private theorem ratioSpec64 : chunk 2809 19193 64 32 = ratio64 := by
  decide +kernel

private def ratio96 : ℕ := 0x12fa065e8a4697e8965c7d4902cc379275f039e1f764045e97c3f50422ca8eaaf11ff042e4569704234737e26e817135c1771d573b3171b0862548e2d5dc26f9bf221e55d6bfe9621fd07643d8defca9a7fd2c1ae97e678c64a0949a62e3c9b7d46523fbbc01f98f3c320483235485d1a59bfe9bc1690d30b0caa3f8f5ee829e63e4a8e97b5cd384e27799431fda8bf06e0ec9a656ab031e8b036e928e0ab3bb8823b8430d0001114d14c0f8485d6c7f3c92e91b4512d5c5c7f8e2c251e405afa7b980ebb0a3a38d3bc2910a2e5a41bb980c03b9baf1e7f7b4f4274b17559fa2f9f12987
private theorem ratioSpec96 : chunk 2809 19193 96 32 = ratio96 := by
  decide +kernel

private def ratio128 : ℕ := 0x5439510a20cb0c926572e01db1b1e630b5a66906c2bdeab70607bd12f5a21d2fb9050bbdce80f8c0196afea451180adc961af99993ffb6acad1d68b7b0a319f985cf6cbe31534830014ed736960d8e21e36f79c49e73db3441c0f163414af688dd2b9183ea253c7e386d719636af79ab65035719c3c4769973177ea2c5febdd0364369f81985b2c30906fdfd439de3fd96e4bf61c6238fdb8551bbd9169437683334e014a21b5e51c8a9cabe781229201c45e6ff2f8ca51aeaa3547de796dae599decd78c6931783869e6f10b62
private theorem ratioSpec128 : chunk 2809 19193 128 32 = ratio128 := by
  decide +kernel

private def ratio160 : ℕ := 0x18e83f7c3e6c83a4063ab785592a0386727bec38378efd86cf45f1dab6d2fdd7838c80fa3785e5f1f370049d281ad67d49155454b12af91e6023ce3a314f76e713f07ed13477f4f78539df83070c27a4ee11cc760387b485701aebf7f87556fce8878f63bd2c565d78fca4fa7cb07093b8ba3392c11bd60ff9b9725b7d3c96769e710523094c84559d9312def704107d9384639d64ab7c575e19a8023900631809923ab390180cb130ed6c3fc163ddd7a2fcb493df75821
private theorem ratioSpec160 : chunk 2809 19193 160 32 = ratio160 := by
  decide +kernel

private def ratio192 : ℕ := 0x7aba93b1423bf96d6f10b6b3f9684ae5da3fc110cd5aee505b844d1c0e2b608f3b64daca8f4d8a465d948f6297b51b3d7e9e772dc8a6ecc4a0e5729d854d78087d12007d633fdee54ce0959d3b785db435bc59a03405880f1c65a3fc1c55913531904f697bb1282d49ab70b01c80a453d00bf4dd85ea09b5c768db1b61faa815cb89bba56941462a9a57d647355cb484dece2c51a9a3e3150096f9853edb77b5bb
private theorem ratioSpec192 : chunk 2809 19193 192 32 = ratio192 := by
  decide +kernel

private def ratio224 : ℕ := 0x26debc2b9e7a9ababa9853e66e4c489293419dd9e5cb5e4bbe291e280e3fb888edf7a56f1e8fd96959e312926ad6a245db4bfe2b5133ae8b6da65a084f682b7ff20e82681f3400125efbfd8dd21db02a84ecf255e3493045b01206ea2fb5a5433dd3653055158591897c1cfd445ecb7ce641ac0065ce240fd5b6e2b6f71b5c4955a6ad5f9b8aff5eb61053
private theorem ratioSpec224 : chunk 2809 19193 224 32 = ratio224 := by
  decide +kernel

private def ratio256 : ℕ := 0xc90e4b605a55375757c88ef44a251c770970902ba4f5df28beac48dc2037a3ecda43cb9cf1b2b0cf783e7c5a9c95f5ff1fd54a97e320c2cc30a69136d4c1487a21e271ca7a5c466675e0c0497b7a4bec07f088c0698c063e9fd44017ce4be2bb876142afd92f4fa045a415ae95b63efee7e2294d4
private theorem ratioSpec256 : chunk 2809 19193 256 32 = ratio256 := by
  decide +kernel

private def ratio288 : ℕ := 0x42067263f8cca209e959cf4ddda58ce5b8f3051fdba288a435f339ce8903526bd198b00219d6272016ed0c7d63879802d70150c1f341fad025fe544009c4c45a196ac30b9cc067e9025ff29bf3ec74971cefea8bad84a85fc6708d398b6d9
private theorem ratioSpec288 : chunk 2809 19193 288 32 = ratio288 := by
  decide +kernel

private def ratio320 : ℕ := 0x15f3c3133848c7e36bf4e5da461c0591e9522082ffbe862d09ec3fb3dc656c498326546e12ae8c53648bd73499ae13344e8398f4f19dc9145fa6d0f88595fe5611d4dc6f6b699f72e
private theorem ratioSpec320 : chunk 2809 19193 320 32 = ratio320 := by
  decide +kernel

private def ratio352 : ℕ := 0x75f4833d5e26d951e9bff215159ea71ffce3a453316089f24e3d6bce9a769da2c7c344b172b7c1b5c52bff9eb564323dddad
private theorem ratioSpec352 : chunk 2809 19193 352 32 = ratio352 := by
  decide +kernel

private def ratio384 : ℕ := 0x27f122d13eb11a8e49238ecb8a3ce1ccd2f341391b76a268e4c79fd6
private theorem ratioSpec384 : chunk 2809 19193 384 32 = ratio384 := by
  decide +kernel

private def ratio416 : ℕ := 0xd9e9470fdc2
private theorem ratioSpec416 : chunk 2809 19193 416 14 = ratio416 := by
  decide +kernel

private def ratioTotal : ℕ := 0x117e912217f080c918a7f12865e3a5b3785afdf2002a89873065bd6eea94c13c0c83513c2ba0c6d360ee929c0574d4721e9158fabef4f8ab08ae36cd049941ea616225c81273c193abd93b91154362ba7459905e34a6d1641983f56241edee3c15eff4173fa4ffa63bd16606c64182329fff2d55ab41fbc8f5815990ff38ebafe8d650cb1642323c2c488bf06c390567d21ac5a1a70ec19d597a35e75f35a4b0c5e66ea0059615afa5691883d8835fac7ed62e673446574b78e975a6f5d6db88d9aebf7582b3862b532f132d1479231bb11d2dc937320f95a0b8233dc606573d81d4cb2845b85eb85a818b5f38f755e9d82520ef7e29b4cea32cb335623a6854c29eec42a8ab3407c5bed57e50717481d6a015edc973bb78ad247f48ee54795b6dcd274a6c48b55
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem ratioTotalSpec : chunk 2809 19193 0 430 = ratioTotal := by
  rw [show 430 = 32+398 by decide, chunk_add, ratioSpec0]
  change ratio0 + chunk 2809 19193 32 398 = ratioTotal
  rw [show 398 = 32+366 by decide, chunk_add, ratioSpec32]
  change ratio0 + ratio32 + chunk 2809 19193 64 366 = ratioTotal
  rw [show 366 = 32+334 by decide, chunk_add, ratioSpec64]
  change ratio0 + ratio32 + ratio64 + chunk 2809 19193 96 334 = ratioTotal
  rw [show 334 = 32+302 by decide, chunk_add, ratioSpec96]
  change ratio0 + ratio32 + ratio64 + ratio96 + chunk 2809 19193 128 302 = ratioTotal
  rw [show 302 = 32+270 by decide, chunk_add, ratioSpec128]
  change ratio0 + ratio32 + ratio64 + ratio96 + ratio128 + chunk 2809 19193 160 270 = ratioTotal
  rw [show 270 = 32+238 by decide, chunk_add, ratioSpec160]
  change ratio0 + ratio32 + ratio64 + ratio96 + ratio128 + ratio160 + chunk 2809 19193 192 238 = ratioTotal
  rw [show 238 = 32+206 by decide, chunk_add, ratioSpec192]
  change ratio0 + ratio32 + ratio64 + ratio96 + ratio128 + ratio160 + ratio192 + chunk 2809 19193 224 206 = ratioTotal
  rw [show 206 = 32+174 by decide, chunk_add, ratioSpec224]
  change ratio0 + ratio32 + ratio64 + ratio96 + ratio128 + ratio160 + ratio192 + ratio224 + chunk 2809 19193 256 174 = ratioTotal
  rw [show 174 = 32+142 by decide, chunk_add, ratioSpec256]
  change ratio0 + ratio32 + ratio64 + ratio96 + ratio128 + ratio160 + ratio192 + ratio224 + ratio256 + chunk 2809 19193 288 142 = ratioTotal
  rw [show 142 = 32+110 by decide, chunk_add, ratioSpec288]
  change ratio0 + ratio32 + ratio64 + ratio96 + ratio128 + ratio160 + ratio192 + ratio224 + ratio256 + ratio288 + chunk 2809 19193 320 110 = ratioTotal
  rw [show 110 = 32+78 by decide, chunk_add, ratioSpec320]
  change ratio0 + ratio32 + ratio64 + ratio96 + ratio128 + ratio160 + ratio192 + ratio224 + ratio256 + ratio288 + ratio320 + chunk 2809 19193 352 78 = ratioTotal
  rw [show 78 = 32+46 by decide, chunk_add, ratioSpec352]
  change ratio0 + ratio32 + ratio64 + ratio96 + ratio128 + ratio160 + ratio192 + ratio224 + ratio256 + ratio288 + ratio320 + ratio352 + chunk 2809 19193 384 46 = ratioTotal
  rw [show 46 = 32+14 by decide, chunk_add, ratioSpec384]
  change ratio0 + ratio32 + ratio64 + ratio96 + ratio128 + ratio160 + ratio192 + ratio224 + ratio256 + ratio288 + ratio320 + ratio352 + ratio384 + chunk 2809 19193 416 14 = ratioTotal
  rw [ratioSpec416]
  decide +kernel

def logLo : ℕ := 0x217e0323d8395d9c2153e89d7c96555c789a7e9e15c8bde4c9964ebf08411ed5aba593f8a3ae68d32750f5cd5e5811d7102f1a98eed6290aaffc392de672f67c42ec616422fd4a3ae839fd2e2482811c323d6efdec67196f322f65e2addc8b7b8b00c990f5572c7860037c61b5d988aefd8dc09635b5543111ab379e2adf973882eeb17ed60e7a4e1e1b6352a382868b6b5817b8cf6751bb7e140648d7768f69f509e3da4538b3330dc147221c9f5f07c3c7ceb3525f74beeb259d42267582f2800c9a693edbe54ea1e146007e3fb54bf381e2e51603017f46fda222a907a2547adb1542da9b92d1269095d077c3e6d2309e65f0b8e6d1db6921b7ec547f07d48bdd99524f2c5ce3e643f7fc6762a4d71d1c4d67e9def3c8a11c1eebac71daf59286d662ef8

private theorem small_tail (a b n : ℕ) (hab : a < b) (hn : 0 < n)
    (h : 2*fine*a^(2*n+1) ≤ b^(2*n-1)*(b^2-a^2)) :
    (fine : ℝ) * (2*((a : ℝ)/b)^(2*n+1)/(1-((a : ℝ)/b)^2)) ≤ 1 := by
  have hb : 0 < b := by omega
  have hbR : 0 < (b : ℝ) := by exact_mod_cast hb
  have hs : a^2 ≤ b^2 := Nat.pow_le_pow_left hab.le _
  have haR : (a : ℝ) < b := by exact_mod_cast hab
  have hR : (2 : ℝ) * fine * (a : ℝ)^(2*n+1) ≤
      (b : ℝ)^(2*n-1)*((b : ℝ)^2-(a : ℝ)^2) := by
    exact_mod_cast h
  rw [show 2*n+1 = (2*n-1)+2 by omega, pow_add, div_pow]
  have hp : 0 < 1-((a : ℝ)/b)^2 := by
    have h₁ : (a : ℝ)/b < 1 := (div_lt_one hbR).mpr haR
    have h₀ : 0 ≤ (a : ℝ)/b := by positivity
    nlinarith only [h₁, h₀, mul_pos (show 0 < 1-(a : ℝ)/b by linarith)
      (show 0 < 1+(a : ℝ)/b by linarith)]
  rw [← mul_div_assoc]
  apply (div_le_iff₀ hp).2
  have hbp : (b : ℝ)^(2*n-1) ≠ 0 := by positivity
  field_simp [hbR.ne', hbp]
  rw [show (a : ℝ)^(2*n+1) = (a : ℝ)^(2*n-1)*(a : ℝ)^2 by
    rw [← pow_add]; congr 1; omega] at hR
  nlinarith only [hR]

private theorem residue_two : 2*fine*1^(2*750+1) ≤ 3^(2*750-1)*(3^2-1^2) := by
  decide +kernel

private theorem residue_ratio : 2*fine*2809^(2*430+1) ≤ 19193^(2*430-1)*(19193^2-2809^2) := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem log_anchor :
    (logLo : ℝ) ≤ (scale : ℝ)*Real.log (11001/2) ∧
      (scale : ℝ)*Real.log (11001/2) ≤ ((logLo+1 : ℕ) : ℝ) := by
  obtain ⟨h₂l, h₂u⟩ := log_bounds 1 3 750 (by decide)
    (small_tail 1 3 750 (by decide) (by decide) residue_two)
  obtain ⟨hfl, hfu⟩ := log_bounds 2809 19193 430 (by decide)
    (small_tail 2809 19193 430 (by decide) (by decide) residue_ratio)
  rw [twoTotalSpec] at h₂l h₂u
  rw [ratioTotalSpec] at hfl hfu
  norm_num only [Nat.cast_ofNat] at h₂l h₂u hfl hfu
  have el : Real.log (11001/2) = 12*Real.log 2 + Real.log (11001/8192) := by
    rw [show (11001/2 : ℝ) = (2:ℝ)^12*(11001/8192) by norm_num, Real.log_mul (by positivity) (by norm_num), Real.log_pow]
    norm_num
  have hl : 1000000*logLo ≤ 12*twoTotal+ratioTotal := by decide +kernel
  have hu : 12*(twoTotal+751)+(ratioTotal+431) ≤ 1000000*(logLo+1) := by decide +kernel
  have hrl : (1000000 : ℝ)*logLo ≤ 12*twoTotal+ratioTotal := by exact_mod_cast hl
  have hru : (12 : ℝ)*((twoTotal:ℝ)+751)+((ratioTotal:ℝ)+431) ≤
      (1000000 : ℝ)*((logLo:ℝ)+1) := by exact_mod_cast hu

  rw [fine_cast] at h₂l h₂u hfl hfu
  rw [el]
  push_cast
  constructor <;> linarith only [h₂l, h₂u, hfl, hfu, hrl, hru]

end PhaseLogCertificate

theorem OMA.solution : OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R3_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := PhaseLogCertificate.log_anchor
