import OMAReductions.R_oeis_a230037_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-! Take x = 1. It remains to split n-1 as y+z with y ≤ z,
where each of 6y and 6z is the midpoint of a twin prime pair. -/

private def smallCheck (p : ℕ) : Bool :=
  decide (2 ≤ p ∧ p < 168^2) && (List.range' 2 166).all (fun i => p == i || p % i != 0)

private theorem smallCheck_sound {p : ℕ} (h : smallCheck p) : p.Prime := by
  unfold smallCheck at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨hp, hb⟩ := of_decide_eq_true h1
  refine Nat.prime_def_le_sqrt.mpr ⟨hp, ?_⟩
  intro i hi hs hd
  have hlt : Nat.sqrt p < 168 := Nat.sqrt_lt.mpr hb
  have hm : i ∈ List.range' 2 166 := by rw [List.mem_range'_1]; omega
  have hn := List.all_eq_true.mp h2 i hm
  have hne : p ≠ i := (hs.trans_lt (Nat.sqrt_lt_self (by omega))).ne'
  simp [hne, Nat.mod_eq_zero_of_dvd hd] at hn


private def twins (t : ℕ) : Bool := smallCheck (6*t-1) && smallCheck (6*t+1)

private lemma twin_primes {t : ℕ} (h : twins t) :
    (6*t-1).Prime ∧ (6*t+1).Prime := by
  rw [twins, Bool.and_eq_true] at h
  exact ⟨smallCheck_sound h.1, smallCheck_sound h.2⟩

-- Each twelve-bit slot holds y for one input, starting at the low end.
private def table : ℕ := 0x1101702001701e00c01200a01201100701700517500300200100712a00502000300200100200102100702100504800300200101201101702001701e00c01200a01201100701700502100300200100714d00502f00300200100200104600701200506b00300200100c02000a01e03a00716500501900300200103a05715c01201101703412a06e00c01200a02602d0070670050210030020010070d500503400300200101e02f03a02d01201103401702810c00c02f00a01117500702000500c00300200102600712a00502000300200101201103a0192d301700c01700a0ee01200701200511600300200100a15200a00702100510c00300200100200100300200101908f0172c801201108a01201101200c0f800a00c10c00712a00500700300200100300200100200100300200104608a0460b106e0af11606b05708a08906703a0d903a06e0d50d503405f03424c06702f0cd02d10c02d0f706e0282420260930260b106702102002101e08f01e03404601908a01702f01702d17a01201101201103a02600c08f00a1c000a00708a0051bb0030020010020010170340280480260120110cd02d02102000c01e00a08f02600701900501700300200101e012011

private def middle (n : ℕ) := (table >>> (12 * (n-4351))) % 4096

private def test (n : ℕ) : Bool :=
  let y := middle n
  let z := n-1-y
  decide (1 ≤ y ∧ y ≤ z) && (twins y && twins z)

set_option maxRecDepth 4000 in
private lemma checked : (List.range' 4351 300).all test = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a230037_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi _
  have m : n ∈ List.range' 4351 300 := by rw [List.mem_range'_1]; omega
  have h := List.all_eq_true.mp checked n m
  simp only [test, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hy, hz⟩, h₁, h₂⟩ := h
  obtain ⟨a, b⟩ := twin_primes h₁
  obtain ⟨c, d⟩ := twin_primes h₂
  exact ⟨1, _, _, by decide, hy, hz, by omega, by decide, by decide, a, b, c, d, a, b⟩
