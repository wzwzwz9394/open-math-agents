import OMAReductions.R_oeis_a327977_R2
import Mathlib

-- Step oeis-a327977.R2.H1
-- Credit: @benfavre

namespace PrattCert

private def powModFuel (a m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | fuel + 1, e =>
    if e = 0 then 1 % m
    else
      let h := powModFuel a m fuel (e / 2)
      let sq := (h * h) % m
      if e % 2 = 0 then sq else (sq * a) % m

private lemma powModFuel_lt (a m fuel e : ℕ) (hm : 0 < m) :
    powModFuel a m fuel e < m := by
  cases fuel with
  | zero => exact Nat.mod_lt _ hm
  | succ fuel =>
    simp only [powModFuel]
    split_ifs <;> exact Nat.mod_lt _ hm

private lemma powModFuel_cast (a m : ℕ) : ∀ fuel e : ℕ, e < 2 ^ fuel →
    ((powModFuel a m fuel e : ℕ) : ZMod m) = (a : ZMod m) ^ e
  | 0, e, he => by
    have he0 : e = 0 := by omega
    subst he0
    simp [powModFuel]
  | fuel + 1, e, he => by
    simp only [powModFuel]
    split_ifs with h0 h2
    · subst h0; simp
    · have hlt : e / 2 < 2 ^ fuel := by
        rw [pow_succ'] at he
        omega
      have heq : e = e / 2 + e / 2 := by omega
      rw [ZMod.natCast_mod, Nat.cast_mul, powModFuel_cast a m fuel (e / 2) hlt]
      conv_rhs => rw [heq, pow_add]
    · have hlt : e / 2 < 2 ^ fuel := by
        rw [pow_succ'] at he
        omega
      have heq : e = e / 2 + e / 2 + 1 := by omega
      rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_mul,
        powModFuel_cast a m fuel (e / 2) hlt]
      conv_rhs => rw [heq, pow_add, pow_add, pow_one]

private lemma prime_dvd_list_prod {q : ℕ} (hq : q.Prime) :
    ∀ L : List (ℕ × ℕ), (∀ x ∈ L, x.1.Prime) →
      q ∣ (L.map (fun x => x.1 ^ x.2)).prod → ∃ x ∈ L, q = x.1
  | [], _, h => by
    simp only [List.map_nil, List.prod_nil] at h
    exact absurd (Nat.eq_one_of_dvd_one h) hq.ne_one
  | x :: xs, hL, h => by
    simp only [List.map_cons, List.prod_cons] at h
    rcases hq.dvd_mul.mp h with h1 | h2
    · have hdvd : q ∣ x.1 := hq.dvd_of_dvd_pow h1
      have hx : x.1.Prime := hL x (List.mem_cons_self ..)
      exact ⟨x, List.mem_cons_self .., (hx.eq_one_or_self_of_dvd q hdvd).resolve_left hq.ne_one⟩
    · obtain ⟨y, hy, rfl⟩ := prime_dvd_list_prod hq xs (fun z hz => hL z (List.mem_cons_of_mem _ hz)) h2
      exact ⟨y, List.mem_cons_of_mem _ hy, rfl⟩

private lemma prime_of_cert (p a : ℕ) (L : List (ℕ × ℕ))
    (hp : 1 < p) (hbound : p - 1 < 2 ^ 32)
    (hprod : (L.map (fun x => x.1 ^ x.2)).prod = p - 1)
    (hL : ∀ x ∈ L, x.1.Prime)
    (hfull : powModFuel a p 32 (p - 1) = 1)
    (hsub : ∀ x ∈ L, powModFuel a p 32 ((p - 1) / x.1) ≠ 1) :
    p.Prime := by
  have : NeZero p := ⟨by omega⟩
  apply lucas_primality p (a : ZMod p)
  · rw [← powModFuel_cast a p 32 (p - 1) hbound, hfull]; simp
  · intro q hq hdvd
    rw [← hprod] at hdvd
    obtain ⟨x, hx, rfl⟩ := prime_dvd_list_prod hq L hL hdvd
    have hqbound : (p - 1) / x.1 < 2 ^ 32 := lt_of_le_of_lt (Nat.div_le_self _ _) hbound
    rw [← powModFuel_cast a p 32 ((p - 1) / x.1) hqbound]
    intro heq
    have hlt : powModFuel a p 32 ((p - 1) / x.1) < p := powModFuel_lt a p 32 _ (by omega)
    have hval : (1 : ZMod p).val = 1 := ZMod.val_one_eq_one_mod p ▸ Nat.mod_eq_of_lt hp
    have h1 := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt hlt, hval] at h1
    exact hsub x hx h1

private lemma p_2 : Nat.Prime 2 := by decide
private lemma p_3 : Nat.Prime 3 := by decide
private lemma p_5 : Nat.Prime 5 := by decide
private lemma p_7 : Nat.Prime 7 := by decide
private lemma p_13 : Nat.Prime 13 := by decide
private lemma p_17 : Nat.Prime 17 := by decide
private lemma p_37 : Nat.Prime 37 := by decide
private lemma p_43 : Nat.Prime 43 := by decide
private lemma p_53 : Nat.Prime 53 := by decide
private lemma p_61 : Nat.Prime 61 := by decide
private lemma p_71 : Nat.Prime 71 := by decide
private lemma p_83 : Nat.Prime 83 := by decide
private lemma p_89 : Nat.Prime 89 := by decide
private lemma p_131 : Nat.Prime 131 := by decide
private lemma p_181 : Nat.Prime 181 := by norm_num
private lemma p_307 : Nat.Prime 307 := by norm_num
private lemma p_937 : Nat.Prime 937 := by norm_num
private lemma p_1153 : Nat.Prime 1153 := by norm_num
private lemma p_1259 : Nat.Prime 1259 := by norm_num
private lemma p_1289 : Nat.Prime 1289 := by norm_num

private lemma p_2579 : Nat.Prime 2579 :=
  prime_of_cert 2579 2 [(2, 1), (1289, 1)] (by decide) (by decide) (by decide)
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> first | exact p_2 | exact p_1289)
    (by decide) (by decide)

private lemma p_2969 : Nat.Prime 2969 :=
  prime_of_cert 2969 3 [(2, 3), (7, 1), (53, 1)] (by decide) (by decide) (by decide)
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> first | exact p_2 | exact p_7 | exact p_53)
    (by decide) (by decide)

private lemma p_21061 : Nat.Prime 21061 :=
  prime_of_cert 21061 7 [(2, 2), (3, 4), (5, 1), (13, 1)] (by decide) (by decide) (by decide)
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> first | exact p_2 | exact p_3 | exact p_5 | exact p_13)
    (by decide) (by decide)

private lemma p_28297 : Nat.Prime 28297 :=
  prime_of_cert 28297 5 [(2, 3), (3, 3), (131, 1)] (by decide) (by decide) (by decide)
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> first | exact p_2 | exact p_3 | exact p_131)
    (by decide) (by decide)

private lemma p_113189 : Nat.Prime 113189 :=
  prime_of_cert 113189 2 [(2, 2), (28297, 1)] (by decide) (by decide) (by decide)
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> first | exact p_2 | exact p_28297)
    (by decide) (by decide)

private lemma p_114479 : Nat.Prime 114479 :=
  prime_of_cert 114479 7 [(2, 1), (7, 1), (13, 1), (17, 1), (37, 1)] (by decide) (by decide) (by decide)
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;>
        first | exact p_2 | exact p_7 | exact p_13 | exact p_17 | exact p_37)
    (by decide) (by decide)

private lemma p_225989 : Nat.Prime 225989 :=
  prime_of_cert 225989 14 [(2, 2), (7, 2), (1153, 1)] (by decide) (by decide) (by decide)
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> first | exact p_2 | exact p_7 | exact p_1153)
    (by decide) (by decide)

private lemma p_226379 : Nat.Prime 226379 :=
  prime_of_cert 226379 2 [(2, 1), (113189, 1)] (by decide) (by decide) (by decide)
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> first | exact p_2 | exact p_113189)
    (by decide) (by decide)

private lemma p_227699 : Nat.Prime 227699 :=
  prime_of_cert 227699 2 [(2, 1), (17, 1), (37, 1), (181, 1)] (by decide) (by decide) (by decide)
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> first | exact p_2 | exact p_17 | exact p_37 | exact p_181)
    (by decide) (by decide)

private lemma p_2349779 : Nat.Prime 2349779 :=
  prime_of_cert 2349779 2 [(2, 1), (43, 1), (89, 1), (307, 1)] (by decide) (by decide) (by decide)
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> first | exact p_2 | exact p_43 | exact p_89 | exact p_307)
    (by decide) (by decide)

private lemma p_4111489 : Nat.Prime 4111489 :=
  prime_of_cert 4111489 11 [(2, 7), (3, 2), (43, 1), (83, 1)] (by decide) (by decide) (by decide)
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> first | exact p_2 | exact p_3 | exact p_43 | exact p_83)
    (by decide) (by decide)

private lemma p_286673039 : Nat.Prime 286673039 :=
  prime_of_cert 286673039 7 [(2, 1), (61, 1), (2349779, 1)] (by decide) (by decide) (by decide)
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> first | exact p_2 | exact p_61 | exact p_2349779)
    (by decide) (by decide)

private lemma p_583831439 : Nat.Prime 583831439 :=
  prime_of_cert 583831439 7 [(2, 1), (71, 1), (4111489, 1)] (by decide) (by decide) (by decide)
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> first | exact p_2 | exact p_71 | exact p_4111489)
    (by decide) (by decide)

private lemma p_670961339 : Nat.Prime 670961339 :=
  prime_of_cert 670961339 2 [(2, 1), (17, 1), (937, 1), (21061, 1)] (by decide) (by decide) (by decide)
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> first | exact p_2 | exact p_17 | exact p_937 | exact p_21061)
    (by decide) (by decide)

end PrattCert

theorem OMA.solution : OMA.R_oeis_a327977_R2.H1 := by
  refine ⟨PrattCert.p_114479, {286673039, 583831439, 670961339}, by decide, fun q hq => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl
  · exact ⟨by decide, by decide, PrattCert.p_286673039,
      1259, 227699, PrattCert.p_1259, PrattCert.p_227699, by decide, by decide⟩
  · exact ⟨by decide, by decide, PrattCert.p_583831439,
      2579, 226379, PrattCert.p_2579, PrattCert.p_226379, by decide, by decide⟩
  · exact ⟨by decide, by decide, PrattCert.p_670961339,
      2969, 225989, PrattCert.p_2969, PrattCert.p_225989, by decide, by decide⟩
