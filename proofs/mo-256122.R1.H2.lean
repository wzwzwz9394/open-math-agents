import OMAReductions.R_mo_256122_R1

-- Step mo-256122.R1.H2: hypothesis H2 of reduction mo-256122.R1
-- Credit: @amp2600
-- H2 := ∀ x y z : ℕ, 0 < x → 0 < y → 0 < z → x < 1000 → y < 1000 → z < 1000 →   ¬ (IsSquare (x ^ 2 + y ^ 2) ∧ IsSquare (x ^ 2 + z ^ 2) ∧ IsSquare (y ^ 2 + z ^ 2) ∧     IsSquare (x ^ 2 + y ^ 2 + z ^ 2))

open Finset

namespace SmallBrick

/-- Quadratic residue filters. Each mask marks the residues of squares. -/
def screen (n : ℕ) : Bool :=
  (Nat.land (Nat.shiftRight 0x91000042002418a0100488110018014064010200108800c00301280c18228042020058004020411100102002400a100400a81021800408408032010085040030608001902a402000008184240401120140000014013044828002000100c0088324108050800807200809002442060010190260010122041002c14213 (n % 1001)) 1 == 1) &&
  (Nat.land (Nat.shiftRight 0x2020212020202130202021202030213 (n % 128)) 1 == 1) &&
  (Nat.land (Nat.shiftRight 0x20853400e2003c1816880a4221020401898041b02232116400bc8857020aa301500828c58460b0213 (n % 323)) 1 == 1) &&
  (Nat.land (Nat.shiftRight 0x5000b0a6224144150209298011590a448a0448240812d002319080038044408081a205231d0226380081780900884230200663c100d38289078430480866a204c53c000a384011708640814c52001823812253 (n % 667)) 1 == 1) &&
  (Nat.land (Nat.shiftRight 0x165e211e9b (n % 37)) 1 == 1)

def sides (z : ℕ) := ((List.range 1000).filter fun x => 0 < x && screen (x*x+z*z))

def safe (z : ℕ) : Bool :=
  let xs := sides z
  xs.all fun x => xs.all fun y => !(screen (x*x+y*y) && screen (x*x+y*y+z*z))

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
theorem check : ∀ i : Fin 83, safe (12*(i.val+1)) = true := by
  decide +kernel

theorem squarePass : ∀ i : Fin 1733, screen (i.val*i.val) = true := by
  decide +kernel

theorem pass {n : ℕ} (h : IsSquare n) (hn : n < 3000000) : screen n = true := by
  obtain ⟨i, rfl⟩ := h
  have hi : i < 1733 := by
    by_contra! h
    have := Nat.mul_le_mul h h
    omega
  exact squarePass ⟨i, hi⟩

theorem pair {x y : ℕ} (h : IsSquare (x*x+y*y)) :
    (x % 3 = 0 ∨ y % 3 = 0) ∧ (x % 4 = 0 ∨ y % 4 = 0) := by
  obtain ⟨d, hd⟩ := h
  have step (m : ℕ) : ((x%m)*(x%m)+(y%m)*(y%m))%m = ((d%m)*(d%m))%m := by
    rw [Nat.add_mod, ← Nat.mul_mod, ← Nat.mul_mod, ← Nat.add_mod, ← Nat.mul_mod, hd]
  have h3 : ∀ a b c : Fin 3, (a.val*a.val+b.val*b.val)%3 = (c.val*c.val)%3 →
      a.val = 0 ∨ b.val = 0 := by decide +kernel
  have h4 : ∀ a b c : Fin 16, (a.val*a.val+b.val*b.val)%16 = (c.val*c.val)%16 →
      a.val%4 = 0 ∨ b.val%4 = 0 := by decide +kernel
  have e := h4 ⟨x%16, by omega⟩ ⟨y%16, by omega⟩ ⟨d%16, by omega⟩ (step 16)
  change (x%16)%4 = 0 ∨ (y%16)%4 = 0 at e
  exact ⟨h3 ⟨x%3, by omega⟩ ⟨y%3, by omega⟩ ⟨d%3, by omega⟩ (step 3), by omega⟩

theorem exclude {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hx' : x < 1000) (hy' : y < 1000) (hz' : z < 1000) (hz0 : z%12 = 0)
    (hxy : IsSquare (x*x+y*y)) (hxz : IsSquare (x*x+z*z))
    (hyz : IsSquare (y*y+z*z)) (hall : IsSquare (x*x+y*y+z*z)) : False := by
  have h := check ⟨z/12-1, by omega⟩
  change safe (12*(z/12-1+1)) = true at h
  rw [show 12*(z/12-1+1) = z by omega] at h
  have ux := Nat.mul_le_mul (Nat.le_of_lt_succ hx') (Nat.le_of_lt_succ hx')
  have uy := Nat.mul_le_mul (Nat.le_of_lt_succ hy') (Nat.le_of_lt_succ hy')
  have uz := Nat.mul_le_mul (Nat.le_of_lt_succ hz') (Nat.le_of_lt_succ hz')
  have mx : x ∈ sides z := by
    simp [sides, hx, hx', pass hxz (by omega)]
  have my : y ∈ sides z := by
    simp [sides, hy, hy', pass hyz (by omega)]
  unfold safe at h
  have no := List.all_eq_true.mp (List.all_eq_true.mp h x mx) y my
  simp [pass hxy (by omega), pass hall (by omega)] at no

end SmallBrick

open SmallBrick

theorem OMA.solution : OMA.R_mo_256122_R1.H2 := by
  rintro x y z hx hy hz ux uy uz ⟨hxy, hxz, hyz, hall⟩
  simp only [pow_two] at *
  have a := pair hxy
  have b := pair hxz
  have c := pair hyz
  have cases : x%12 = 0 ∨ y%12 = 0 ∨ z%12 = 0 := by omega
  rcases cases with e | e | e
  · exact exclude hy hz hx uy uz ux e hyz (by rwa [add_comm]) (by rwa [add_comm])
      (by rw [add_comm _ (x*x), ← add_assoc]; exact hall)
  · exact exclude hx hz hy ux uz uy e hxz hxy (by rwa [add_comm])
      (by rw [add_right_comm]; exact hall)
  · exact exclude hx hy hz ux uy uz e hxy hxz hyz hall
