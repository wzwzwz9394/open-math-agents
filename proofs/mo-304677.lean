import OMAStatements.S_mo_304677
/-!
# Strong reflection of stationary subsets of ω₃ and Jensen's square

Source: https://mathoverflow.net/questions/304677
Credit: @Kay0k1
-/
-- Colour by order type below omega_2; both limit points lie on the square club of the reflection point, so their order types are strictly smaller.
open OMA.S_mo_304677 Ordinal Cardinal Set

theorem c3 : (ω_ 3 : Ordinal.{0}).cof = ℵ_ 3 := by
  convert cof_omega_add_one 2 <;> norm_num
theorem ne {α : Ordinal.{0}} (h : ℵ₀ < α.cof) : Order.cof (Iio α) ≠ ℵ₀ := by
  rw [cof_Iio, ← lift_cof, ← lift_aleph0.{1,0}, Ne, Cardinal.lift_inj]
  exact h.ne'
theorem common {α : Ordinal.{0}} (h : ℵ₀ < α.cof) {E : Set (Iio α)} (e : IsClub E) {ξ} (i : ξ < α) :
    ∃ β ∈ E, ξ < β.1 ∧ β.1.cof = ℵ₀ ∧ ∀ x < β.1, ∃ γ ∈ E, x < γ.1 ∧ γ < β := by
  have n (x : Iio α) : ∃ y ∈ E, x < y :=
    (e.isCofinal ⟨Order.succ x.1, (aleph0_le_cof.1 h.le).succ_lt x.2⟩).imp fun y h => ⟨h.1, (Order.lt_succ x.1).trans_le h.2⟩
  obtain ⟨y, a, b⟩ := n ⟨ξ, i⟩
  obtain ⟨g, k⟩ := @Nat.exists_strictMono {x // x ∈ E ∧ ⟨ξ, i⟩ < x} _ ⟨y, a, b⟩ ⟨fun x => by
    obtain ⟨y, a, b⟩ := n x
    exact ⟨⟨y, a, x.2.2.trans b⟩, b⟩⟩
  have l n : (g n).1.1 ≤ ⨆ n, (g n).1.1 := le_ciSup Ordinal.bddAbove_of_small n
  have s : (⨆ n, (g n).1.1) < α := iSup_lt_of_lt_cof (by simpa) fun n => (g n).1.2
  have c : (⨆ n, (g n).1.1).cof = ℵ₀ := by rw [cof_iSup (fun _ _ h => k h), Order.cof_nat]
  refine ⟨⟨_, s⟩, e.isLUB_mem (t := range fun n => (g n).1) ?_ (range_nonempty _) ⟨?_, fun b h => show (⨆ n, (g n).1.1) ≤ b.1 from ciSup_le' fun n => h ⟨n, rfl⟩⟩, (g 0).2.2.trans_le (l 0), c, fun x h => ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact (g n).2.1
  · rintro _ ⟨n, rfl⟩
    exact l n
  · obtain ⟨n, h⟩ := Ordinal.lt_iSup_iff.1 h
    have : (g n).1.1 < (g (n + 1)).1.1 := k n.lt_succ_self
    exact ⟨_, (g n).2.1, h, this.trans_le (l _)⟩
theorem OMA.solution : type_of% @OMA.S_mo_304677.main := by
  have o : ℵ₀ < (ω_ 3 : Ordinal.{0}).cof := by simp [c3]
  have H : StrongReflection → ColouredReflection := fun h S s f k => by
    obtain ⟨ν, k⟩ := (isStationary_iUnion_iff (ι := Iio (ω_ 2)) (f := fun ν => Subtype.val ⁻¹' {β | (β ∈ S ∧ f β = ν.1) ∧ β.cof = ℵ₀}) (ne o) (by
      rw [Cardinal.lift_lt, cof_Iio, ← lift_cof, c3, Cardinal.mk_Iio_ordinal, Cardinal.lift_lt, card_omega]
      exact aleph_lt_aleph.2 (by norm_num))).1 (s.mono fun β b => mem_iUnion.2 ⟨⟨f β, k _⟩, ⟨b.1, rfl⟩, b.2⟩)
    obtain ⟨α, a, b, C, c, d⟩ := h _ k
    exact ⟨α, a, b, C, ν, c, d⟩
  refine ⟨⟨H, fun h S s => ?_⟩, fun h ⟨D, d⟩ => ?_⟩
  · obtain ⟨α, a, b, C, ν, c, d⟩ := h S s (fun _ => 0) fun _ => (isSuccLimit_omega 2).bot_lt
    exact ⟨α, a, b, C, c, fun β h i j => (d β h i j).1⟩
  have k β : ∃ ν < ω_ 2, typeLT (D β) < lift.{1,0} (ω_ 2) → lift.{1,0} ν = typeLT (D β) := by
    by_cases h : typeLT (D β) < lift.{1,0} (ω_ 2)
    · grind [lt_lift_iff.1 h]
    · exact ⟨0, (isSuccLimit_omega 2).bot_lt, (absurd · h)⟩
  choose f k l using k
  obtain ⟨α, a, b, C, ν, c, e⟩ := H h univ (fun C c => by
    obtain ⟨β, h, _, k, _⟩ := common o c (isSuccLimit_omega 3).bot_lt
    exact ⟨β, ⟨⟨⟩, k⟩, h⟩) f k
  have b : ℵ₀ < α.cof := by simp [b]
  have i := aleph0_le_cof.1 b.le
  obtain ⟨t, p, u, q⟩ := d α a i
  have w {β γ} (h : D β = D γ ∩ Iio β) (i : β ∈ D γ) : typeLT (D β) < typeLT (D γ) :=
    have q (x : D β) : x.1 ∈ D γ ∩ Iio β := h ▸ x.2
    PrincipalSeg.ordinal_type_lt ⟨⟨⟨fun x => ⟨x, (q x).1⟩, fun x y h => Subtype.ext congr(($h).1)⟩, .rfl⟩, ⟨β, i⟩, fun x => ⟨fun ⟨y, k⟩ => k ▸ (q y).2, fun k => ⟨⟨x, h ▸ ⟨x.2, k⟩⟩, rfl⟩⟩⟩
  have r := c.inter (ne b) p
  have x {ξ} (h : ξ < α) : ∃ β > ξ, D β = D α ∩ Iio β ∧ β ∈ D α ∧ lift.{1,0} ν = typeLT (D β) := by
    obtain ⟨β, h, i, j, m⟩ := common b r h
    have q := q β β.2 ⟨aleph0_le_cof.1 j.ge, fun x h => (m x h).imp' _ fun y h => ⟨h.1.2, h.2⟩⟩
    exact ⟨β, i, q, h.2, (e β h.1 β.2 j).2 ▸ l β ((w q h.2).trans_le u)⟩
  obtain ⟨β, -, h, i, j⟩ := x i.bot_lt
  obtain ⟨γ, k, l, m, n⟩ := x (t i)
  exact (w (by grind) (by grind)).ne (j.symm.trans n)
