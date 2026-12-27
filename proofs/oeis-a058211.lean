import OMAStatements.S_oeis_a058211

open OMA.S_oeis_a058211 Finset

-- Use the nine points of the original counterexample. Incidences and
-- equality of the resulting sets of points can be tested over the integers.
def S : Finset (ℤ × ℤ) :=
  {(10,10), (20,-20), (-15,15), (-60,-60), (0,0), (60,0), (0,40), (24,24), (-120,120)}

def line (p q : ℤ × ℤ) := S.filter fun r =>
  (q.1-p.1)*(r.2-p.2) = (q.2-p.2)*(r.1-p.1)

set_option maxHeartbeats 1200000 in
theorem count : ∀ p ∈ S, 2 * ((S.erase p).image (line p)).card < S.card := by
  decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a058211.main) := by
  classical
  let f (p : ℤ × ℤ) : ℝ × ℝ := (p.1,p.2)
  have inj : Function.Injective f := by intro p q; simp [f, Prod.ext_iff]
  have eq (p q) : (S.image f).filter (collinear3 (f p) (f q)) = (line p q).image f := by
    rw [filter_image]
    congr 1
    exact filter_congr fun r _ => by simp only [collinear3,f]; norm_cast
  intro h
  obtain ⟨p,hp,le⟩ := h (S.image f)
    ⟨f (0,0),mem_image_of_mem _ (by decide),
     f (60,0),mem_image_of_mem _ (by decide),
     f (0,40),mem_image_of_mem _ (by decide),by norm_num [collinear3,f]⟩
  obtain ⟨p,hS,rfl⟩ := mem_image.mp hp
  rw [card_image_of_injective _ inj,numLinesThrough,← image_erase inj,image_image] at le
  simp only [Function.comp_def,eq] at le
  have b := card_image_le (s := (S.erase p).image (line p)) (f := fun l => l.image f)
  rw [image_image] at b
  exact (count p hS).not_ge (le.trans (Nat.mul_le_mul_left 2 b))
