import OMAReductions.R_oeis_a069197_R1

open OMA.S_oeis_a069197 OMA.R_oeis_a069197_R1

private theorem step_dvd_sum (s : ℕ) : step s ∣ s := by
  unfold step
  split_ifs with h3 h2
  · exact ⟨3, (Nat.div_mul_cancel h3).symm⟩
  · exact ⟨2, (Nat.div_mul_cancel h2).symm⟩
  · exact dvd_refl s

private theorem common_divisor_dvd_one (n : ℕ) :
    ∀ d, d ∣ a (n + 1) → d ∣ a (n + 2) → d ∣ 1 := by
  induction n with
  | zero =>
    intro d hd _
    exact hd
  | succ n ih =>
    intro d hfirst hsecond
    change d ∣ a (n + 2) at hfirst
    change d ∣ a (n + 3) at hsecond
    rw [a_rec] at hsecond
    have hsum := hsecond.trans (step_dvd_sum _)
    exact ih d ((Nat.dvd_add_iff_right hfirst).mpr hsum) hfirst

private theorem later_terms_ge_two (n : ℕ) : 2 ≤ a (n + 2) ∧ 2 ≤ a (n + 3) := by
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨hfirst, hsecond⟩ := ih
    refine ⟨hsecond, ?_⟩
    change 2 ≤ a (n + 4)
    have hbound := step_le (a_rec (n + 1)).symm
    change a (n + 3) + a (n + 2) ≤ 3 * a (n + 4) at hbound
    omega

theorem OMA.solution : OMA.R_oeis_a069197_R1.H1 := by
  intro N c
  by_contra! hconstant
  have hfirst := hconstant (N + 2) (by omega)
  have hsecond := hconstant (N + 3) (by omega)
  have hone : c ∣ 1 := common_divisor_dvd_one (N + 1) c
    (by rw [hfirst]) (by rw [hsecond])
  have hsmall := Nat.le_of_dvd (by decide : 0 < 1) hone
  have hlarge := (later_terms_ge_two N).1
  omega
