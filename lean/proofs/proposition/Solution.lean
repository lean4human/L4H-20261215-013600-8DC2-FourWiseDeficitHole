import Target

theorem e8dc2_single {n : ℕ} (F : Family n) (hc : covering F) (hd : downset F) (x : Fin n) :
    {x} ∈ F := by
  obtain ⟨A, hA, hx⟩ := hc x
  exact hd A hA {x} (Finset.singleton_subset_iff.mpr hx)

theorem e8dc2_one {n : ℕ} (hn : 1 ≤ n) (C : Finset (Fin n)) (hC : C.card ≤ 1) :
    ∃ z, C ⊆ {z} := by
  by_cases h0 : C.Nonempty
  · obtain ⟨z, hz⟩ := h0
    exact ⟨z, fun y hy => Finset.mem_singleton.mpr (Finset.card_le_one.mp hC y hy z hz)⟩
  · refine ⟨⟨0, hn⟩, ?_⟩
    rw [Finset.not_nonempty_iff_eq_empty.mp h0]
    exact Finset.empty_subset _

theorem e8dc2_two {n : ℕ} (hn : 1 ≤ n) (C : Finset (Fin n)) (hC : C.card ≤ 2) :
    ∃ x y, ∀ w ∈ C, w = x ∨ w = y := by
  by_cases h0 : C.Nonempty
  · obtain ⟨x, hx⟩ := h0
    have h1 : (C.erase x).card ≤ 1 := by
      rw [Finset.card_erase_of_mem hx]; omega
    obtain ⟨y, hy⟩ := e8dc2_one hn (C.erase x) h1
    refine ⟨x, y, fun w hw => ?_⟩
    by_cases hwx : w = x
    · exact Or.inl hwx
    · exact Or.inr (Finset.mem_singleton.mp (hy (Finset.mem_erase.mpr ⟨hwx, hw⟩)))
  · refine ⟨⟨0, hn⟩, ⟨0, hn⟩, fun w hw => absurd ⟨w, hw⟩ h0⟩

theorem e8dc2_cover {n : ℕ} (F : Family n) (h4 : unionDeficitAtLeast F 4 1)
    (a b c d : Finset (Fin n)) (ha : a ∈ F) (hb : b ∈ F) (hc : c ∈ F) (hd : d ∈ F)
    (h : ∀ y, y ∈ a ∨ y ∈ b ∨ y ∈ c ∨ y ∈ d) : False := by
  have hT := h4 ![a, b, c, d] (by
    intro i
    match i with
    | 0 => exact ha
    | 1 => exact hb
    | 2 => exact hc
    | 3 => exact hd)
  have hU : Finset.univ.biUnion ![a, b, c, d] = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro y
    rw [Finset.mem_biUnion]
    rcases h y with h1 | h1 | h1 | h1
    · exact ⟨0, Finset.mem_univ _, h1⟩
    · exact ⟨1, Finset.mem_univ _, h1⟩
    · exact ⟨2, Finset.mem_univ _, h1⟩
    · exact ⟨3, Finset.mem_univ _, h1⟩
  rw [hU, Finset.card_univ, Fintype.card_fin] at hT
  omega

theorem e8dc2_mem2 {n : ℕ} (A : Fin 2 → Finset (Fin n)) (y : Fin n) :
    y ∈ Finset.univ.biUnion A ↔ y ∈ A 0 ∨ y ∈ A 1 := by
  simp [Fin.exists_fin_two]

theorem e8dc2_part1 {n : ℕ} (hn : 1 ≤ n) (F : Family n) (hc : covering F) (hd : downset F)
    (h4 : unionDeficitAtLeast F 4 1) : unionDeficitAtLeast F 2 3 := by
  intro A hA
  by_contra hlt
  set U := Finset.univ.biUnion A
  have hC : (Uᶜ).card ≤ 2 := by
    rw [Finset.card_compl, Fintype.card_fin]; omega
  obtain ⟨x, y, hxy⟩ := e8dc2_two hn _ hC
  apply e8dc2_cover F h4 (A 0) (A 1) {x} {y} (hA 0) (hA 1) (e8dc2_single F hc hd x)
    (e8dc2_single F hc hd y)
  intro w
  by_cases hw : w ∈ U
  · rcases (e8dc2_mem2 A w).mp hw with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
  · rcases hxy w (Finset.mem_compl.mpr hw) with h1 | h1
    · exact Or.inr (Or.inr (Or.inl (Finset.mem_singleton.mpr h1)))
    · exact Or.inr (Or.inr (Or.inr (Finset.mem_singleton.mpr h1)))

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn F hc hd h4
  have h23 := e8dc2_part1 hn F hc hd h4
  refine ⟨h23, ?_⟩
  intro hnot
  simp only [unionDeficitAtLeast, not_forall, not_le] at hnot
  obtain ⟨A, hA, hlt⟩ := hnot
  have hle := h23 A hA
  set U := Finset.univ.biUnion A
  refine ⟨Uᶜ, ?_, ?_⟩
  · rw [Finset.card_compl, Fintype.card_fin]; omega
  · intro D hD
    by_contra hDZ
    have hsd := Finset.card_sdiff_add_card_inter Uᶜ D
    have hZ : (Uᶜ).card = 3 := by rw [Finset.card_compl, Fintype.card_fin]; omega
    have hc1 : (Uᶜ \ D).card ≤ 1 := by
      rw [Finset.inter_comm] at hDZ
      omega
    obtain ⟨z, hz⟩ := e8dc2_one hn _ hc1
    apply e8dc2_cover F h4 (A 0) (A 1) D {z} (hA 0) (hA 1) hD (e8dc2_single F hc hd z)
    intro w
    by_cases hw : w ∈ U
    · rcases (e8dc2_mem2 A w).mp hw with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
    · by_cases hwD : w ∈ D
      · exact Or.inr (Or.inr (Or.inl hwD))
      · exact Or.inr (Or.inr (Or.inr
          (hz (Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr hw, hwD⟩))))
