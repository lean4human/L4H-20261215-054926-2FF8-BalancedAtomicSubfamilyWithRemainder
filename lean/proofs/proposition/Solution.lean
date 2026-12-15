import Target
open DubinPeled
open Finset
variable {α : Type} [DecidableEq α]
variable {d : ℕ} {V S : Finset α} {F H : Finset (Finset α)}

theorem DubinPeled.Atomic.members (h : Atomic d V F) : ∀ A ∈ F, A ⊆ V ∧ A.card = d + 1 := by
  induction h with
  | leaf V h => simpa using h
  | split l r _ il ir =>
    intro A ha
    rcases mem_union.mp ha with hl | hr
    · exact ⟨(il A hl).1.trans subset_union_left, (il A hl).2⟩
    · exact ⟨(ir A hr).1.trans subset_union_right, (ir A hr).2⟩

theorem DubinPeled.Atomic.size (h : Atomic d V F) : F.card + d = V.card := by
  induction h with
  | leaf V h => simp [h, Nat.add_comm]
  | @split U V F H l r hov il ir =>
    have hd : Disjoint F H := by
      refine disjoint_left.mpr ?_
      intro A hf hh
      have := card_le_card (subset_inter (l.members A hf).1 (r.members A hh).1)
      rw [(l.members A hf).2, hov] at this
      omega
    rw [card_union_of_disjoint hd]
    have := card_union_add_card_inter U V
    omega

theorem DubinPeled.Atomic.remainder (h : Atomic d V F) (g : Atomic d S H) (sub : H ⊆ F) :
    (F \ H).card = V.card - S.card := by
  rw [card_sdiff_of_subset sub, ← h.size, ← g.size]
  omega

theorem DubinPeled.Atomic.select (h : Atomic d V F) (m : ℕ) (hm : d + 1 < m)
    (hv : m ≤ V.card) :
    ∃ S ⊆ V, ∃ H ⊆ F, Atomic d S H ∧ m ≤ S.card ∧ S.card ≤ 2*m-2 := by
  induction h with
  | leaf V hs =>
    exact ⟨V, by rfl, {V}, by rfl, .leaf V hs, hv, by omega⟩
  | @split U V F H l r hov il ir =>
    by_cases hu : m ≤ U.card
    · obtain ⟨S, hs, A, ha, h⟩ := il hu
      exact ⟨S, hs.trans subset_union_left, A, ha.trans subset_union_left, h⟩
    by_cases hw : m ≤ V.card
    · obtain ⟨S, hs, A, ha, h⟩ := ir hw
      exact ⟨S, hs.trans subset_union_right, A, ha.trans subset_union_right, h⟩
    have := card_union_add_card_inter U V
    exact ⟨_, Subset.rfl, _, Subset.rfl, .split l r hov, hv, by omega⟩

theorem DubinPeled.Atomic.outside (g : Atomic d S H) {v : α} (hv : v ∉ S) :
    (F \ H).filter (v ∈ ·) = F.filter (v ∈ ·) := by
  ext A
  simp only [mem_filter, mem_sdiff]
  exact ⟨fun h => ⟨h.1.1, h.2⟩,
    fun h => ⟨⟨h.1, fun ha => hv ((g.members A ha).1 h.2)⟩, h.2⟩⟩

theorem DubinPeled.lemma53 (d : ℕ) (a : ℝ) (ha : 0 < a) (hb : a < 1/2) :
    ∃ N : ℕ, ∀ k ≥ N, ∀ F : Finset (Finset (Fin k)), Atomic d univ F →
      ∃ S : Finset (Fin k), ∃ H ⊆ F, Atomic d S H ∧
        a*k ≤ S.card ∧ (S.card : ℝ) ≤ 2*a*k ∧ (F \ H).card = k - S.card ∧
        ((∀ v, 2 ≤ (F.filter (v ∈ ·)).card) →
          ∀ v ∉ S, 2 ≤ ((F \ H).filter (v ∈ ·)).card) := by
  obtain ⟨N, hn⟩ := exists_nat_gt (((d : ℝ)+1)/a)
  refine ⟨N, ?_⟩
  intro k hk F h
  have hlow : (d : ℝ)+1 < a*k := by
    rw [mul_comm]
    exact (div_lt_iff₀ ha).mp (hn.trans_le (by exact_mod_cast hk))
  have hm : d + 1 < ⌈a*k⌉₊ := by
    exact_mod_cast hlow.trans_le (Nat.le_ceil (a*k))
  have hu : ⌈a*k⌉₊ ≤ (univ : Finset (Fin k)).card := by
    rw [card_univ, Fintype.card_fin, Nat.ceil_le]
    exact mul_le_of_le_one_left (Nat.cast_nonneg _) (by linarith)
  obtain ⟨S, _, H, hs, g, lo, hi⟩ := h.select _ hm hu
  refine ⟨S, H, hs, g, (Nat.le_ceil _).trans (by exact_mod_cast lo), ?_,
    by simpa using h.remainder g hs, ?_⟩
  · have hh : S.card + 2 ≤ 2 * ⌈a*k⌉₊ := by omega
    have hh' : (S.card : ℝ) + 2 ≤ 2 * (⌈a*k⌉₊ : ℝ) := by exact_mod_cast hh
    linarith [Nat.ceil_lt_add_one (show 0 ≤ a*k from mul_nonneg ha.le (Nat.cast_nonneg _))]
  · intro core v hv
    rw [g.outside hv]
    exact core v



theorem wishpool_solution : wishpool_target_prop := by
  intro d _ a ha hb
  exact DubinPeled.lemma53 d a ha hb
