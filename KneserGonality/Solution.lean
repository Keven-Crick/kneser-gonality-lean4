module
public import KneserGonality.Winning

@[expose] public section
namespace KneserGonality
set_option maxHeartbeats 1000000
variable {V W : Type}


/-- The minimum over effective representatives also bounds arbitrary rank-one-or-better divisors. -/
theorem rank_lower (G : Graph V) (D : Divisor V) (h : RankOne G D) :
    dgon G ≤ deg G D := by
  apply (gon_min G).2
  by_cases hv : ∃ x : V, True
  · obtain ⟨x,_⟩ := hv
    obtain ⟨f,hf,_⟩ := h x
    exact ⟨_,hf,rank_move G D f h,conserve G D f⟩
  exact ⟨D,fun x => False.elim (hv ⟨x,trivial⟩),h,rfl⟩

/-- Exact extremizers for both minimizations in the uniform edge scramble. -/
theorem uniform_exact (n : Nat) (hn : 5 ≤ n) :
    let G := KG n
    let S := edgeEggs G
    Scramble G S ∧
      (hitGE G S (choose2 (n-1)) ∧ ∃ H, Hits S H ∧ size G H = choose2 (n-1)) ∧
      (eggGE G S (2 * choose2 (n-2) - 2) ∧ ∃ A, Splits S A ∧ cut G A = 2 * choose2 (n-2) - 2) := by
  let i : Fin n := ⟨0,by omega⟩
  exact ⟨edges_valid _,⟨cover_lower hn,cover i,cover_hits i,cover_size i⟩,edge_lower hn,edge_upper hn⟩

/-- Both invariants at every connected parameter in the two-subset family. -/
theorem all_k2 (n : Nat) (hn : 5 ≤ n) :
    sn (KG n) = answer n ∧ dgon (KG n) = answer n := by
  apply sandwich _ (lower_all hn)
  by_cases h : n = 5
  · subst n
    exact ⟨D₀,petersen_divisor⟩
  · simpa [answer,h] using upper_large (show 6 ≤ n by omega)

theorem petersen : sn (KG 5) = 4 ∧ dgon (KG 5) = 4 := all_k2 5 (by decide)

theorem from_six (n : Nat) (hn : 6 ≤ n) :
    sn (KG n) = choose2 (n-1) ∧ dgon (KG n) = choose2 (n-1) := by
  simpa [answer,show n ≠ 5 by omega] using all_k2 n (by omega)

theorem six : sn (KG 6) = 10 ∧ dgon (KG 6) = 10 := from_six 6 (by decide)
theorem seven : sn (KG 7) = 15 ∧ dgon (KG 7) = 15 := from_six 7 (by decide)

end KneserGonality
