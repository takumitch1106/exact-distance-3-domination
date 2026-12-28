import Grid3Density

/- A public statement using only standard integer, natural and list operations.
   An unselected vertex must have a witness. All selected vertices lie on the board.
   The two conjuncts bound the minimum from below and give an explicit upper witness.
   Neither the hypotheses nor the conclusion use project-specific predicates. -/
theorem grid3_public (n : Nat) :
    (∀ D : List (Int × Int), D.Nodup →
      (∀ u ∈ D, 0 ≤ u.1 ∧ u.1 < (n:Int) ∧ 0 ≤ u.2 ∧ u.2 < (n:Int)) →
      (∀ z : Int × Int, 0 ≤ z.1 → z.1 < (n:Int) → 0 ≤ z.2 → z.2 < (n:Int) →
        z ∉ D → ∃ u ∈ D, (u.1-z.1).natAbs + (u.2-z.2).natAbs = 3) →
      2 * (n*n) ≤ 23 * D.length) ∧
    (∃ D : List (Int × Int), D.Nodup ∧
      (∀ u ∈ D, 0 ≤ u.1 ∧ u.1 < (n:Int) ∧ 0 ≤ u.2 ∧ u.2 < (n:Int)) ∧
      (∀ z : Int × Int, 0 ≤ z.1 → z.1 < (n:Int) → 0 ≤ z.2 → z.2 < (n:Int) →
        z ∉ D → ∃ u ∈ D, (u.1-z.1).natAbs + (u.2-z.2).natAbs = 3) ∧
      23 * D.length ≤ 2 * (n*n) + 368*n) := by
  constructor
  · intro D _ ok h
    apply Grid3.Packing.squareLower (D := D) ok
    intro z hz
    by_cases m : z ∈ D
    · exact Or.inl m
    exact Or.inr (h z hz.1 hz.2.1 hz.2.2.1 hz.2.2.2 m)
  · obtain ⟨k,h⟩ := Grid3.Packing.existsOptimal n
    have bound := (Grid3.Packing.bounds h).2
    obtain ⟨D,nd,ok,cov,e⟩ := h.1
    rw [← e] at bound
    refine ⟨D,nd,ok,?_,bound⟩
    intro z a b c d m
    exact (cov z ⟨a,b,c,d⟩).resolve_left m

#print axioms grid3_public
