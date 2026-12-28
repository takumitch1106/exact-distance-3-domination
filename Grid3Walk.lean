import Grid3Density

/- Ordinary finite square grid. Adjacency uses the four unit moves, with no
   identification of opposite sides. Walks may revisit vertices. -/
namespace Grid3.GridWalk
open Grid3.Packing

def Adj (u v : Point) : Prop :=
  (u.1 = v.1 ∧ (u.2 + 1 = v.2 ∨ u.2 = v.2 + 1)) ∨
  (u.2 = v.2 ∧ (u.1 + 1 = v.1 ∨ u.1 = v.1 + 1))

def Walk (n : Nat) (u z : Point) : Nat → Prop
  | 0 => inside n u ∧ u = z
  | k+1 => inside n u ∧ ∃ v, Adj u v ∧ Walk n v z k

def Shortest (n : Nat) (u z : Point) (k : Nat) :=
  Walk n u z k ∧ ∀ j, Walk n u z j → k ≤ j

variable {n k : Nat} {u z : Point}

theorem walkLower (h : Walk n u z k) : dist u z ≤ k := by
  induction k generalizing u with
  | zero =>
    obtain ⟨_,rfl⟩ := h
    simp [dist]
  | succ k ih =>
    obtain ⟨_,v,a,w⟩ := h
    have m := ih w
    unfold Adj at a
    unfold dist at m ⊢
    omega

theorem stepToward (hu : inside n u) (hz : inside n z) (pos : 0 < dist u z) :
    ∃ v, inside n v ∧ Adj u v ∧ dist v z + 1 = dist u z := by
  unfold inside at hu hz
  unfold dist at pos
  by_cases x : u.1 < z.1
  · refine ⟨(u.1+1,u.2),?_,Or.inr ⟨rfl,Or.inl rfl⟩,?_⟩ <;>
      simp only [inside,dist] <;> omega
  by_cases y : z.1 < u.1
  · refine ⟨(u.1-1,u.2),?_,Or.inr ⟨rfl,Or.inr (by simp)⟩,?_⟩ <;>
      simp only [inside,dist] <;> omega
  by_cases p : u.2 < z.2
  · refine ⟨(u.1,u.2+1),?_,Or.inl ⟨rfl,Or.inl rfl⟩,?_⟩ <;>
      simp only [inside,dist] <;> omega
  refine ⟨(u.1,u.2-1),?_,Or.inl ⟨rfl,Or.inr (by simp)⟩,?_⟩ <;>
    simp only [inside,dist] <;> omega

theorem walkExact (hu : inside n u) (hz : inside n z) (e : dist u z = k) :
    Walk n u z k := by
  induction k generalizing u with
  | zero =>
    unfold dist at e
    exact ⟨hu,Prod.ext (by omega) (by omega)⟩
  | succ k ih =>
    obtain ⟨v,hv,a,m⟩ := stepToward hu hz (by omega)
    exact ⟨hu,v,a,ih hv (by omega)⟩

theorem shortestIff (hu : inside n u) (hz : inside n z) :
    Shortest n u z k ↔ dist u z = k := by
  constructor
  · intro h
    exact Nat.le_antisymm (walkLower h.1) (h.2 _ (walkExact hu hz rfl))
  intro e
  exact ⟨walkExact hu hz e,fun _ w => e ▸ walkLower w⟩

def Admissible (n : Nat) (D : List Point) :=
  D.Nodup ∧ (∀ u ∈ D, inside n u) ∧
    ∀ z, inside n z → z ∉ D → ∃ u ∈ D, Shortest n u z 3

def Minimum (n k : Nat) :=
  (∃ D, Admissible n D ∧ D.length = k) ∧
  ∀ D, Admissible n D → k ≤ D.length

theorem admissibleIff {D : List Point} :
    Admissible n D ↔ D.Nodup ∧ (∀ u ∈ D, inside n u) ∧ finiteCover n D := by
  constructor
  · rintro ⟨nd,ok,h⟩
    refine ⟨nd,ok,fun x hx => ?_⟩
    by_cases m : x ∈ D
    · exact Or.inl m
    obtain ⟨v,hv,a⟩ := h x hx m
    exact Or.inr ⟨v,hv,(shortestIff (ok _ hv) hx).mp a⟩
  rintro ⟨nd,ok,h⟩
  refine ⟨nd,ok,fun x hx m => ?_⟩
  obtain ⟨v,hv,a⟩ := (h x hx).resolve_left m
  exact ⟨v,hv,(shortestIff (ok _ hv) hx).mpr a⟩

theorem minimumIff : Minimum n k ↔ optimal n k := by
  constructor
  · rintro ⟨⟨D,a,e⟩,h⟩
    obtain ⟨nd,ok,c⟩ := admissibleIff.mp a
    refine ⟨⟨D,nd,ok,c,e⟩,?_⟩
    rintro r ⟨T,t,p,q,rfl⟩
    exact h T (admissibleIff.mpr ⟨t,p,q⟩)
  rintro ⟨⟨D,nd,ok,c,e⟩,h⟩
  refine ⟨⟨D,admissibleIff.mpr ⟨nd,ok,c⟩,e⟩,fun T a => ?_⟩
  obtain ⟨t,p,q⟩ := admissibleIff.mp a
  exact h _ ⟨T,t,p,q,rfl⟩

theorem graphBounds (n : Nat) : (∃ k, Minimum n k) ∧
    ∀ k, Minimum n k → 2*(n*n) ≤ 23*k ∧ 23*k ≤ 2*(n*n)+368*n := by
  obtain ⟨k,h⟩ := existsOptimal n
  exact ⟨⟨k,minimumIff.mpr h⟩,fun _ a => bounds (minimumIff.mp a)⟩

theorem graphLimit (q n : Nat) (hn : 16*q+1 ≤ n) :
    (∃ k, Minimum n k) ∧ ∀ k, Minimum n k →
    2*(n*n) ≤ 23*k ∧ q*(23*k - 2*(n*n)) < 23*(n*n) := by
  refine ⟨(graphBounds n).1,fun k h => ?_⟩
  obtain ⟨a,b⟩ := (graphBounds n).2 k h
  refine ⟨a,Nat.lt_of_le_of_lt (Nat.mul_le_mul_left q (show 23*k-2*(n*n) ≤ 368*n by omega)) ?_⟩
  rw [← Nat.mul_assoc,← Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)

end Grid3.GridWalk
#print axioms Grid3.GridWalk.walkLower
#print axioms Grid3.GridWalk.stepToward
#print axioms Grid3.GridWalk.walkExact
#print axioms Grid3.GridWalk.shortestIff
#print axioms Grid3.GridWalk.admissibleIff
#print axioms Grid3.GridWalk.minimumIff
#print axioms Grid3.GridWalk.graphBounds
#print axioms Grid3.GridWalk.graphLimit
