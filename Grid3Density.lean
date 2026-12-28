import Grid3Lower
namespace Grid3.Packing
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
def residues : List Int := [0,7,14,21]
theorem tile : ∀ r ∈ List.range 46, ∃ u ∈ mid :: steps,
    (u = mid ∨ dist u mid = 3) ∧ ((r:Int)+u.1+7*u.2)%46 ∈ residues := by decide

def bulk (n : Nat) : V :=
  (List.range n).flatMap (fun y : Nat => (List.range (n/46+1)).flatMap (fun i : Nat =>
    residues.map (fun j => (46*(i:Int)+(j-7*(y:Int))%46,(y:Int)))))
def layers (n : Nat) : List Int := [0,1,2,(n:Int)-1,(n:Int)-2,(n:Int)-3]
def border (n : Nat) : V :=
  (List.range n).flatMap (fun i : Nat => (layers n).flatMap (fun j => [((i:Int),j),(j,(i:Int))]))
def witness (n : Nat) := (square n).filter (fun x => decide (x ∈ bulk n ++ border n))

theorem inBulk {n : Nat} {x : Point} (h : inside n x)
    (p : (x.1+7*x.2)%46 ∈ residues) : x ∈ bulk n := by
  unfold inside at h
  refine List.mem_flatMap.mpr ⟨x.2.toNat,List.mem_range.mpr (by omega),
    List.mem_flatMap.mpr ⟨(x.1/46).toNat,List.mem_range.mpr (by omega),
    List.mem_map.mpr ⟨_,p,?_⟩⟩⟩
  apply Prod.ext <;> simp only <;> omega

theorem witnessMem (n : Nat) (x : Point) :
    x ∈ witness n ↔ inside n x ∧ (x ∈ bulk n ∨ x ∈ border n) := by
  simp [witness,squareMem]

theorem witnessCover (n : Nat) : finiteCover n (witness n) := by
  intro z hz
  by_cases b : z ∈ border n
  · exact Or.inl ((witnessMem _ _).mpr ⟨hz,Or.inr b⟩)
  unfold inside at hz
  have bx : z.1 ∉ layers n := by
    intro k
    exact b (List.mem_flatMap.mpr ⟨z.2.toNat,List.mem_range.mpr (by omega),
      List.mem_flatMap.mpr ⟨_,k,by simp [show (z.2.toNat:Int) = z.2 by omega]⟩⟩)
  have by' : z.2 ∉ layers n := by
    intro k
    exact b (List.mem_flatMap.mpr ⟨z.1.toNat,List.mem_range.mpr (by omega),
      List.mem_flatMap.mpr ⟨_,k,by simp [show (z.1.toNat:Int) = z.1 by omega]⟩⟩)
  simp [layers] at bx by'
  obtain ⟨u,_,d,r⟩ := tile ((z.1+7*z.2)%46).toNat (List.mem_range.mpr (by omega))
  let x : Point := (z.1+u.1,z.2+u.2)
  have h : inside n x := by
    simp [dist,mid,Prod.ext_iff] at d
    simp only [x,inside]; omega
  have a : x ∈ witness n := by
    apply (witnessMem _ _).mpr
    refine ⟨h,Or.inl (inBulk h ?_)⟩
    rw [show (x.1+7*x.2)%46 = (((((z.1+7*z.2)%46).toNat):Int)+u.1+7*u.2)%46 by
      simp only [x]; omega]
    exact r
  rcases d with e|e
  · left; simpa [x,e,mid] using a
  · right; exact ⟨x,a,by simp [dist,mid] at e; simp only [x,dist]; omega⟩

theorem witnessSize (n : Nat) : 23 * (witness n).length ≤ 2 * (n*n) + 368*n := by
  have h := cardBound (witness n) (bulk n ++ border n)
    ((List.filter_sublist _).nodup (squareND n)) (fun _ hx => of_decide_eq_true (List.mem_filter.mp hx).2)
  have a : (bulk n).length = n*((n/46+1)*4) := by
    unfold bulk
    rw [flatLength _ _ ((n/46+1)*4) _,List.length_range]
    intro y
    rw [flatLength _ _ 4 _,List.length_range]
    intro i; simp [residues]
  have b : (border n).length = n*12 := by
    unfold border
    rw [flatLength _ _ 12 _ ,List.length_range]
    intro i; rfl
  rw [List.length_append,a,b] at h
  have k := Nat.mul_le_mul_left n (show 23*((n/46+1)*4) ≤ 2*n+92 by omega)
  rw [Nat.mul_add,← Nat.mul_assoc n 2,Nat.mul_comm n 2,Nat.mul_assoc 2,
    ← Nat.mul_assoc n 23,Nat.mul_comm n 23,Nat.mul_assoc 23] at k
  omega

def feasible (n k : Nat) := ∃ D : V, D.Nodup ∧ (∀ u ∈ D, inside n u) ∧ finiteCover n D ∧ D.length = k
def optimal (n k : Nat) := feasible n k ∧ ∀ r, feasible n r → k ≤ r

theorem existsOptimal (n : Nat) : ∃ k, optimal n k := by
  classical
  have least (k : Nat) (h : feasible n k) : ∃ m, optimal n m := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      by_cases b : ∃ r, r < k ∧ feasible n r
      · obtain ⟨r,l,p⟩ := b
        exact ih r l p
      exact ⟨k,h,fun r p => Nat.le_of_not_gt (fun l => b ⟨r,l,p⟩)⟩
  exact least _ ⟨square n,squareND _,fun _ a => (squareMem _ _).mp a,
    fun _ a => Or.inl ((squareMem _ _).mpr a),rfl⟩

theorem bounds {n k : Nat} (h : optimal n k) :
    2*(n*n) ≤ 23*k ∧ 23*k ≤ 2*(n*n)+368*n := by
  obtain ⟨D,_,ok,cov,e⟩ := h.1
  have a := squareLower ok cov
  rw [e] at a
  have b := h.2 _ ⟨witness n,(List.filter_sublist _).nodup (squareND n),
    fun _ hx => ((witnessMem _ _).mp hx).1,witnessCover _,rfl⟩
  exact ⟨a,Nat.le_trans (Nat.mul_le_mul_left 23 b) (witnessSize n)⟩

theorem densityLimit : ∀ q : Nat, 0 < q → ∃ N : Nat, ∀ n : Nat, N ≤ n →
    (∃ k, optimal n k) ∧ ∀ k, optimal n k →
      2*(n*n) ≤ 23*k ∧ q*(23*k - 2*(n*n)) < 23*(n*n) := by
  intro q _
  refine ⟨16*q+1,fun n hn => ⟨existsOptimal n,fun k hk => ?_⟩⟩
  obtain ⟨a,b⟩ := bounds hk
  refine ⟨a,Nat.lt_of_le_of_lt (Nat.mul_le_mul_left q (show 23*k-2*(n*n) ≤ 368*n by omega)) ?_⟩
  rw [← Nat.mul_assoc,← Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
end Grid3.Packing
#print axioms Grid3.Packing.tile
#print axioms Grid3.Packing.inBulk
#print axioms Grid3.Packing.witnessMem
#print axioms Grid3.Packing.witnessCover
#print axioms Grid3.Packing.witnessSize
#print axioms Grid3.Packing.existsOptimal
#print axioms Grid3.Packing.bounds
#print axioms Grid3.Packing.densityLimit
