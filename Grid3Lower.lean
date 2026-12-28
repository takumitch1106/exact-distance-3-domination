import Std
/-!
Grid3 — finite square lower bound for exact-distance 3 domination.
Run with Lean 4.16.0: lean Grid3Lower.lean. No Mathlib needed.
Units in the allocation ledger are half-units of overlap.
-/
namespace Grid3

def total {α : Type} (xs : List α) (f : α → Nat) : Nat :=
  match xs with
  | [] => 0
  | x :: tail => f x + total tail f

-- At one site, hits lists the numbers of sphere witnesses in each component.
structure Site where
  selected : Nat
  hits : List Nat
  binary : selected ≤ 1
  covered : 1 ≤ selected + total hits id

def occupied (x : Nat) := min x 1
def within (s : Site) := total s.hits (fun x => x - 1)
def groups (s : Site) := total s.hits occupied
def cross (s : Site) := groups s - 1
def extra (s : Site) := min s.selected (groups s)
def incidences (s : Site) := s.selected + total s.hits id

theorem splitCounts (xs : List Nat) :
    total xs id = total xs (fun x => x - 1) + total xs occupied ∧
    (total xs id = 0 ↔ total xs occupied = 0) := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [total, id_eq]
    rw [show occupied x = min x 1 from rfl]
    omega

theorem siteIdentity (s : Site) :
    incidences s = 1 + within s + cross s + extra s := by
  have h := splitCounts s.hits
  have hb := s.binary
  have hc := s.covered
  unfold incidences within cross extra groups
  omega

theorem overlapIdentity (ss : List Site) :
    total ss incidences = ss.length + total ss within + total ss cross + total ss extra := by
  induction ss with
  | nil => simp [total]
  | cons s ss ih =>
    simp only [total, List.length_cons]
    have := siteIdentity s
    omega

-- Rule 2: no more than one half-unit per covering component.
theorem sharedCapacity (r requests : Nat) (hr : 2 ≤ r) (hx : requests ≤ r) :
    requests ≤ 2 * (r - 1) := by omega

structure Component where
  a : Nat -- marks
  b : Nat -- other vertices
  w : Nat -- internal loss
  e : Nat -- excess over twice the number of tree edges
  h : Nat -- diagonal requests
  nonempty : 1 ≤ a + b
  base : w + 2 = 2 * (a + b) + e
  matching : 4 * h ≤ e
  endpoints : a ≤ b
  -- Geometric input, still to be derived from the grid.
  chains : 0 < a → 2 ≤ e ∨ (a + 2 ≤ b ∧ (e = 0 → 2 * a + 4 ≤ b))

def size (c : Component) := c.a + c.b
def loss (c : Component) := c.w
def need (c : Component) := 3 * size c - 2 * c.w
def capacity (c : Component) := 2 * c.a + 3 * c.h

theorem deficient (c : Component) (hd : 0 < need c) :
    size c ≤ 3 ∧ need c ≤ 3 ∧ (size c = 3 → c.w = 4) := by
  have := c.base
  have hn := c.nonempty
  unfold need size at *
  omega

theorem jointBudget (c : Component) :
    3 * size c + capacity c ≤ 2 * loss c + need c := by
  have h1 := c.base
  have h2 := c.matching
  have h3 := c.endpoints
  have h4 := c.chains
  unfold capacity loss need size
  omega

theorem noDoubleRole (c : Component) (hd : 0 < need c) :
    c.a = 0 ∧ c.h = 0 := by
  have hb := jointBudget c
  unfold capacity loss need at *
  omega

theorem sumBudget (cs : List Component) :
    3 * total cs size + total cs capacity ≤ 2 * total cs loss + total cs need := by
  induction cs with
  | nil => simp [total]
  | cons c cs ih =>
    simp only [total]
    have := jointBudget c
    omega

-- Abstract certificate. The grid-to-certificate construction remains open in Lean.
theorem density (ss : List Site) (cs : List Component)
    (count : total ss incidences = 13 * total cs size)
    (agree : total ss within = total cs loss)
    (allocation : total cs need ≤ total cs capacity +
      2 * total ss cross + 2 * total ss extra) :
    2 * ss.length ≤ 23 * total cs size := by
  have h1 := overlapIdentity ss
  have h2 := sumBudget cs
  omega


-- Local lattice geometry. The orientation has been normalized by symmetry.
abbrev Point := Int × Int
def dist (u v : Point) := (u.1 - v.1).natAbs + (u.2 - v.2).natAbs
abbrev edge (u v : Point) := dist u v = 2 ∨ dist u v = 4
def coveredAt (D : Point → Prop) (z : Point) :=
  D z ∨ ∃ u, D u ∧ dist u z = 3

theorem witnessEdge (v z u : Point) (hn : dist v z = 1) (hw : dist u z = 3) :
    edge v u := by
  unfold edge dist at *
  omega

def leftEnd : Point := (-1,0)
def rightEnd : Point := (1,0)
def mid : Point := (0,0)
def q : Point := (0,4)
abbrev inPair (x : Point) := x = leftEnd ∨ x = rightEnd
abbrev ringPair (z : Point) := dist leftEnd z = 3 ∨ dist rightEnd z = 3
def shared (D : Point → Prop) (z : Point) :=
  ringPair z ∧ ∃ u, D u ∧ ¬ inPair u ∧ dist u z = 3

structure Exceptional (D : Point → Prop) : Prop where
  left : D leftEnd
  right : D rightEnd
  isolate : ∀ u, D u → (edge leftEnd u ∨ edge rightEnd u) → inPair u
  clean : ∀ u, D u → ¬ ringPair u
  scarce : ∀ z t, shared D z → shared D t → z = t

variable {D : Point → Prop}

theorem midForced (A : Exceptional D) (H : coveredAt D mid) : D mid := by
  rcases H with h | ⟨u,hu,hw⟩
  · exact h
  · have hi := A.isolate u hu (Or.inl (witnessEdge leftEnd mid u (by decide) hw))
    rcases hi with rfl | rfl <;> exfalso <;> revert hw <;> decide

theorem onlyTwo (A : Exceptional D) (u : Point) (hu : D u) (he : edge mid u) :
    u = q ∨ u = (0,-4) := by
  have h := A.clean u hu
  simp only [edge, dist, mid, ringPair, leftEnd, rightEnd, q, Prod.ext_iff] at *
  omega

theorem bothForced (A : Exceptional D) (hp : coveredAt D (0,1))
    (hm : coveredAt D (0,-1)) : D q ∧ D (0,-4) := by
  constructor
  · rcases hp with h | ⟨u,hu,hw⟩
    · exact False.elim ((by decide : ¬ inPair (0,1)) (A.isolate _ h (by decide)))
    · rcases onlyTwo A u hu (witnessEdge mid (0,1) u (by decide) hw) with rfl | rfl
      · exact hu
      · exact False.elim ((by decide : dist (0,-4) (0,1) ≠ 3) hw)
  · rcases hm with h | ⟨u,hu,hw⟩
    · exact False.elim ((by decide : ¬ inPair (0,-1)) (A.isolate _ h (by decide)))
    · rcases onlyTwo A u hu (witnessEdge mid (0,-1) u (by decide) hw) with rfl | rfl
      · exact False.elim ((by decide : dist q (0,-1) ≠ 3) hw)
      · exact hu

theorem topForbidden (A : Exceptional D) : ¬ D (0,5) := by
  intro ht
  have h := A.scarce (0,2) (1,3)
    ⟨by decide, (0,5), ht, by decide, by decide⟩
    ⟨by decide, (0,5), ht, by decide, by decide⟩
  exact (by decide : (0,2) ≠ ((1,3) : Point)) h

theorem noSingle (A : Exceptional D) (u : Point) (hu : D u)
    (hl : dist u (-1,4) = 3) (hr : dist u (1,4) = 3) (ht : dist u (0,5) = 3) :
    False := by
  have h := A.clean u hu
  simp only [ringPair, leftEnd, rightEnd, dist] at *
  omega

def adjacent (D : Point → Prop) (p : Point) := D p ∧ edge q p
def degreeThree (D : Point → Prop) :=
  D q ∧ ∃ u v, adjacent D mid ∧ adjacent D u ∧ adjacent D v ∧
      mid ≠ u ∧ mid ≠ v ∧ u ≠ v

theorem degreeQ (A : Exceptional D) (H : ∀ z, coveredAt D z) : degreeThree D := by
  have hq := (bothForced A (H _) (H _)).1
  have mp : adjacent D mid := ⟨midForced A (H _), by decide⟩
  have witness : ∀ z, dist q z = 1 → dist mid z ≠ 3 → ¬ D z →
      ∃ u, adjacent D u ∧ mid ≠ u ∧ dist u z = 3 := by
    intro z hz hm hd
    rcases H z with h | ⟨u,hu,hw⟩
    · exact False.elim (hd h)
    · exact ⟨u, ⟨hu, witnessEdge q z u hz hw⟩, fun he => hm (he.symm ▸ hw), hw⟩
  obtain ⟨u, au, mu, lu⟩ := witness (-1,4) (by decide) (by decide)
    (fun h => (by decide : ¬ inPair (-1,4)) (A.isolate _ h (by decide)))
  obtain ⟨v, av, mv, rv⟩ := witness (1,4) (by decide) (by decide)
    (fun h => (by decide : ¬ inPair (1,4)) (A.isolate _ h (by decide)))
  obtain ⟨t, atp, mt, tt⟩ := witness (0,5) (by decide) (by decide) (topForbidden A)
  by_cases h : u = v
  · subst v
    exact ⟨hq, u, t, mp, au, atp, mu, mt, fun he =>
      noSingle A u au.1 lu rv (he.symm ▸ tt)⟩
  · exact ⟨hq, u, v, mp, au, av, mu, mv, h⟩

-- A second mark in the perpendicular direction would require (4,3).
theorem noTurn (A : Exceptional D) : ¬ D (4,3) := by
  intro hd
  have h := A.scarce (1,3) (2,2)
    ⟨by decide, (4,3), hd, by decide, by decide⟩
    ⟨by decide, (4,3), hd, by decide, by decide⟩
  exact (by decide : (1,3) ≠ ((2,2) : Point)) h

-- Generic double-counting lemmas. Rows and columns may have different types.
theorem plusTotal {α : Type} (l : List α) (f g : α → Nat) :
    total l (fun x => f x + g x) = total l f + total l g := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [total]; omega

theorem swapTotal {α β : Type} (l : List α) (r : List β) (f : α → β → Nat) :
    total l (fun x => total r (f x)) = total r (fun y => total l (fun x => f x y)) := by
  induction l with
  | nil =>
    simp only [total]
    induction r with
    | nil => rfl
    | cons y ys ih => simp only [total]; omega
  | cons x xs ih =>
    simp only [total]
    rw [ih, plusTotal]

theorem monoTotal {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x ≤ g x) : total l f ≤ total l g := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    exact Nat.add_le_add (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

theorem twice {α : Type} (l : List α) (f : α → Nat) :
    total l (fun x => 2 * f x) = 2 * total l f := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [total]; omega

-- Use indices so that two components with equal numerical statistics
-- can have different incoming/outgoing payments.
def ledger {α β : Type} (donors : List α) (receivers : List β)
    (pay : α → β → Nat) (budget : α → Nat) :=
  ∀ x ∈ donors, total receivers (pay x) ≤ budget x

theorem paidBound {α β : Type} (l : List α) (r : List β)
    (pay : α → β → Nat) (limit : α → Nat) (ok : ledger l r pay limit) :
    total r (fun y => total l (fun x => pay x y)) ≤ total l limit := by
  rw [← swapTotal l r pay]
  exact monoTotal l _ _ ok

theorem totalMap {α β : Type} (l : List α) (f : α → β) (g : β → Nat) :
    total (l.map f) g = total l (fun x => g (f x)) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, total, ih]

-- Three payment matrices in half-units. One row per donor, one column
-- per component. Local row and column constraints imply global allocation.
theorem certifiedDensity {I J : Type} (sites : List I) (comps : List J)
    (s : I → Site) (c : J → Component)
    (p : J → J → Nat) (u v : I → J → Nat)
    (count : total (sites.map s) incidences = 13 * total (comps.map c) size)
    (agree : total (sites.map s) within = total (comps.map c) loss)
    (hp : ledger comps comps p (fun j => capacity (c j)))
    (hu : ledger sites comps u (fun i => 2 * cross (s i)))
    (hv : ledger sites comps v (fun i => 2 * extra (s i)))
    (funded : ∀ j ∈ comps, need (c j) ≤ total comps (fun k => p k j) +
        total sites (fun i => u i j) + total sites (fun i => v i j)) :
    2 * sites.length ≤ 23 * total (comps.map c) size := by
  have h := monoTotal comps _ _ funded
  rw [plusTotal, plusTotal] at h
  have x := paidBound comps comps p _ hp
  have y := paidBound sites comps u _ hu
  have z := paidBound sites comps v _ hv
  rw [twice] at y z
  rw [← List.length_map (f := s)]
  apply density _ _ count agree
  simp only [totalMap]
  omega


namespace Packing
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

def shift (x u : Point) : Point := (x.1 + u.1, x.2 + u.2)
def rel (x y : Point) : Point := (y.1 - x.1, y.2 - x.2)
def steps : List Point := [(-3,0),(-2,-1),(-2,1),(-1,-2),(-1,2),(0,-3),
  (0,3),(1,-2),(1,2),(2,-1),(2,1),(3,0)]
def near : List Point := [(-2,0),(-1,-1),(-1,1),(0,-2),(0,2),(1,-1),(1,1),(2,0),
  (-4,0),(-3,-1),(-3,1),(-2,-2),(-2,2),(-1,-3),(-1,3),(0,-4),(0,4),
  (1,-3),(1,3),(2,-2),(2,2),(3,-1),(3,1),(4,0)]
abbrev diag (x y : Point) := (x.1 - y.1).natAbs = 1 ∧ (x.2 - y.2).natAbs = 1
def out (d : Point) := steps.filter (fun u => decide (dist d u ≠ 3))

theorem table : ∀ d ∈ near, (out d).length ≤ 10 ∧
    (diag mid d → (out d).length ≤ 6) := by decide

def box : List Int := [-4,-3,-2,-1,0,1,2,3,4]
theorem bound (x : Int) (h : x.natAbs ≤ 4) : x ∈ box := by
  simp [box]
  omega
theorem lookup : ∀ i ∈ box, ∀ j ∈ box,
    (i.natAbs + j.natAbs = 3 → (i,j) ∈ steps) ∧
    (i.natAbs + j.natAbs = 2 ∨ i.natAbs + j.natAbs = 4 → (i,j) ∈ near) := by decide
theorem stepOf (x z : Point) (hz : dist x z = 3) : rel x z ∈ steps := by
  unfold dist at hz
  exact (lookup (z.1-x.1) (bound _ (by omega)) (z.2-x.2) (bound _ (by omega))).1 (by omega)

theorem nearOf (x y : Point) (hy : edge x y) : rel x y ∈ near := by
  unfold edge dist at hy
  exact (lookup (y.1-x.1) (bound _ (by omega)) (y.2-x.2) (bound _ (by omega))).2 (by omega)

theorem back (x z : Point) : shift x (rel x z) = z := by
  simp [shift, rel, Prod.ext_iff] <;> omega

theorem commonShift (x y z : Point) :
    dist (rel x y) (rel x z) = dist y z := by
  unfold rel dist
  dsimp
  rw [show y.1 - x.1 - (z.1 - x.1) = y.1 - z.1 by omega,
      show y.2 - x.2 - (z.2 - x.2) = y.2 - z.2 by omega]

def fresh (x y : Point) := (out (rel x y)).map (shift x)
theorem freshBound (x y : Point) (h : edge x y) : (fresh x y).length ≤ 10 := by
  rw [fresh, List.length_map]
  exact (table _ (nearOf _ _ h)).1

theorem diagBound (x y : Point) (h : diag x y) : (fresh x y).length ≤ 6 := by
  have he : edge x y := Or.inl (by simp [dist, h.1, h.2])
  rw [fresh, List.length_map]
  apply (table _ (nearOf _ _ he)).2
  simp only [diag, mid, rel] at *
  omega

theorem inFresh (x y z : Point) (hx : dist x z = 3) (hy : dist y z ≠ 3) :
    z ∈ fresh x y := by
  apply List.mem_map.mpr
  exact ⟨rel x z, List.mem_filter.mpr ⟨stepOf _ _ hx, by simp [commonShift, hy]⟩, back x z⟩


-- N = 0 gives the plane. For positive N we project both coordinates.
-- Rings and edges are defined by projecting planar steps (including seam crossings).
def proj (N : Int) (p : Point) : Point := (p.1 % N, p.2 % N)
def hit (N : Int) (p z : Point) := ∃ u, dist p u = 3 ∧ proj N u = z
def linked (N : Int) (x y : Point) := ∃ u, edge x u ∧ proj N u = proj N y
def diagonal (N : Int) (x y : Point) := ∃ u, diag x u ∧ proj N u = proj N y

theorem congrShift {N : Int} {x y : Point} (h : proj N x = proj N y) (v : Point) :
    proj N (shift x v) = proj N (shift y v) := by
  simp only [proj, Prod.mk.injEq] at h
  simp only [proj, shift, Prod.mk.injEq]
  constructor
  · rw [Int.add_emod, Int.add_emod y.1, h.1]
  · rw [Int.add_emod, Int.add_emod y.2, h.2]

theorem diagonalRev {N : Int} {x y : Point} (h : diagonal N x y) : diagonal N y x := by
  obtain ⟨u,d,e⟩ := h
  refine ⟨shift y (rel u x), ?_, ?_⟩
  · simp only [diag, shift, rel] at *
    omega
  · rw [← congrShift e, back]

variable {N : Int}
-- A block partition records the specified matching, with remaining singletons.
inductive Block (N : Int) where
  | one (x : Point)
  | two (x y : Point) (h : diagonal N x y)

def pts : Block N → List Point
  | .one x => [x]
  | .two x y _ => [x,y]
def charge : Block N → Nat
  | .one _ => 10
  | .two _ _ _ => 16
def pairs : Block N → Nat
  | .one _ => 0
  | .two _ _ _ => 1

def seen (N : Int) (l : List Point) (x : Point) := ∀ z, hit N x z → z ∈ l
theorem keep {l : List Point} {x : Point} (h : seen N l x) (u : List Point) :
    seen N (l ++ u) x := fun z hz => List.mem_append.mpr (Or.inl (h z hz))


theorem addOne {l : List Point} {x y u : Point} (hy : seen N l y)
    (eq : proj N u = proj N y) :
    seen N (l ++ (fresh x u).map (proj N)) x := by
  rintro z ⟨w,hw,rfl⟩
  by_cases h : dist u w = 3
  · apply List.mem_append.mpr
    left
    apply hy
    refine ⟨shift y (rel u w), ?_, ?_⟩
    · simp only [dist,shift,rel] at *
      omega
    · rw [← congrShift eq, back]
  · exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨w,inFresh _ _ _ hw h,rfl⟩))

theorem extendBlock (b : Block N) (l : List Point) (x : Point) (hx : x ∈ pts b)
    (u : List Point) (hu : seen N (l ++ u) x) (n : Nat) (hn : u.length ≤ 10 + n) :
    ∃ v : List Point, v.length ≤ charge b + n ∧ ∀ y ∈ pts b, seen N (l ++ v) y := by
  cases b with
  | one p =>
    simp [pts] at hx
    subst x
    exact ⟨u, hn, by simpa [pts] using hu⟩
  | two p r hd =>
    simp [pts] at hx
    rcases hx with rfl | rfl
    · obtain ⟨w,rev,hw⟩ := diagonalRev hd
      refine ⟨u ++ (fresh r w).map (proj N), ?_, ?_⟩
      · simp only [List.length_append, List.length_map, charge]
        have := diagBound _ _ rev
        omega
      · rw [← List.append_assoc]
        simp only [pts, List.mem_cons, List.not_mem_nil, or_false]
        rintro y (rfl | rfl)
        · exact keep hu _
        · exact addOne hu hw
    · obtain ⟨w,hd,hw⟩ := hd
      refine ⟨u ++ (fresh p w).map (proj N), ?_, ?_⟩
      · simp only [List.length_append, List.length_map, charge]
        have := diagBound _ _ hd
        omega
      · rw [← List.append_assoc]
        simp only [pts, List.mem_cons, List.not_mem_nil, or_false]
        rintro y (rfl | rfl)
        · exact addOne hu hw
        · exact keep hu _

-- Cut definition, with no ordering of the blocks assumed.
def Connected (N : Int) (C : List Point) :=
  ∀ P : Point → Prop, (∃ x ∈ C, P x) → (∃ x ∈ C, ¬ P x) →
    ∃ x ∈ C, ¬ P x ∧ ∃ y ∈ C, P y ∧ linked N x y

theorem totalAppend (s t : List (Block N)) (f : Block N → Nat) :
    total (s ++ t) f = total s f + total t f := by
  induction s with
  | nil => simp [total]
  | cons x xs ih => simp [total, ih, Nat.add_assoc]

theorem grow (C : List Point) (conn : Connected N C) (todo : List (Block N)) (l : List Point)
    (start : ∃ x ∈ C, seen N l x)
    (remain : ∀ x ∈ C, ¬ seen N l x → x ∈ todo.flatMap pts) :
    ∃ k : List Point, k.length ≤ l.length + total todo charge ∧ ∀ x ∈ C, seen N k x := by
  classical
  by_cases done : ∀ x ∈ C, seen N l x
  · exact ⟨l, by omega, done⟩
  have miss : ∃ x ∈ C, ¬ seen N l x := by
    apply Classical.byContradiction; intro hn
    exact done (fun x hx => Classical.byContradiction (fun h => hn ⟨x,hx,h⟩))
  obtain ⟨x,hx,no, y,_,sy,he⟩ := conn (seen N l) start miss
  obtain ⟨b,hb,hxb⟩ := List.mem_flatMap.mp (remain x hx no)
  obtain ⟨s,t,eq⟩ := List.append_of_mem hb
  have smaller : (s ++ t).length < todo.length := by rw [eq]; simp <;> omega
  obtain ⟨w,hw,eqw⟩ := he
  obtain ⟨v,hv,sv⟩ := extendBlock b l x hxb ((fresh x w).map (proj N)) (addOne sy eqw) 0
    (by rw [List.length_map]; exact freshBound _ _ hw)
  have rem : ∀ z ∈ C, ¬ seen N (l ++ v) z → z ∈ (s ++ t).flatMap pts := by
    intro z hz h
    have m := remain z hz (fun g => h (keep g _))
    rw [eq] at m
    simp only [List.flatMap_append, List.flatMap_cons, List.mem_append] at m ⊢
    rcases m with a | a | a
    · exact Or.inl a
    · exact False.elim (h (sv z a))
    · exact Or.inr a
  obtain ⟨k,hk,sk⟩ := grow C conn (s ++ t) (l ++ v) ⟨x,hx,sv x hxb⟩ rem
  refine ⟨k, ?_, sk⟩
  rw [eq]
  simp only [List.length_append,totalAppend,total] at hk ⊢
  omega
termination_by todo.length
decreasing_by exact smaller

theorem startCover (b : Block N) (bs : List (Block N)) (hc : Connected N ((b :: bs).flatMap pts)) :
    ∃ k : List Point, k.length ≤ total (b :: bs) charge + 2 ∧
      ∀ x ∈ (b :: bs).flatMap pts, seen N k x := by
  have ne : ∃ x, x ∈ pts b := by cases b <;> simp [pts]
  obtain ⟨x,hx⟩ := ne
  have init : seen N ([] ++ steps.map (fun v => proj N (shift x v))) x :=
    by
      rintro z ⟨w,hw,rfl⟩
      exact List.mem_map.mpr ⟨rel x w,stepOf _ _ hw,congrArg (proj N) (back _ _)⟩
  obtain ⟨v,hv,sv⟩ := extendBlock b [] x hx _ init 2 (by rw [List.length_map]; decide)
  simp only [List.nil_append] at sv
  have m : x ∈ (b :: bs).flatMap pts := List.mem_flatMap.mpr ⟨b,by simp,hx⟩
  have rem : ∀ z ∈ (b :: bs).flatMap pts, ¬ seen N v z → z ∈ bs.flatMap pts := by
    intro z hz hn
    rw [List.flatMap_cons, List.mem_append] at hz
    exact hz.resolve_left (fun g => hn (sv z g))
  obtain ⟨k,hk,sk⟩ := grow _ hc bs v ⟨x,m,sv x hx⟩ rem
  exact ⟨k,by simp only [total]; omega,sk⟩

theorem cardBound (xs ys : List Point) (nd : xs.Nodup) (sub : ∀ x ∈ xs, x ∈ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    have h := sub x (by simp)
    have hx := List.nodup_cons.mp nd
    have b := ih (ys.erase x) hx.2 (by
      intro z hz
      have ne : z ≠ x := by intro eq; subst z; exact hx.1 hz
      exact (List.mem_erase_of_ne ne).mpr (sub _ (by simp [hz])))
    rw [List.length_erase_of_mem h] at b
    have hp : 0 < ys.length := by cases ys <;> simp_all
    simp only [List.length_cons]
    omega

theorem costs (bs : List (Block N)) :
    total bs charge + 4 * total bs pairs = 10 * (bs.flatMap pts).length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simp only [total, charge, pairs, List.flatMap_cons, List.length_append, pts,
      List.length_cons, List.length_nil] <;> omega

def RingUnion (N : Int) (C R : List Point) := R.Nodup ∧ ∀ z, z ∈ R ↔ ∃ x ∈ C, hit N x z

theorem matchingBound (bs : List (Block N)) (R : List Point)
    (hc : Connected N (bs.flatMap pts)) (hr : RingUnion N (bs.flatMap pts) R) :
    R.length + 4 * total bs pairs ≤ 10 * (bs.flatMap pts).length + 2 := by
  have cost := costs bs
  cases bs with
  | nil =>
    have hn : R = [] := by
      cases R with
      | nil => rfl
      | cons z zs => have := (hr.2 z).mp (by simp); simp at this
    subst R
    simp [total]
  | cons b bs =>
    obtain ⟨k,hk,sk⟩ := startCover b bs hc
    have h := cardBound R k hr.1 (by
      intro z hz
      obtain ⟨x,hx,hw⟩ := (hr.2 z).mp hz
      exact sk x hx z hw)
    omega

-- The order of C need not follow either a spanning tree or the matching.
def Partition (C : List Point) (bs : List (Block N)) :=
  C.Nodup ∧ (bs.flatMap pts).Perm C

theorem partitionBound (C R : List Point) (bs : List (Block N))
    (hc : Connected N C) (hr : RingUnion N C R) (part : Partition C bs) :
    R.length + 4 * total bs pairs ≤ 10 * C.length + 2 := by
  have p := part.2
  have cc : Connected N (bs.flatMap pts) := by
    simpa only [Connected, p.mem_iff] using hc
  have rr : RingUnion N (bs.flatMap pts) R := by
    simpa only [RingUnion, p.mem_iff] using hr
  simpa only [p.length_eq] using matchingBound bs R cc rr

def internalLoss (C R : List Point) := 12 * C.length - R.length
def excess (C R : List Point) := internalLoss C R - 2 * (C.length - 1)

theorem strengthened (C R : List Point) (bs : List (Block N))
    (ne : 0 < C.length) (hc : Connected N C) (hr : RingUnion N C R)
    (part : Partition C bs) :
    2 * (C.length - 1) + 4 * total bs pairs ≤ internalLoss C R ∧
    4 * total bs pairs ≤ excess C R := by
  have := partitionBound C R bs hc hr part
  unfold excess internalLoss
  omega

theorem baseline (C R : List Point) (nd : C.Nodup) (hc : Connected N C)
    (hr : RingUnion N C R) : 2 * (C.length - 1) ≤ internalLoss C R := by
  have eq : (C.map (@Block.one N)).flatMap pts = C := by
    clear nd hc hr
    induction C with
    | nil => rfl
    | cons p ps ih => simp [pts, ih]
  have part : Partition C (C.map (@Block.one N)) := ⟨nd, by rw [eq]⟩
  have := partitionBound _ _ _ hc hr part
  unfold internalLoss
  omega

-- Bridge to the earlier joint-budget proof. No base or matching hypotheses.
def ofGeometry (C R : List Point) (bs : List (Block N)) (a b : Nat)
    (ne : 0 < C.length) (hc : Connected N C) (hr : RingUnion N C R)
    (part : Partition C bs) (sz : C.length = a + b) (ends : a ≤ b)
    (chain : 0 < a → 2 ≤ excess C R ∨
      (a + 2 ≤ b ∧ (excess C R = 0 → 2 * a + 4 ≤ b))) : Component where
  a := a
  b := b
  w := internalLoss C R
  e := excess C R
  h := total bs pairs
  nonempty := by omega
  base := by
    have := baseline C R part.1 hc hr
    unfold excess
    omega
  matching := (strengthened C R bs ne hc hr part).2
  endpoints := ends
  chains := chain

theorem geometricBudget (C R : List Point) (bs : List (Block N)) (a b : Nat)
    (ne : 0 < C.length) (hc : Connected N C) (hr : RingUnion N C R)
    (part : Partition C bs) (sz : C.length = a + b) (ends : a ≤ b)
    (chain : 0 < a → 2 ≤ excess C R ∨
      (a + 2 ≤ b ∧ (excess C R = 0 → 2 * a + 4 ≤ b))) :
    3 * (a+b) + (2*a + 3*total bs pairs) ≤
    2 * internalLoss C R + (3 * (a+b) - 2 * internalLoss C R) :=
  jointBudget (ofGeometry C R bs a b ne hc hr part sz ends chain)


-- Two regressions crossing a seam of a 32 by 32 torus.
theorem seamDiagonal : diagonal 32 (31,31) (0,0) :=
  ⟨(32,32), by decide, by decide⟩
theorem seamHit : hit 32 (31,0) (2,0) :=
  ⟨(34,0), by decide, by decide⟩

end Packing
end Grid3

-- Order
namespace Grid3.Packing
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
variable {N : Int}
abbrev V := List Point
-- The head enters last. Every later entry in the list is already present.
inductive Built (N : Int) : V → Prop
  | seed (x : Point) : Built N [x]
  | step {x : Point} {xs : V} (h : Built N xs) (join : ∃ y ∈ xs, linked N x y) :
      Built N (x :: xs)

theorem finishOrder (C : V) (conn : Connected N C) (todo xs : V)
    (p : (todo ++ xs).Perm C) (nd : C.Nodup) (h : Built N xs)
    (ne : ∃ x ∈ xs, True) (P : V → Prop) (init : P xs)
    (step : ∀ x l, P l → P (x :: l)) :
    ∃ l, l.Perm C ∧ Built N l ∧ P l := by
  by_cases ht : todo = []
  · subst todo
    exact ⟨xs, by simpa using p,h,init⟩
  have m : ∃ x ∈ C, x ∉ xs := by
    obtain ⟨z,zs,hz⟩ := List.exists_cons_of_ne_nil ht
    rw [hz, List.cons_append] at p
    have hf := List.nodup_cons.mp (p.nodup_iff.mpr nd)
    exact ⟨z,p.mem_iff.mp (by simp), fun hx => hf.1 (List.mem_append.mpr (Or.inr hx))⟩
  obtain ⟨z,hz,_⟩ := ne
  obtain ⟨x,hx,nx,y,_,hy,he⟩ := conn (fun u => u ∈ xs)
    ⟨z,p.mem_iff.mp (List.mem_append.mpr (Or.inr hz)),hz⟩ m
  obtain ⟨s,t,eq⟩ := List.append_of_mem ((List.mem_append.mp (p.mem_iff.mpr hx)).resolve_right nx)
  have dec : (s ++ t).length < todo.length := by rw [eq]; simp
  have pp : ((s ++ t) ++ x :: xs).Perm C := by
    rw [eq, List.append_assoc, List.cons_append] at p
    rw [List.append_assoc]
    exact (List.Perm.append_left s List.perm_middle).trans p
  exact finishOrder C conn (s ++ t) (x :: xs) pp nd (.step h ⟨y,hy,he⟩)
    ⟨x,by simp,trivial⟩ P (step _ _ init) step
termination_by todo.length
decreasing_by exact dec

def both (d e : Point) := (out d).filter (fun u => decide (dist e u ≠ 3))
def opposed (d e : Point) := d.1 + e.1 = 0 ∧ d.2 + e.2 = 0 ∧
    (d.1.natAbs = 4 ∨ d.2.natAbs = 4)
instance (d e : Point) : Decidable (opposed d e) := by unfold opposed; infer_instance
theorem twoTable : ∀ d ∈ near, ∀ e ∈ near, d ≠ e →
    (both d e).length ≤ 9 ∧ (opposed d e → (both d e).length ≤ 8) := by decide

def Antipodal (N : Int) (x y z : Point) :=
  ∃ u v, edge x u ∧ edge x v ∧ proj N u = proj N y ∧ proj N v = proj N z ∧
    opposed (rel x u) (rel x v)

theorem oldHit {l : V} {u y z : Point} (s : seen N l y)
    (eq : proj N u = proj N y) (h : dist u z = 3) : proj N z ∈ l := by
  apply s
  refine ⟨shift y (rel u z), ?_, ?_⟩
  · simp only [dist,shift,rel] at *
    omega
  · rw [← congrShift eq, back]

theorem addTwo {l : V} {x y z u v : Point} (sy : seen N l y) (sz : seen N l z)
    (hu : proj N u = proj N y) (hv : proj N v = proj N z) :
    seen N (l ++ (both (rel x u) (rel x v)).map (fun d => proj N (shift x d))) x := by
  rintro _ ⟨w,hw,rfl⟩
  apply List.mem_append.mpr
  by_cases h : dist u w = 3
  · exact Or.inl (oldHit sy hu h)
  by_cases k : dist v w = 3
  · exact Or.inl (oldHit sz hv k)
  exact Or.inr (List.mem_map.mpr ⟨rel x w, by simp [both,out,stepOf _ _ hw,commonShift,h,k], by rw [back]⟩)

end Grid3.Packing

-- Thin
namespace Grid3.Packing
set_option maxHeartbeats 1200000
variable {N : Int}
abbrev Reln := Point → Point → Prop
def Thin (E : Reln) : V → Prop
  | [] => True
  | x :: xs => Thin E xs ∧ ∀ y ∈ xs, ∀ z ∈ xs, E x y → E x z → y = z

def Saving (N : Int) (C : V) (E : Reln) (r : Nat) :=
  ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, E x y → E x z → y ≠ z →
    ∃ u v, proj N u = proj N y ∧ proj N v = proj N z ∧
      (both (rel x u) (rel x v)).length + r ≤ 10

theorem saveOne {C : V} (canon : ∀ y ∈ C, proj N y = y) :
    Saving N C (linked N) 1 := by
  rintro x _ y hy z hz ⟨u,eu,hu⟩ ⟨v,ev,hv⟩ ne
  have neq : rel x u ≠ rel x v := by
    intro h
    have eq := congrArg (shift x) h
    rw [back,back] at eq
    exact ne ((canon y hy).symm.trans (hu.symm.trans ((congrArg _ eq).trans (hv.trans (canon z hz)))))
  have := (twoTable _ (nearOf _ _ eu) _ (nearOf _ _ ev) neq).1
  exact ⟨u,v,hu,hv,by omega⟩

def Straight (N : Int) (C : V) (E : Reln) :=
  ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, E x y → E x z → y ≠ z → Antipodal N x y z

theorem saveTwo {C : V} {E : Reln} (hs : Straight N C E) : Saving N C E 2 := by
  intro x hx y hy z hz p q ne
  obtain ⟨u,v,eu,ev,hu,hv,opp⟩ := hs x hx y hy z hz p q ne
  have neq : rel x u ≠ rel x v := by
    intro h
    rw [h] at opp
    unfold opposed at opp
    omega
  have := (twoTable _ (nearOf _ _ eu) _ (nearOf _ _ ev) neq).2 opp
  exact ⟨u,v,hu,hv,by omega⟩

def Covers (N : Int) (xs l : V) := ∀ x ∈ xs, seen N l x
theorem more {xs l u : V} {x : Point} (h : Covers N xs l) (hx : seen N (l ++ u) x) :
    Covers N (x :: xs) (l ++ u) := by
  intro z hz
  rcases List.mem_cons.mp hz with rfl|k
  · exact hx
  · exact keep (h _ k) _

theorem orderCover {C xs : V} {E : Reln} {r : Nat} (b : Built N xs)
    (sub : xs ⊆ C) (sv : Saving N C E r) :
    ∃ l : V, Covers N xs l ∧ l.length ≤ 10 * xs.length + 2 ∧
      (Thin E xs ∨ l.length + r ≤ 10 * xs.length + 2) := by
  classical
  induction b with
  | seed x =>
    refine ⟨steps.map (fun v => proj N (shift x v)), ?_, by simp [steps],
      Or.inl (by simp [Thin])⟩
    intro y hy
    obtain rfl : y = x := by simpa using hy
    rintro z ⟨w,hw,rfl⟩
    exact List.mem_map.mpr ⟨rel y w,stepOf _ _ hw,congrArg (proj N) (back _ _)⟩
  | @step x xs b j ih =>
    have sub' : xs ⊆ C := fun _ h => sub (List.mem_cons_of_mem _ h)
    obtain ⟨l,h,k,t⟩ := ih sub'
    by_cases bad : ∃ y ∈ xs, ∃ z ∈ xs, E x y ∧ E x z ∧ y ≠ z
    · obtain ⟨y,hy,z,hz,p,q,ne⟩ := bad
      obtain ⟨u,v,hu,hv,a⟩ := sv x (sub (by simp)) y (sub' hy) z (sub' hz) p q ne
      refine ⟨_, more h (addTwo (x:=x) (h y hy) (h z hz) hu hv), ?_, Or.inr ?_⟩ <;>
        simp only [List.length_append,List.length_map,List.length_cons] <;> omega
    · obtain ⟨y,hy,u,e,eq⟩ := j
      have a := freshBound x u e
      refine ⟨_, more h (addOne (x:=x) (h y hy) eq), ?_, ?_⟩
      · simp only [List.length_append,List.length_map,List.length_cons]; omega
      · rcases t with t|t
        · exact Or.inl ⟨t, fun y hy z hz p q => Classical.byContradiction
            (fun ne => bad ⟨y,hy,z,hz,p,q,ne⟩)⟩
        · right; simp only [List.length_append,List.length_map,List.length_cons]; omega

theorem sparseOrLoss {C xs R : V} {E : Reln} {r : Nat} (p : xs.Perm C)
    (b : Built N xs) (hr : RingUnion N C R) (sv : Saving N C E r) :
    Thin E xs ∨ r ≤ excess C R := by
  obtain ⟨l,h,_,t⟩ := orderCover b p.subset sv
  have bound := cardBound R l hr.1 (by
    intro z hz
    obtain ⟨x,hx,hw⟩ := (hr.2 z).mp hz
    exact h x (p.mem_iff.mpr hx) z hw)
  rcases t with t|t
  · exact Or.inl t
  right
  rw [p.length_eq] at t
  unfold excess internalLoss
  have hn : 0 < xs.length := by cases b <;> simp
  rw [p.length_eq] at hn
  omega

end Grid3.Packing

-- Count
namespace Grid3.Packing
noncomputable section
open Classical
def bit (p : Prop) : Nat := if p then 1 else 0
def deg (E : Reln) (xs : V) (x : Point) := total xs (fun y => bit (E x y))
def vol (E : Reln) (xs : V) := total xs (deg E xs)
def SimpleOn (E : Reln) (C : V) :=
  (∀ x ∈ C, ¬ E x x) ∧ (∀ x ∈ C, ∀ y ∈ C, E x y ↔ E y x)
theorem restrictSimple {E : Reln} {C xs : V} (s : SimpleOn E C) (h : xs ⊆ C) :
    SimpleOn E xs :=
  ⟨fun x hx => s.1 x (h hx), fun x hx y hy => s.2 x (h hx) y (h hy)⟩

theorem eqSum {xs : V} {f g : Point → Nat} (h : ∀ x ∈ xs, f x = g x) :
    total xs f = total xs g :=
  Nat.le_antisymm (monoTotal xs f g (fun x hx => Nat.le_of_eq (h x hx)))
    (monoTotal xs g f (fun x hx => Nat.le_of_eq (h x hx).symm))
theorem permSum {xs ys : V} (p : xs.Perm ys) (f : Point → Nat) :
    total xs f = total ys f := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [total,ih]
  | swap => simp only [total]; omega
  | trans _ _ a b => exact a.trans b

theorem permVol {xs ys : V} (p : xs.Perm ys) (E : Reln) : vol E xs = vol E ys := by
  unfold vol
  rw [permSum p]
  exact eqSum (fun _ _ => permSum p _)

theorem increment {E : Reln} {xs : V} {x : Point} (s : SimpleOn E (x::xs)) :
    vol E (x::xs) = vol E xs + 2 * deg E xs x := by
  have hx := s.1 x (by simp)
  have he : total xs (fun y => bit (E y x)) = deg E xs x := by
    apply eqSum
    intro y hy
    rw [s.2 y (by simp [hy]) x (by simp)]
  change bit (E x x) + deg E xs x + total xs (fun y => bit (E y x) + deg E xs y) = _
  rw [plusTotal,he, show bit (E x x) = 0 by simp [bit,hx]]
  unfold vol
  omega

theorem bitPos {xs : V} {P : Point → Prop} {x : Point} (hx : x ∈ xs) (hp : P x) :
    0 < total xs (fun y => bit (P y)) := by
  induction xs with
  | nil => simp at hx
  | cons z zs ih =>
    rcases List.mem_cons.mp hx with rfl|h
    · simp [total, bit, hp]; omega
    · have := ih h; rw [total]; omega

theorem zeroBits {xs : V} {P : Point → Prop} (hn : ∀ y ∈ xs, ¬ P y) :
    total xs (fun y => bit (P y)) = 0 := by
  induction xs with
  | nil => rfl
  | cons z zs ih =>
    rw [total, ih (fun y hy => hn y (by simp [hy]))]
    simp [bit, hn z (by simp)]

theorem atMostOne {xs : V} {P : Point → Prop} (nd : xs.Nodup)
    (hu : ∀ y ∈ xs, ∀ z ∈ xs, P y → P z → y = z) :
    total xs (fun y => bit (P y)) ≤ 1 := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    obtain ⟨nx,nd⟩ := List.nodup_cons.mp nd
    by_cases p : P x
    · have t : ∀ y ∈ xs, ¬ P y := fun y hy py =>
        nx ((hu x (by simp) y (by simp [hy]) p py).symm ▸ hy)
      rw [total,zeroBits t]; simp [bit,p]
    · rw [total, show bit (P x) = 0 by simp [bit,p], Nat.zero_add]
      exact ih nd (fun y hy z hz => hu y (by simp [hy]) z (by simp [hz]))

theorem forest {E : Reln} {xs : V} (s : SimpleOn E xs) (nd : xs.Nodup)
    (thin : Thin E xs) (P : Point → Prop) (active : ∀ x ∈ xs, ∀ y ∈ xs, E x y → P x) :
    vol E xs = 0 ∨ vol E xs + 2 ≤ 2 * total xs (fun x => bit (P x)) := by
  induction xs with
  | nil => exact Or.inl rfl
  | cons x xs ih =>
    have sub : xs ⊆ x::xs := fun _ h => List.mem_cons_of_mem _ h
    have nd' := (List.nodup_cons.mp nd).2
    have a := ih (restrictSimple s sub) nd' thin.1 (fun y hy z hz => active y (sub hy) z (sub hz))
    rw [increment s, total]
    by_cases ex : ∃ y ∈ xs, E x y
    · obtain ⟨y,hy,he⟩ := ex
      have h1 := active x (by simp) y (sub hy) he
      have h2 := active y (sub hy) x (by simp) ((s.2 x (by simp) y (sub hy)).mp he)
      have v := bitPos (P:=P) hy h2
      have u : deg E xs x ≤ 1 := atMostOne nd' thin.2
      rw [show bit (P x) = 1 by simp [bit,h1]]
      right; omega
    · have h : deg E xs x = 0 := zeroBits (fun y hy he => ex ⟨y,hy,he⟩)
      omega

def Starts (u v : Point) (l : V) := ∃ pre : V, l = pre ++ [u,v]
theorem twoRoots {E : Reln} {u v : Point} (ne : ¬ E u v) (pre : V)
    (s : SimpleOn E (pre ++ [u,v])) (nd : (pre ++ [u,v]).Nodup)
    (thin : Thin E (pre ++ [u,v])) : vol E (pre ++ [u,v]) + 4 ≤ 2 * (pre ++ [u,v]).length := by
  induction pre with
  | nil =>
    simp only [List.nil_append] at *
    have ss : SimpleOn E [v] := restrictSimple s (by simp)
    rw [increment s,increment ss]
    simp [deg,total,bit,ne,vol]
  | cons x xs ih =>
    simp only [List.cons_append] at *
    have sub : xs ++ [u,v] ⊆ x :: (xs ++ [u,v]) := fun _ h => List.mem_cons_of_mem _ h
    have nd' := (List.nodup_cons.mp nd).2
    have a := ih (restrictSimple s sub) nd' thin.1
    have b : deg E (xs ++ [u,v]) x ≤ 1 := atMostOne nd' thin.2
    rw [increment s,List.length_cons]
    omega

end

end Grid3.Packing

-- Shapes
namespace Grid3.Packing
noncomputable section
open Classical
variable {C R : V} {N : Int}

def num (C : V) (M : Point → Prop) := total C (fun x => bit (M x))
theorem numPerm {l : V} (p : l.Perm C) (M : Point → Prop) : num l M = num C M :=
  permSum p _
theorem sumOne (C : V) : total C (fun _ => 1) = C.length := by
  induction C with
  | nil => rfl
  | cons x xs ih => simp [total,ih,Nat.add_comm]

-- E is the bipartite incidence relation between marks M and relays Q.
structure Frame (N : Int) (C : V) (M Q : Point → Prop) (E : Reln) : Prop where
  canonical : ∀ x ∈ C, proj N x = x
  graph : SimpleOn (linked N) C
  aux : SimpleOn E C
  straight : Straight N C E
  bip : ∀ x ∈ C, ∀ y ∈ C, E x y → (M x ∨ M y) ∧ ¬ (M x ∧ M y) ∧ (M x ∨ Q x)
  disjoint : ∀ x ∈ C, M x → ¬ Q x
  marks : ∀ x ∈ C, M x → deg E C x = 2
  other : ∀ x ∈ C, ¬ M x → deg E C x ≤ 2 * bit (Q x)
  localDeg : ∀ x ∈ C, 1 + bit (M x) + 2 * bit (Q x) ≤ deg (linked N) C x

variable {M Q : Point → Prop} {E : Reln}

theorem auxVolume (F : Frame N C M Q E) : vol E C = 4 * num C M := by
  let f := fun x y => bit (M x ∧ E x y)
  have eq : ∀ x ∈ C, ∀ y ∈ C, bit (E x y) = f x y + f y x := by
    intro x hx y hy
    have he := F.aux.2 x hx y hy
    by_cases h : E x y
    · obtain ⟨a,b,_⟩ := F.bip x hx y hy h
      rcases a with a | a
      · have v : ¬ M y := fun u => b ⟨a,u⟩
        simp [f,bit,h,a,v]
      · have v : ¬ M x := fun u => b ⟨u,a⟩
        simp [f,bit,h,he.mp h,a,v]
    · have v : ¬ E y x := fun u => h (he.mpr u)
      simp [f, bit, h, v]
  have row : ∀ x ∈ C, total C (f x) = 2 * bit (M x) := by
    intro x hx
    by_cases h : M x
    · have v := F.marks x hx h
      simpa [deg,f,bit,h] using v
    · have t := zeroBits (P:=fun y => M x ∧ E x y) (xs:=C) (fun _ _ g => h g.1)
      simpa [f,bit,h] using t
  have val : total C (fun x => total C (f x)) = 2 * num C M :=
    (eqSum row).trans (twice C _)
  have v : ∀ x ∈ C, deg E C x = total C (f x) + total C (fun y => f y x) :=
    fun x hx => (eqSum (eq x hx)).trans (plusTotal C _ _)
  unfold vol
  rw [eqSum v, plusTotal, ← swapTotal C C f, val]
  omega

theorem activeSum (F : Frame N C M Q E) :
    num C (fun x => M x ∨ Q x) = num C M + num C Q := by
  unfold num
  rw [← plusTotal]
  apply eqSum
  intro x hx
  by_cases h : M x
  · simp [bit,h,F.disjoint x hx h]
  · simp [bit,h]

theorem sizeBound (F : Frame N C M Q E) : num C M ≤ num C Q ∧
    num C M + num C Q ≤ C.length := by
  have bd : ∀ x ∈ C, deg E C x ≤ 2 * bit (M x ∨ Q x) := by
    intro x hx
    by_cases h : M x
    · simp [bit,h,F.marks x hx h]
    · simpa [h] using F.other x hx h
  have v : vol E C ≤ 2 * num C (fun x => M x ∨ Q x) :=
    Nat.le_trans (monoTotal C _ _ bd) (Nat.le_of_eq (twice C _))
  have u : num C (fun x => M x ∨ Q x) ≤ C.length := by
    rw [← sumOne]
    apply monoTotal
    intro x _
    simp [bit]; split <;> omega
  rw [auxVolume F,activeSum F] at v
  rw [activeSum F] at u
  omega

theorem globalDegree (F : Frame N C M Q E) :
    C.length + num C M + 2 * num C Q ≤ vol (linked N) C := by
  have h := monoTotal C _ _ F.localDeg
  rw [plusTotal,plusTotal,twice,sumOne] at h
  exact h

theorem firstPair (F : Frame N C M Q E) (pos : 0 < num C M) :
    ∃ u ∈ C, ∃ v ∈ C, linked N u v ∧ ¬ E u v := by
  have q : ∃ u ∈ C, Q u := by
    apply Classical.byContradiction
    intro hn
    have h : num C Q = 0 := zeroBits (fun x hx h => hn ⟨x,hx,h⟩)
    have := sizeBound F
    omega
  obtain ⟨u,hu,qu⟩ := q
  have nq : ¬ M u := fun h => F.disjoint _ hu h qu
  have a := F.other u hu nq
  have b := F.localDeg u hu
  simp [bit,qu,nq] at a b
  apply Classical.byContradiction
  intro hn
  have c : deg (linked N) C u ≤ deg E C u := by
    apply monoTotal
    intro v hv
    by_cases g : linked N u v
    · have h : E u v := Classical.byContradiction (fun x => hn ⟨u,hu,v,hv,g,x⟩)
      simp [bit,g,h]
    · simp [bit,g]
  omega

end

end Grid3.Packing

-- Results
namespace Grid3.Packing
noncomputable section
open Classical
variable {C R : V} {N : Int} {M Q : Point → Prop} {E : Reln}

-- A nonempty subgraph with minimum degree at least two includes every
-- ordinary cycle (use its vertex set). No simple-cycle enumeration is needed.
def Cyclic (E : Reln) (C : V) :=
  ∃ P : Point → Prop, (∃ x ∈ C, P x) ∧ ∀ x ∈ C, P x →
    ∃ y ∈ C, ∃ z ∈ C, P y ∧ P z ∧ E x y ∧ E x z ∧ y ≠ z

theorem thinAcyclic {l : V} (sm : SimpleOn E l) (t : Thin E l) : ¬ Cyclic E l := by
  induction l with
  | nil => simp [Cyclic]
  | cons x xs ih =>
    rintro ⟨P,ex,h⟩
    have sub : xs ⊆ x::xs := fun _ h => List.mem_cons_of_mem _ h
    have nx : ¬ P x := by
      intro px
      obtain ⟨y,hy,z,hz,_,_,a,b,ne⟩ := h x (by simp) px
      have no := sm.1 x (by simp)
      have yy := (List.mem_cons.mp hy).resolve_left (by intro eq; subst y; exact no a)
      have zz := (List.mem_cons.mp hz).resolve_left (by intro eq; subst z; exact no b)
      exact ne (t.2 y yy z zz a b)
    have stay : ∀ y ∈ x::xs, P y → y ∈ xs := fun y hy py =>
      (List.mem_cons.mp hy).resolve_left (fun e => nx (e ▸ py))
    obtain ⟨w,hw,pw⟩ := ex
    apply ih (restrictSimple sm sub) t.1
    refine ⟨P,⟨w,stay w hw pw,pw⟩,?_⟩
    intro a ha pa
    obtain ⟨y,hy,z,hz,py,pz,r⟩ := h a (sub ha) pa
    exact ⟨y,stay _ hy py,z,stay _ hz pz,py,pz,r⟩

theorem pull {l : V} {x : Point} (h : x ∈ l) : ∃ xs : V, (x::xs).Perm l := by
  obtain ⟨s,t,rfl⟩ := List.append_of_mem h
  exact ⟨s ++ t,List.perm_middle.symm⟩

theorem cycleLoss (conn : Connected N C) (nd : C.Nodup) (hr : RingUnion N C R)
    (sm : SimpleOn E C) (hs : Straight N C E) (cy : Cyclic E C) : 2 ≤ excess C R := by
  obtain ⟨P,⟨x,hx,px⟩,h⟩ := cy
  obtain ⟨rs,rp⟩ := pull hx
  have pr : (rs ++ [x]).Perm C := List.perm_append_comm.trans rp
  obtain ⟨l,p,b,_⟩ := finishOrder C conn rs [x] pr nd (.seed x)
    ⟨x,by simp,trivial⟩ (fun _ => True) trivial (by simp)
  rcases sparseOrLoss p b hr (saveTwo hs) with t|ok
  · have cc : Cyclic E l := by
      simpa only [Cyclic,p.mem_iff] using (show Cyclic E C from ⟨P,⟨x,hx,px⟩,h⟩)
    exact False.elim (thinAcyclic (restrictSimple sm p.subset) t cc)
  · exact ok

theorem chainEstimates (F : Frame N C M Q E) (conn : Connected N C)
    (nd : C.Nodup) (hr : RingUnion N C R) (pos : 0 < num C M) :
    2 ≤ excess C R ∨ (2 * num C M + 2 ≤ C.length ∧
      (excess C R = 0 → 3 * num C M + 4 ≤ C.length)) := by
  obtain ⟨u,hu,v,hv,link,ne⟩ := firstPair F pos
  have vu : v ≠ u := by intro eq; subst v; exact F.graph.1 u hu link
  obtain ⟨rs,rp⟩ := pull hu
  obtain ⟨rest,sp⟩ := pull ((List.mem_cons.mp (rp.mem_iff.mpr hv)).resolve_left vu)
  have pr : (rest ++ [u,v]).Perm C := List.perm_append_comm.trans ((sp.cons u).trans rp)
  obtain ⟨l,p,b,pre,rfl⟩ := finishOrder C conn rest [u,v] pr nd
    (.step (.seed v) ⟨v,by simp,link⟩) ⟨u,by simp,trivial⟩ (Starts u v)
    ⟨[],rfl⟩ (by rintro x l ⟨a,rfl⟩; exact ⟨x::a,rfl⟩)
  rcases sparseOrLoss p b hr (saveTwo F.straight) with t|ok
  · right
    have d := p.nodup_iff.mpr nd
    have s := restrictSimple F.aux p.subset
    have roots := twoRoots ne pre s d t
    rw [permVol p,auxVolume F,p.length_eq] at roots
    refine ⟨by omega,?_⟩
    intro zero
    have active := forest s d t (fun x => M x ∨ Q x)
      (fun x hx y hy e => (F.bip x (p.subset hx) y (p.subset hy) e).2.2)
    change vol E _ = 0 ∨ vol E _ + 2 ≤ 2 * num _ _ at active
    rw [permVol p,auxVolume F,numPerm p,activeSum F] at active
    have tt := (sparseOrLoss p b hr (saveOne F.canonical)).resolve_right (by omega)
    have f := forest (restrictSimple F.graph p.subset) d tt (fun _ => True) (by simp)
    rw [permVol p] at f
    simp only [bit, if_true,sumOne,p.length_eq] at f
    have low := globalDegree F
    omega
  · exact Or.inl ok

theorem fromFrame (F : Frame N C M Q E) (conn : Connected N C) (hr : RingUnion N C R)
    (bs : List (Block N)) (part : Partition C bs) (ne : 0 < C.length) :
    3 * C.length + (2 * num C M + 3 * total bs pairs) ≤
    2 * internalLoss C R + (3 * C.length - 2 * internalLoss C R) := by
  have h := sizeBound F
  have eq : C.length = num C M + (C.length - num C M) := by omega
  have ch := chainEstimates F conn part.1 hr
  have k := geometricBudget C R bs (num C M) (C.length - num C M)
    ne conn hr part eq (by omega) (by intro hp; specialize ch hp; omega)
  rw [← eq] at k
  exact k

end

end Grid3.Packing

-- Sep
namespace Grid3.Packing
noncomputable section
open Classical
variable {E : Reln} {C : V}

theorem peel {C : V} (nd : C.Nodup) (ac : ¬Cyclic E C) : ∃ l : V, l.Perm C ∧ Thin E l := by
  by_cases hn : ∃ x ∈ C, True
  · have leaf : ∃ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, E x y → E x z → y = z := by
      apply Classical.byContradiction
      intro h
      apply ac
      refine ⟨fun _ => True, hn, ?_⟩
      intro x hx _
      apply Classical.byContradiction
      intro a
      exact h ⟨x,hx,fun y hy z hz e f => Classical.byContradiction
        (fun d => a ⟨y,hy,z,hz,trivial,trivial,e,f,d⟩)⟩
    obtain ⟨x,hx,uniq⟩ := leaf
    obtain ⟨xs,p⟩ := pull hx
    have s : xs ⊆ C := fun _ h => p.mem_iff.mp (List.mem_cons_of_mem _ h)
    have ac' : ¬Cyclic E xs := by
      rintro ⟨P,⟨z,hz,pz⟩,h⟩
      apply ac
      refine ⟨fun u => u ∈ xs ∧ P u, ⟨z,s hz,hz,pz⟩,?_⟩
      rintro u _ ⟨hu,pu⟩
      obtain ⟨v,hv,w,hw,pv,pw,r⟩ := h u hu pu
      exact ⟨v,s hv,w,s hw,⟨hv,pv⟩,⟨hw,pw⟩,r⟩
    have small : xs.length < C.length := by rw [← p.length_eq]; simp
    obtain ⟨l,r,t⟩ := peel (List.nodup_cons.mp (p.nodup_iff.mpr nd)).2 ac'
    exact ⟨x::l,(r.cons x).trans p,t,fun y hy z hz => uniq y (s (r.subset hy)) z (s (r.subset hz))⟩
  · cases C with
    | nil => exact ⟨[],.refl _,trivial⟩
    | cons x xs => exact False.elim (hn ⟨x,by simp,trivial⟩)
termination_by C.length
decreasing_by exact small

theorem oneColor {l : V} (sm : SimpleOn E l) (nd : l.Nodup) (t : Thin E l)
    (tight : 2 * l.length ≤ vol E l + 2) (P : Point → Prop)
    (stable : ∀ x ∈ l, ∀ y ∈ l, E x y → P x → P y) :
    ∀ u ∈ l, ∀ v ∈ l, P u → P v := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    by_cases h : xs = []
    · subst xs; simp
    have sub : xs ⊆ x::xs := fun _ g => List.mem_cons_of_mem _ g
    have s := restrictSimple sm sub
    have d := (List.nodup_cons.mp nd).2
    have up := forest s d t.1 (fun _ => True) (by simp)
    simp only [bit,if_true,sumOne] at up
    have low : 0 < xs.length := by cases xs <;> simp_all
    have atmost : deg E xs x ≤ 1 := atMostOne d t.2
    rw [increment sm,List.length_cons] at tight
    have meet : ∃ y ∈ xs, E x y := by
      apply Classical.byContradiction
      intro no
      have z : deg E xs x = 0 := zeroBits (fun y hy g => no ⟨y,hy,g⟩)
      omega
    obtain ⟨y,hy,e⟩ := meet
    have u := ih s d t.1 (by omega) (fun a ha b hb => stable a (sub ha) b (sub hb))
    have xy := stable x (by simp) y (sub hy) e
    have yx := stable y (sub hy) x (by simp) ((sm.2 x (by simp) y (sub hy)).mp e)
    intro a ha b hb pa
    have py : P y := by
      rcases List.mem_cons.mp ha with rfl|k
      · exact xy pa
      · exact u a k y hy pa
    rcases List.mem_cons.mp hb with rfl|k
    · exact yx py
    · exact u y hy b k py

theorem separated {N : Int} {M Q : Point → Prop} (F : Frame N C M Q E)
    (nd : C.Nodup) (ac : ¬Cyclic E C) (P : Point → Prop)
    (stable : ∀ x ∈ C, ∀ y ∈ C, E x y → P x → P y)
    (yes : ∃ x ∈ C, P x) (no : ∃ y ∈ C, ¬P y) : 2 * num C M + 2 ≤ C.length := by
  obtain ⟨l,p,t⟩ := peel nd ac
  obtain ⟨u,hu,a⟩ := yes
  obtain ⟨v,hv,b⟩ := no
  by_cases k : 2 * l.length ≤ vol E l + 2
  · exact False.elim (b (oneColor (restrictSimple F.aux p.subset) (p.nodup_iff.mpr nd) t k P
      (fun x hx y hy => stable x (p.subset hx) y (p.subset hy)) u (p.mem_iff.mpr hu) v (p.mem_iff.mpr hv) a))
  · rw [p.length_eq,permVol p,auxVolume F] at k
    omega

end

end Grid3.Packing

-- Axis
namespace Grid3.Packing
noncomputable section
open Classical
variable {N : Int} {E : Reln} {C : V} {M Q : Point → Prop}
def axis (x : Point) := x.1 = 0 ∧ x.2 % 4 = 0
def along (C : V) (E : Reln) (x : Point) :=
  axis x ∧ ∃ y ∈ C, E x y ∧ axis y

theorem straightAxis (div : 4 ∣ N) (x y z : Point) (hx : axis x) (hy : axis y)
    (hz : proj N z = z) (h : Antipodal N x y z) : axis z := by
  obtain ⟨u,v,_,_,a,b,op⟩ := h
  have uv : v.1 = 2*x.1 - u.1 ∧ v.2 = 2*x.2 - u.2 := by
    simp only [opposed,rel] at op
    omega
  have vx : v.1 % N = 0 := by
    have yy : u.1 % N = 0 := by
      have e := congrArg Prod.fst a
      simp only [proj,hy.1,Int.zero_emod] at e
      exact e
    rw [uv.1,hx.1]
    have d := Int.emod_eq_zero_of_dvd (Int.dvd_neg.mpr (Int.dvd_of_emod_eq_zero yy))
    simpa using d
  have vy : v.2 % N % 4 = 0 := by
    have e : u.2 % N = y.2 % N := congrArg Prod.snd a
    have t := congrArg (fun i : Int => i % 4) e
    dsimp at t
    rw [Int.emod_emod_of_dvd _ div,Int.emod_emod_of_dvd _ div] at t
    rw [Int.emod_emod_of_dvd _ div]
    unfold axis at *
    omega
  rw [← hz,← b]
  exact ⟨vx,vy⟩

theorem axisTwo (large : 32 ≤ N) (div : 4 ∣ N) (nd : C.Nodup) (all : ∀ x ∈ C, axis x)
    (can : ∀ x ∈ C, proj N x = x) : deg (linked N) C q ≤ 2 := by
  let f := fun x => bit (x = proj N (0,0))
  let g := fun x => bit (x = proj N (0,8))
  have one (p : Point) : total C (fun x => bit (x = p)) ≤ 1 :=
    atMostOne nd (fun _ _ _ _ h k => h.trans k.symm)
  have bound : deg (linked N) C q ≤ total C (fun x => f x + g x) := by
    apply monoTotal
    intro x hx
    by_cases e : linked N q x
    · rw [show bit (linked N q x) = 1 by simp [bit,e]]
      obtain ⟨u,eu,pu⟩ := e
      rw [can x hx] at pu
      have ux : u.1 % N = 0 := (congrArg Prod.fst pu).trans (all x hx).1
      have uy : u.2 % N % 4 = 0 := by
        rw [show u.2 % N = x.2 from congrArg Prod.snd pu]; exact (all x hx).2
      have u4 := congrArg (fun i : Int => i % 4) ux
      dsimp at u4
      rw [Int.emod_emod_of_dvd _ div] at u4 uy
      have choice : u.2 = 0 ∨ u.2 = 8 ∨ (u.2 = 4 ∧ (u.1 = 4 ∨ u.1 = -4)) := by
        simp only [edge,dist,q] at eu
        omega
      have eq : x = proj N (0,0) ∨ x = proj N (0,8) := by
        rw [← pu]
        rcases choice with r|r|⟨r,k⟩
        · left; simp [proj,ux,r]
        · right; simp [proj,ux,r]
        · have h4 : 4 % N = 4 := Int.emod_eq_of_lt (by decide) (by omega)
          rcases k with k|k
          · rw [k,h4] at ux; omega
          · rw [k] at ux
            have e4 := Int.emod_eq_zero_of_dvd (Int.dvd_neg.mp (Int.dvd_of_emod_eq_zero ux))
            rw [h4] at e4; omega
      rcases eq with h|h
      · simp [f,bit,h]
      · simp [g,bit,h]
    · simp [bit,e]
  rw [plusTotal] at bound
  exact Nat.le_trans bound (Nat.add_le_add (one _) (one _))

-- Normalize a vertical auxiliary edge by translation and rotation.
theorem acyclicEstimate (F : Frame N C M Q E) (nd : C.Nodup)
    (large : 32 ≤ N) (div : 4 ∣ N) (ac : ¬ Cyclic E C)
    (hm : mid ∈ C) (hq : q ∈ C) (e : E q mid) (rq : Q q) :
    2 * num C M + 2 ≤ C.length := by
  apply separated F nd ac (along C E)
  · rintro x hx z hz ex ⟨ax,y,hy,ey,ay⟩
    have a : axis z := by
      by_cases h : y = z
      · exact h ▸ ay
      · exact straightAxis div x y z ax ay (F.canonical z hz)
          (F.straight x hx y hy z hz ey ex h)
    exact ⟨a,x,hx,(F.aux.2 x hx z hz).mp ex,ax⟩
  · exact ⟨q,hq,by unfold axis q; decide,mid,hm,e,by unfold axis mid; decide⟩
  · apply Classical.byContradiction
    intro h
    have all : ∀ x ∈ C, axis x := by
      intro x hx
      have v : along C E x := Classical.byContradiction (fun k => h ⟨x,hx,k⟩)
      exact v.1
    have k := axisTwo large div nd all F.canonical
    have l := F.localDeg q hq
    rw [show bit (Q q) = 1 by simp [bit,rq]] at l
    omega

theorem zeroEstimate (F : Frame N C M Q E) (conn : Connected N C)
    (nd : C.Nodup) (hr : RingUnion N C R) (pos : 0 < num C M)
    (zero : excess C R = 0) : 3 * num C M + 4 ≤ C.length := by
  rcases chainEstimates F conn nd hr pos with h|h
  · omega
  · exact h.2 zero

end

end Grid3.Packing


-- Pose
namespace Grid3.Packing
set_option maxHeartbeats 1500000
variable {D : Point → Prop} {x y z : Point}
def tr (x : Point) (b : Bool) (p : Point) := shift x (if b then (p.2,p.1) else p)
def inv (x : Point) (b : Bool) (p : Point) := tr mid b (rel x p)
theorem onto (x : Point) (b : Bool) (p : Point) : tr x b (inv x b p) = p := by
  cases b <;> simp [inv,tr,shift,rel,mid,Prod.ext_iff] <;> omega
theorem trDist (x : Point) (b : Bool) (p r : Point) :
    dist (tr x b p) (tr x b r) = dist p r := by
  cases b <;> simp [dist,tr,shift] <;> omega

def Mark (D : Point → Prop) (x : Point) := ∃ b, Exceptional (fun p => D (tr x b p))
def axisStep (x y : Point) := ((x.1 - y.1).natAbs = 4 ∧ x.2 = y.2) ∨
    ((x.2 - y.2).natAbs = 4 ∧ x.1 = y.1)
def Degree3 (D : Point → Prop) (y : Point) :=
  ∃ p u v, (D p ∧ edge y p) ∧ (D u ∧ edge y u) ∧ (D v ∧ edge y v) ∧ p ≠ u ∧ p ≠ v ∧ u ≠ v

theorem pullCover (H : ∀ z, coveredAt D z) (x : Point) (b : Bool) :
    ∀ z, coveredAt (fun p => D (tr x b p)) z := by
  intro z
  rcases H (tr x b z) with h | ⟨p,hp,e⟩
  · exact Or.inl h
  · right
    refine ⟨inv x b p,by simpa only [onto],?_⟩
    rw [← trDist x b, onto]; exact e

def flipY (p : Point) : Point := (p.1,-p.2)
theorem flipExceptional (A : Exceptional D) : Exceptional (fun p => D (flipY p)) := by
  have rf (u : Point) : ringPair (flipY u) ↔ ringPair u := by
    simp only [ringPair,flipY,leftEnd,rightEnd,dist]; omega
  have ip (u : Point) : inPair (flipY u) ↔ inPair u := by
    simp [inPair,flipY,leftEnd,rightEnd,Prod.ext_iff]
  have sh (v : Point) (h : shared (fun p => D (flipY p)) v) : shared D (flipY v) := by
    obtain ⟨r,u,a,n,e⟩ := h
    refine ⟨(rf _).mpr r,flipY u,a,fun t => n ((ip _).mp t),?_⟩
    simp only [dist,flipY] at *; omega
  refine ⟨A.left,A.right,?_,fun u h k => A.clean _ h ((rf u).mpr k),?_⟩
  · intro u h e
    apply (ip u).mp
    apply A.isolate _ h
    simp only [edge,dist,flipY,leftEnd,rightEnd] at e ⊢
    omega
  · intro u v a b
    have := A.scarce _ _ (sh _ a) (sh _ b)
    simp only [flipY,Prod.ext_iff] at this; rw [Prod.ext_iff]; omega

theorem markOptions {b : Bool} (A : Exceptional (fun p => D (tr x b p)))
    (dy : D y) (e : edge x y) :
    y = tr x b q ∨ y = tr x b (0,-4) := by
  have d : D (tr x b (inv x b y)) := by rw [onto]; exact dy
  have eq : tr x b mid = x := by cases b <;> simp [tr,mid,shift]
  have h : edge mid (inv x b y) := by
    unfold edge; rw [← trDist x b, eq, onto]; exact e
  have k := onlyTwo A _ d h
  rcases k with t|t
  · left; rw [← t,onto]
  · right; rw [← t,onto]

theorem markAxis (m : Mark D x) (dy : D y) (e : edge x y) :
    axisStep x y := by
  obtain ⟨b,A⟩ := m
  rcases markOptions A dy e with rfl|rfl <;> cases b <;> simp [axisStep,tr,shift,q] <;> omega

theorem edgeComm (x y : Point) : edge x y ↔ edge y x := by
  unfold edge dist; omega

theorem markSide (m : Mark D x) (dy : D y) (e : edge x y) :
    (x.1 = y.1 ∧ D (x.1-1,x.2) ∧ D (x.1+1,x.2)) ∨
    (x.2 = y.2 ∧ D (x.1,x.2-1) ∧ D (x.1,x.2+1)) := by
  obtain ⟨b,A⟩ := m
  have l := A.left
  have r := A.right
  rcases markOptions A dy e with rfl|rfl <;> cases b <;>
    simp [tr,shift,q,leftEnd,rightEnd] at l r ⊢ <;> simp [l,r,Int.sub_eq_add_neg]

theorem reflectDegree {f : Point → Point} (iso : ∀ a b, dist (f a) (f b) = dist a b)
    (A : Exceptional (fun p => D (f p))) (H : ∀ z, coveredAt (fun p => D (f p)) z) :
    Degree3 D (f q) := by
  obtain ⟨_,u,v,h,g,k,a,b,c⟩ := degreeQ A H
  have inj : ∀ p r, p ≠ r → f p ≠ f r := by
    intro p r hpr he
    have t := iso p r
    rw [he] at t
    simp only [dist] at t
    apply hpr; rw [Prod.ext_iff]; omega
  have lift (p) (ha : adjacent (fun z => D (f z)) p) : D (f p) ∧ edge (f q) (f p) :=
    ⟨ha.1, by unfold edge; rw [iso]; exact ha.2⟩
  exact ⟨_,_,_,lift _ h,lift _ g,lift _ k,inj _ _ a,inj _ _ b,inj _ _ c⟩

theorem relayDegree (H : ∀ z, coveredAt D z) (m : Mark D x) (dy : D y) (e : edge x y) :
    Degree3 D y := by
  obtain ⟨b,A⟩ := m
  have K := pullCover H x b
  rcases markOptions A dy e with rfl|rfl
  · exact reflectDegree (trDist x b) A K
  · let f := fun p => tr x b (flipY p)
    have iso (p r) : dist (f p) (f r) = dist p r := by
      unfold f; rw [trDist]; simp only [dist,flipY]; omega
    have cov (p) : coveredAt (fun u => D (f u)) p := by
      rcases K (flipY p) with d | ⟨u,hu,h⟩
      · exact Or.inl d
      · right
        refine ⟨flipY u,by simpa [f,flipY] using hu,?_⟩
        simp only [dist,flipY] at h ⊢; omega
    exact reflectDegree (f:=f) iso (flipExceptional A) cov

theorem forbidden (A : Exceptional D) :
    ¬ D (4,3) ∧ ¬ D (-4,3) ∧ ¬ D (4,-3) ∧ ¬ D (-4,-3) := by
  have l {S : Point → Prop} (h : Exceptional S) : ¬ S (-4,3) := by
    intro hd
    have bad := h.scarce (-1,3) (-2,2)
      ⟨by decide, (-4,3), hd, by decide, by decide⟩
      ⟨by decide, (-4,3), hd, by decide, by decide⟩
    exact (by decide : (-1,3) ≠ ((-2,2) : Point)) bad
  exact ⟨noTurn A,l A,noTurn (flipExceptional A),l (flipExceptional A)⟩

end Grid3.Packing

-- Ax
namespace Grid3.Packing
set_option maxHeartbeats 1200000
variable {D : Point → Prop} {x y z : Point}

theorem aligned (mx : Mark D x) (mz : Mark D z) (dy : D y)
    (ex : edge x y) (ez : edge z y) (ne : x ≠ z) :
    opposed (rel y x) (rel y z) := by
  have ax := markAxis mx dy ex
  have az := markAxis mz dy ez
  have sz := markSide mz dy ez
  obtain ⟨b,A⟩ := mx
  have f := forbidden A
  have opt := markOptions A dy ex
  simp only [Ne,Prod.ext_iff] at ne
  have transfer (p r : Point) (hp : D p) (eq : p = r) : D r := eq ▸ hp
  have branch : z = (y.1+4,y.2) ∨ z = (y.1-4,y.2) ∨
      z = (y.1,y.2+4) ∨ z = (y.1,y.2-4) := by
    simp only [axisStep,Prod.ext_iff] at az ⊢; omega
  rcases opt with rfl|rfl <;> cases b <;> rcases branch with rfl|rfl|rfl|rfl <;>
    simp only [opposed,rel,tr,shift,q,Prod.ext_iff,Bool.false_eq_true,if_false,if_true] at sz ne f ⊢
  · exfalso
    rcases sz with ⟨k,_,_⟩|⟨k,a,c⟩
    · omega
    · apply f.1
      exact transfer _ _ a (by simp only [Prod.ext_iff]; omega)
  · exfalso
    rcases sz with ⟨k,_,_⟩|⟨k,a,c⟩
    · omega
    · apply f.2.1
      exact transfer _ _ a (by simp only [Prod.ext_iff]; omega)
  · omega
  · omega
  · omega
  · omega
  · exfalso
    rcases sz with ⟨k,a,c⟩|⟨k,_,_⟩
    · apply f.1
      exact transfer _ _ a (by simp only [Prod.ext_iff]; omega)
    · omega
  · exfalso
    rcases sz with ⟨k,a,c⟩|⟨k,_,_⟩
    · apply f.2.1
      exact transfer _ _ a (by simp only [Prod.ext_iff]; omega)
    · omega
  · exfalso
    rcases sz with ⟨k,_,_⟩|⟨k,a,c⟩
    · omega
    · apply f.2.2.1
      exact transfer _ _ c (by simp only [Prod.ext_iff]; omega)
  · exfalso
    rcases sz with ⟨k,_,_⟩|⟨k,a,c⟩
    · omega
    · apply f.2.2.2
      exact transfer _ _ c (by simp only [Prod.ext_iff]; omega)
  · omega
  · omega
  · omega
  · omega
  · exfalso
    rcases sz with ⟨k,a,c⟩|⟨k,_,_⟩
    · apply f.2.2.1
      exact transfer _ _ c (by simp only [Prod.ext_iff]; omega)
    · omega
  · exfalso
    rcases sz with ⟨k,a,c⟩|⟨k,_,_⟩
    · apply f.2.2.2
      exact transfer _ _ c (by simp only [Prod.ext_iff]; omega)
    · omega

theorem sameMark (mx : Mark D x) (dy : D y) (dz : D z)
    (ey : edge x y) (ez : edge x z) (ne : y ≠ z) :
    opposed (rel x y) (rel x z) := by
  obtain ⟨b,A⟩ := mx
  have a := markOptions A dy ey
  have c := markOptions A dz ez
  simp only [Ne,Prod.ext_iff] at ne
  cases b <;> simp [opposed,rel,tr,shift,q,Prod.ext_iff] at a c ⊢ <;> omega

theorem notMark (m : Mark D x) (d : Degree3 D x) : False := by
  obtain ⟨b,A⟩ := m
  obtain ⟨p,u,v,h,g,k,a,c,e⟩ := d
  rcases markOptions A h.1 h.2 with rfl|rfl <;>
    rcases markOptions A g.1 g.2 with rfl|rfl <;>
    rcases markOptions A k.1 k.2 with rfl|rfl <;> contradiction

end Grid3.Packing

-- Period
namespace Grid3.Packing
set_option maxHeartbeats 1000000
variable {D : Point → Prop} {N : Int} {C : V} {x y z : Point}

def periodic (N : Int) (D : Point → Prop) := ∀ x y, proj N x = proj N y → (D x ↔ D y)

theorem markPeriod (h : periodic N D) : periodic N (Mark D) := by
  intro x y eq
  have e (b : Bool) : (fun p => D (tr x b p)) = (fun p => D (tr y b p)) := by
    funext p
    exact propext (h _ _ (congrShift eq _))
  unfold Mark
  constructor <;> rintro ⟨b,a⟩ <;> refine ⟨b,?_⟩
  · rw [← e]; exact a
  · rw [e]; exact a

theorem smallMod (large : 32 ≤ N) (i j : Int) (eq : i % N = j % N)
    (h : (i-j).natAbs ≤ 8) : i = j := by
  have dvd := Int.natAbs_dvd_natAbs.mpr (Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp eq))
  by_cases z : (i-j).natAbs = 0
  · omega
  · have := Nat.le_of_dvd (by omega) dvd; omega

theorem localInj (large : 32 ≤ N) (a : edge x y) (b : edge x z) (eq : proj N y = proj N z) : y = z := by
  simp only [proj,Prod.mk.injEq] at eq
  unfold edge dist at a b
  exact Prod.ext (smallMod large _ _ eq.1 (by omega)) (smallMod large _ _ eq.2 (by omega))

theorem linkSymm (e : linked N x y) : linked N y x := by
  obtain ⟨u,a,b⟩ := e
  refine ⟨shift y (rel u x),?_,?_⟩
  · simp only [shift,rel,edge,dist] at a ⊢; omega
  · rw [← congrShift b,back]

theorem noLoop (large : 32 ≤ N) (x : Point) : ¬ linked N x x := by
  rintro ⟨u,a,h⟩
  simp only [proj,Prod.mk.injEq] at h
  unfold edge dist at a
  have hx := smallMod large _ _ h.1 (by omega)
  have hy := smallMod large _ _ h.2 (by omega)
  omega

theorem reduceProj (N : Int) (x : Point) : proj N (proj N x) = proj N x := by
  simp [proj]

structure Region (N : Int) (D : Point → Prop) (C : V) : Prop where
  large : 32 ≤ N
  per : periodic N D
  dom : ∀ x, coveredAt D x
  rep : ∀ x ∈ C, proj N x = x
  sel : ∀ x ∈ C, D x
  closed : ∀ x ∈ C, ∀ y, D y → edge x y → proj N y ∈ C

theorem regionGraph (g : Region N D C) : SimpleOn (linked N) C :=
  ⟨fun x _ => noLoop g.large x, fun _ _ _ _ => ⟨linkSymm,linkSymm⟩⟩

def Relay (D : Point → Prop) (x : Point) :=
  D x ∧ ∃ p, D p ∧ Mark D p ∧ edge x p
def incidence (N : Int) (D : Point → Prop) (x y : Point) :=
  linked N x y ∧ (Mark D x ∨ Mark D y)

theorem relayOf (g : Region N D C) (hx : x ∈ C) (hy : y ∈ C) (e : linked N x y)
    (m : Mark D y) : Relay D x := by
  obtain ⟨u,a,h⟩ := e
  exact ⟨g.sel _ hx, u,(g.per _ _ h).mpr (g.sel _ hy),(markPeriod g.per _ _ h).mpr m,a⟩
theorem relayThree (g : Region N D C) (r : Relay D x) : Degree3 D x := by
  obtain ⟨d,p,_,m,e⟩ := r
  exact relayDegree g.dom m d ((edgeComm _ _).mp e)

end Grid3.Packing

-- Counts2
namespace Grid3.Packing
noncomputable section
open Classical
variable {D : Point → Prop} {N : Int} {C : V} {x y z : Point}

theorem twoLow {E : Reln} (hy : y ∈ C) (hz : z ∈ C) (ne : y ≠ z)
    (a : E x y) (b : E x z) : 2 ≤ deg E C x := by
  obtain ⟨l,p⟩ := pull hy
  have h := (List.mem_cons.mp (p.mem_iff.mpr hz)).resolve_left (Ne.symm ne)
  have t := bitPos (P:=E x) h b
  unfold deg
  rw [← permSum p, total,show bit (E x y) = 1 by simp [bit,a]]
  omega

theorem threeLow {E : Reln} {w : Point} (hy : y ∈ C) (hz : z ∈ C) (hw : w ∈ C)
    (ne : y ≠ z) (nw : y ≠ w) (nz : z ≠ w) (a : E x y) (b : E x z) (c : E x w) :
    3 ≤ deg E C x := by
  obtain ⟨l,p⟩ := pull hy
  have k := (List.mem_cons.mp (p.mem_iff.mpr hz)).resolve_left (Ne.symm ne)
  have t := (List.mem_cons.mp (p.mem_iff.mpr hw)).resolve_left (Ne.symm nw)
  have r := twoLow k t nz b c
  unfold deg at *
  rw [← permSum p, total,show bit (E x y) = 1 by simp [bit,a]]
  omega

theorem gRelay (g : Region N D C) (hx : x ∈ C) (r : Relay D x) :
    3 ≤ deg (linked N) C x := by
  obtain ⟨p,u,v,⟨dp,ep⟩,⟨du,eu⟩,⟨dv,ev⟩,a,b,c⟩ := relayThree g r
  exact threeLow (g.closed x hx p dp ep) (g.closed x hx u du eu) (g.closed x hx v dv ev)
    (fun h => a (localInj g.large ep eu h)) (fun h => b (localInj g.large ep ev h))
    (fun h => c (localInj g.large eu ev h)) ⟨p,ep,(reduceProj N p).symm⟩
    ⟨u,eu,(reduceProj N u).symm⟩ ⟨v,ev,(reduceProj N v).symm⟩

theorem twoMark (g : Region N D C) (hx : x ∈ C) (m : Mark D x) :
    2 ≤ deg (incidence N D) C x := by
  obtain ⟨b,A⟩ := m
  have t := bothForced A (pullCover g.dom x b _) (pullCover g.dom x b _)
  have k : tr x b mid = x := by cases b <;> simp [tr,mid,shift]
  have eu : edge x (tr x b q) := by
    have e := trDist x b mid q
    rw [k] at e; exact Or.inr e
  have ev : edge x (tr x b (0,-4)) := by
    have e := trDist x b mid (0,-4)
    rw [k] at e; exact Or.inr e
  have ne : tr x b q ≠ tr x b (0,-4) := by
    intro eq
    have f := trDist x b q (0,-4)
    rw [eq] at f
    simp [dist,q] at f
  exact twoLow (g.closed x hx _ t.1 eu) (g.closed x hx _ t.2 ev)
    (fun h => ne (localInj g.large eu ev h))
    ⟨⟨_,eu,(reduceProj _ _).symm⟩,Or.inl ⟨b,A⟩⟩
    ⟨⟨_,ev,(reduceProj _ _).symm⟩,Or.inl ⟨b,A⟩⟩

theorem minimumOne (conn : Connected N C) (large : 2 ≤ C.length) (nd : C.Nodup)
    (hx : x ∈ C) : 1 ≤ deg (linked N) C x := by
  obtain ⟨l,p⟩ := pull hx
  have n := p.length_eq
  have t := (List.nodup_cons.mp (p.nodup_iff.mpr nd)).1
  have ex : ∃ u ∈ C, ¬ u = x := by
    cases l with
    | nil => simp at n; omega
    | cons u us =>
      exact ⟨u,p.mem_iff.mp (by simp), fun h => t (by simp [h])⟩
  obtain ⟨u,hu,_,v,_,rfl,e⟩ := conn (fun a => a = x) ⟨x,hx,rfl⟩ ex
  exact bitPos (P:=linked N v) hu (linkSymm e)

end

end Grid3.Packing

-- Cap
namespace Grid3.Packing
noncomputable section
open Classical
variable {E : Reln} {N : Int} {C : V} {x : Point}
theorem capTwo (large : 32 ≤ N) (nd : C.Nodup)
    (rep : ∀ x ∈ C, proj N x = x) (st : Straight N C E) (hx : x ∈ C) :
    deg E C x ≤ 2 := by
  by_cases ex : ∃ y ∈ C, E x y
  · obtain ⟨y,hy,e⟩ := ex
    obtain ⟨l,p⟩ := pull hy
    obtain ⟨ny,d⟩ := List.nodup_cons.mp (p.nodup_iff.mpr nd)
    have sub : l ⊆ C := fun _ k => p.mem_iff.mp (List.mem_cons_of_mem _ k)
    have u : deg E l x ≤ 1 := by
      apply atMostOne d
      intro z hz w hw ez ew
      obtain ⟨a,b,ea,_,ha,hb,m⟩ := st x hx y hy z (sub hz) e ez
        (fun eq => ny (eq.symm ▸ hz))
      obtain ⟨c,v,ec,_,hc,hv,n⟩ := st x hx y hy w (sub hw) e ew
        (fun eq => ny (eq.symm ▸ hw))
      have ac := localInj large ea ec (ha.trans hc.symm)
      subst c
      have eq : b = v := by
        simp only [opposed,rel] at m n
        apply Prod.ext <;> omega
      rw [rep _ (sub hz)] at hb
      rw [rep _ (sub hw)] at hv
      exact hb.symm.trans ((congrArg _ eq).trans hv)
    unfold deg at *
    rw [← permSum p,total,show bit (E x y) = 1 by simp [bit,e]]
    omega
  · have v : deg E C x = 0 := zeroBits (fun y hy e => ex ⟨y,hy,e⟩)
    omega

end

end Grid3.Packing

-- Actual
namespace Grid3.Packing
noncomputable section
open Classical
variable {N : Int} {C R : V} {D : Point → Prop}
theorem incStraight (g : Region N D C) : Straight N C (incidence N D) := by
  rintro x hx y hy z hz ⟨⟨u,eu,hu⟩,my⟩ ⟨⟨v,ev,hv⟩,mz⟩ ne
  have du := (g.per u y hu).mpr (g.sel _ hy)
  have dv := (g.per v z hv).mpr (g.sel _ hz)
  have neq : u ≠ v := by
    intro eq
    rw [g.rep _ hy] at hu
    rw [g.rep _ hz] at hv
    exact ne (hu.symm.trans ((congrArg _ eq).trans hv))
  refine ⟨u,v,eu,ev,hu,hv,?_⟩
  by_cases m : Mark D x
  · exact sameMark m du dv eu ev neq
  · have mu := (markPeriod g.per _ _ hu).mpr (my.resolve_left m)
    have mv := (markPeriod g.per _ _ hv).mpr (mz.resolve_left m)
    exact aligned mu mv (g.sel x hx) ((edgeComm _ _).mp eu) ((edgeComm _ _).mp ev) neq

theorem actualFrame (g : Region N D C) (conn : Connected N C)
    (nd : C.Nodup) (n : 2 ≤ C.length) :
    Frame N C (Mark D) (Relay D) (incidence N D) := by
  have st := incStraight g
  have ub (x : Point) (hx : x ∈ C) := capTwo g.large nd g.rep st hx
  have dj : ∀ x ∈ C, Mark D x → ¬ Relay D x :=
    fun _ _ m r => notMark m (relayThree g r)
  refine ⟨g.rep, regionGraph g, ?_, st, ?_, dj, ?_, ?_, ?_⟩
  · refine ⟨fun x _ e => noLoop g.large x e.1,?_⟩
    intro x _ y _
    exact ⟨fun e => ⟨linkSymm e.1,e.2.symm⟩,fun e => ⟨linkSymm e.1,e.2.symm⟩⟩
  · rintro x hx y hy ⟨e,a⟩
    refine ⟨a,fun h => dj x hx h.1 (relayOf g hx hy e h.2),?_⟩
    exact a.imp_right (relayOf g hx hy e)
  · intro x hx m
    exact Nat.le_antisymm (ub _ hx) (twoMark g hx m)
  · intro x hx m
    by_cases r : Relay D x
    · simpa [bit,r] using ub _ hx
    · have z : deg (incidence N D) C x = 0 := by
        apply zeroBits
        intro y hy e
        exact r (relayOf g hx hy e.1 (e.2.resolve_left m))
      simp [z]
  · intro x hx
    by_cases m : Mark D x
    · have eq : deg (incidence N D) C x = deg (linked N) C x := by
        apply eqSum
        intro y _
        simp [incidence,m]
      have v := twoMark g hx m
      rw [eq] at v
      simpa [bit,m,dj x hx m] using v
    by_cases r : Relay D x
    · simpa [bit,m,r] using gRelay g hx r
    · simpa [bit,m,r] using minimumOne conn n nd hx

theorem actualBudget (g : Region N D C) (conn : Connected N C) (hr : RingUnion N C R)
    (bs : List (Block N)) (part : Partition C bs) (n : 2 ≤ C.length) :
    3 * C.length + (2 * num C (Mark D) + 3 * total bs pairs) ≤
    2 * internalLoss C R + (3 * C.length - 2 * internalLoss C R) :=
  fromFrame (actualFrame g conn part.1 n) conn hr bs part (by omega)

end

end Grid3.Packing

-- Final
namespace Grid3.Packing
noncomputable section
open Classical
variable {N : Int} {C R : V} {D : Point → Prop}

theorem markSelected (dom : ∀ x, coveredAt D x) {x : Point} (m : Mark D x) : D x := by
  obtain ⟨b,A⟩ := m
  have h : D (tr x b mid) := midForced A (pullCover dom x b mid)
  have k : tr x b mid = x := by cases b <;> simp [tr,mid,shift]
  rwa [k] at h

theorem uniqueOrientation {x : Point} {b c : Bool}
    (A : Exceptional (fun p => D (tr x b p)))
    (B : Exceptional (fun p => D (tr x c p))) : b = c := by
  let p := inv x b (tr x c leftEnd)
  have k : D (tr x b p) := by unfold p; rw [onto]; exact B.left
  have h := A.isolate p k
  cases b <;> cases c <;> try rfl
  all_goals
    simp only [p,inv,rel,mid,tr,shift,edge,dist,leftEnd,rightEnd,inPair,
      Prod.ext_iff,if_true,if_false,Bool.false_eq_true] at h
    omega

theorem trivialBudget (g : Region N D C) (conn : Connected N C) (hr : RingUnion N C R)
    (bs : List (Block N)) (part : Partition C bs) (ne : 0 < C.length) (n : C.length < 2) :
    3 * C.length + (2 * num C (Mark D) + 3 * total bs pairs) ≤
    2 * internalLoss C R + (3 * C.length - 2 * internalLoss C R) := by
  have z : num C (Mark D) = 0 := by
    apply zeroBits
    intro x hx m
    have h := twoMark g hx m
    have h' : deg (incidence N D) C x ≤ C.length := by
      rw [← sumOne]
      apply monoTotal
      intro y _
      unfold bit; split <;> omega
    omega
  have b := geometricBudget C R bs 0 C.length ne conn hr part (by omega) (by omega) (by omega)
  rw [z]; simpa using b

def liftD (N : Int) (S : Point → Prop) (x : Point) := S (proj N x)
def Dominates (N : Int) (S : Point → Prop) :=
  ∀ z, proj N z = z → S z ∨ ∃ u, S u ∧ proj N u = u ∧ hit N u z
def ClosedPart (N : Int) (S : Point → Prop) (C : V) :=
  (∀ x ∈ C, proj N x = x ∧ S x) ∧
  ∀ x ∈ C, ∀ y, proj N y = y → S y → linked N x y → y ∈ C

theorem liftCoverage {S : Point → Prop} (H : Dominates N S) :
    ∀ z, coveredAt (liftD N S) z := by
  intro z
  rcases H _ (reduceProj N z) with s|⟨u,s,pu,v,d,pv⟩
  · exact Or.inl s
  · right
    refine ⟨shift z (rel v u),?_,?_⟩
    · unfold liftD
      rw [← congrShift pv,back,pu]
      exact s
    · simp only [dist,shift,rel] at d ⊢; omega

theorem liftRegion {S : Point → Prop} (large : 32 ≤ N) (H : Dominates N S)
    (part : ClosedPart N S C) : Region N (liftD N S) C := by
  refine ⟨large,?_,liftCoverage H,fun x hx => (part.1 _ hx).1,?_,?_⟩
  · intro x y eq; unfold liftD; rw [eq]
  · intro x hx; unfold liftD; rw [(part.1 x hx).1]; exact (part.1 x hx).2
  · intro x hx y hy e
    exact part.2 x hx _ (reduceProj _ _) hy ⟨y,e,(reduceProj _ _).symm⟩

-- Main theorem: no abstract Frame, no chain inequality and no minimum component size beyond nonemptiness.
theorem torusBudget {S : Point → Prop} (large : 32 ≤ N) (H : Dominates N S)
    (part : ClosedPart N S C) (conn : Connected N C) (hr : RingUnion N C R)
    (bs : List (Block N)) (split : Partition C bs) (ne : 0 < C.length) :
    3 * C.length + (2 * num C (Mark (liftD N S)) + 3 * total bs pairs) ≤
    2 * internalLoss C R + (3 * C.length - 2 * internalLoss C R) := by
  have g := liftRegion large H part
  by_cases h : 2 ≤ C.length
  · exact actualBudget g conn hr bs split h
  · exact trivialBudget g conn hr bs split ne (by omega)

end

end Grid3.Packing

-- LiftPair
namespace Grid3.Packing
set_option maxHeartbeats 1000000
variable {N : Int} {S : Point → Prop}
def outsideShare (N : Int) (S : Point → Prop) (l r z : Point) :=
  (hit N l z ∨ hit N r z) ∧ ∃ u, proj N u = u ∧ S u ∧ u ≠ l ∧ u ≠ r ∧ hit N u z

structure Remaining (N : Int) (S : Point → Prop) (l r : Point) : Prop where
  left : S l
  right : S r
  pair : ∀ u, proj N u = u → S u → (linked N l u ∨ linked N r u) → u = l ∨ u = r
  clean : ∀ u, proj N u = u → S u → ¬ (hit N l u ∨ hit N r u)
  scarce : ∀ z t, outsideShare N S l r z → outsideShare N S l r t → z = t

def coord (N : Int) (x : Point) (b : Bool) (p : Point) := proj N (tr x b p)

theorem coordInj (large : 32 ≤ N) {x p r : Point} {b : Bool}
    (eq : coord N x b p = coord N x b r) (h : dist p r ≤ 8) : p = r := by
  have d := trDist x b p r
  have k : dist (tr x b p) (tr x b r) ≤ 8 := by omega
  simp only [coord,proj,Prod.mk.injEq] at eq
  unfold dist at k
  have a := smallMod large _ _ eq.1 (by omega)
  have c := smallMod large _ _ eq.2 (by omega)
  rw [Prod.ext a c] at d
  simp only [dist] at d
  apply Prod.ext <;> omega

theorem chartHit {x p r : Point} {b : Bool} (e : dist p r = 3) :
    hit N (coord N x b p) (coord N x b r) := by
  let u := tr x b p
  let v := tr x b r
  refine ⟨shift (proj N u) (rel u v),?_,?_⟩
  · have h : dist u v = 3 := (trDist _ _ _ _).trans e
    change dist (proj N u) _ = 3
    simp only [shift,rel,dist] at h ⊢
    omega
  · rw [congrShift (reduceProj N u),back]; rfl

theorem chartEdge {x p r : Point} {b : Bool} (e : edge p r) :
    linked N (coord N x b p) (coord N x b r) := by
  apply linkSymm
  let u := tr x b r
  let v := tr x b p
  refine ⟨shift (proj N u) (rel u v),?_,?_⟩
  · have h : edge u v := by unfold u v edge; rw [trDist]; exact (edgeComm _ _).mp e
    change edge (proj N u) _ 
    simp only [shift,rel,edge,dist] at h ⊢
    omega
  · rw [congrShift (reduceProj N u),back]; exact (reduceProj N v).symm

theorem ringNear {p : Point} (h : ringPair p) : dist mid p ≤ 4 := by
  simp only [ringPair,dist,mid,leftEnd,rightEnd] at *
  omega

theorem liftShare {x z : Point} {b : Bool} (large : 32 ≤ N)
    (h : shared (fun u => liftD N S (tr x b u)) z) :
    outsideShare N S (coord N x b leftEnd) (coord N x b rightEnd) (coord N x b z) := by
  obtain ⟨a,u,d,n,e⟩ := h
  have t := ringNear a
  have l : dist u leftEnd ≤ 8 := by simp only [dist,mid,leftEnd] at e t ⊢; omega
  have r : dist u rightEnd ≤ 8 := by simp only [dist,mid,rightEnd] at e t ⊢; omega
  exact ⟨a.imp (fun w => chartHit w) (fun w => chartHit w),coord N x b u,reduceProj _ _,d,
    fun g => n (Or.inl (coordInj large g l)), fun g => n (Or.inr (coordInj large g r)),chartHit e⟩

theorem liftRemaining {x : Point} {b : Bool} (large : 32 ≤ N)
    (a : Remaining N S (coord N x b leftEnd) (coord N x b rightEnd)) :
    Exceptional (fun u => liftD N S (tr x b u)) := by
  refine ⟨a.left,a.right,?_,?_,?_⟩
  · intro u d e
    have v := a.pair (coord N x b u) (reduceProj _ _) d (e.imp (fun h => chartEdge h) (fun h => chartEdge h))
    rcases v with h|h
    · left; apply coordInj large h; simp only [leftEnd,rightEnd,edge,dist] at e ⊢; omega
    · right; apply coordInj large h; simp only [leftEnd,rightEnd,edge,dist] at e ⊢; omega
  · intro u d r
    exact a.clean (coord N x b u) (reduceProj _ _) d (r.imp (fun h => chartHit h) (fun h => chartHit h))
  · intro z t hz ht
    apply coordInj large (a.scarce _ _ (liftShare large hz) (liftShare large ht))
    have k := ringNear hz.1
    have m := ringNear ht.1
    simp only [dist] at k m ⊢; omega

theorem remainingCharge {x : Point} {b : Bool} (large : 32 ≤ N) (H : Dominates N S)
    (a : Remaining N S (coord N x b leftEnd) (coord N x b rightEnd)) :
    S (proj N x) ∧ Mark (liftD N S) x ∧
    ∀ c, Remaining N S (coord N x c leftEnd) (coord N x c rightEnd) → c = b := by
  have cert := liftRemaining large a
  have m : Mark (liftD N S) x := ⟨b,cert⟩
  exact ⟨markSelected (liftCoverage H) m,m,fun _ h => uniqueOrientation (liftRemaining large h) cert⟩

end Grid3.Packing


-- Geom
namespace Grid3.Packing
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
variable {N : Int} {C B R : V} {p c r z : Point} {S : Point → Prop}
abbrev axial (d : Point) := d = (2,0) ∨ d = (-2,0) ∨ d = (0,2) ∨ d = (0,-2)
def unitSteps : V := [(-1,0),(1,0),(0,-1),(0,1)]
abbrev good (d u : Point) := dist mid u = 1 ∧ dist d u ≠ 3
theorem pairTable : ∀ d ∈ near, 10 ≤ (out d).length →
    axial d ∨ (∃ u ∈ unitSteps, ∃ v ∈ unitSteps, good d u ∧ good d v ∧ diag u v) := by decide
theorem farTable : ∀ d ∈ near, ∀ e ∈ near, 10 ≤ (out d).length →
    10 ≤ (both e (rel d e)).length → dist d e = 8 := by decide

def Hole (N : Int) (C : V) (z : Point) :=
  (∃ p t, proj N p ∈ C ∧ dist p t = 1 ∧ proj N t = z) ∧ ∀ x ∈ C, ¬ hit N x z
def DiagRequest (N : Int) (C : V) :=
  ∃ z t, Hole N C z ∧ Hole N C t ∧ diagonal N z t
def Footprint (N : Int) (C : V) (p c r : Point) :=
  ∀ i, i ∈ C ↔ i = proj N p ∨ i = proj N c ∨ i = proj N r
def AxialRequest (N : Int) (C : V) :=
  ∃ x b, (∀ i, i ∈ C ↔ i = coord N x b leftEnd ∨ i = coord N x b rightEnd) ∧ Hole N C (proj N x)

theorem shiftEq (p t : Point) : dist p (shift p t) = dist mid t := by
  simp only [shift,mid,dist]; omega
theorem transport {x y : Point} (h : proj N x = proj N y) (p : Point) :
    ∃ t, proj N t = proj N p ∧ dist t y = dist p x := by
  refine ⟨shift y (rel x p),?_,?_⟩
  · rw [← congrShift h,back]
  · simp only [shift,rel,dist]; omega
theorem taxi (x y z : Point) : dist x z ≤ dist x y + dist y z := by
  have dim (a b c : Int) : (a-c).natAbs ≤ (a-b).natAbs + (b-c).natAbs := by omega
  exact Nat.le_trans (Nat.add_le_add (dim x.1 y.1 z.1) (dim x.2 y.2 z.2))
    (by unfold dist; omega)
theorem commD (x y : Point) : dist x y = dist y x := by unfold dist; omega

theorem force (H : Dominates N S) (cl : ClosedPart N S C) (h : Hole N C z) :
    proj N z = z ∧ S z := by
  obtain ⟨⟨p,t,hp,d,rfl⟩,none⟩ := h
  refine ⟨reduceProj _ _,?_⟩
  rcases liftCoverage H t with a|⟨u,du,e⟩
  · exact a
  have ed := witnessEdge p t u d e
  have link : linked N (proj N p) (proj N u) := by
    obtain ⟨w,pw,dw⟩ := transport (reduceProj N p).symm u
    refine ⟨w,?_,pw.trans (reduceProj _ _).symm⟩
    apply (edgeComm _ _).mp
    unfold edge; rw [dw]; exact (edgeComm _ _).mp ed
  have mem := cl.2 _ hp _ (reduceProj _ _) du link
  apply False.elim
  apply none _ mem
  obtain ⟨w,pw,dw⟩ := transport (reduceProj N u).symm t
  exact ⟨w,by rw [commD,dw,commD]; exact e,pw⟩

theorem exclusive (cl : ClosedPart N S C) (bl : ClosedPart N S B)
    (dis : ∀ i ∈ C, i ∉ B) (h : Hole N C z) (k : Hole N B z) : False := by
  obtain ⟨⟨p,t,hp,d,eq⟩,_⟩ := h
  obtain ⟨⟨u,v,hu,e,ev⟩,_⟩ := k
  obtain ⟨w,pw,dw⟩ := transport (ev.trans eq.symm) u
  have he : p = w ∨ edge p w := by
    rw [e] at dw
    have unit (a b : Point) (h : dist a b = 1) :
        (a.1=b.1 ∧ (a.2=b.2+1 ∨ a.2=b.2-1)) ∨ (a.2=b.2 ∧ (a.1=b.1+1 ∨ a.1=b.1-1)) := by
      unfold dist at h; omega
    have a := unit p t d
    have b := unit w t dw
    simp only [Prod.ext_iff,edge,dist]; omega
  apply dis _ hp
  rcases he with a|a
  · rw [a,pw]; exact hu
  · obtain ⟨y,py,dy⟩ := transport (pw.trans (reduceProj N u).symm) p
    refine bl.2 _ hu _ (reduceProj _ _) (cl.1 _ hp).2 ⟨y,?_,py.trans (reduceProj _ _).symm⟩
    apply (edgeComm _ _).mp
    unfold edge; rw [dy]; exact a

theorem nearHit (large : 32 ≤ N) (d : dist p z ≤ 9)
    (h : hit N (proj N p) (proj N z)) : dist p z = 3 := by
  obtain ⟨u,e,eq⟩ := h
  obtain ⟨w,pw,dw⟩ := transport (reduceProj N p) u
  have a := pw.trans eq
  have small (i j : Int) (f : i % N = j % N) (k : (i-j).natAbs ≤ 12) : i = j := by
    have dvd := Int.natAbs_dvd_natAbs.mpr (Int.dvd_of_emod_eq_zero
      (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp f))
    by_cases b : (i-j).natAbs = 0
    · omega
    · have := Nat.le_of_dvd (by omega) dvd; omega
  have g : dist p w = 3 := by rw [commD p w,dw,commD u]; exact e
  have wz : dist w z ≤ 12 := by have k := taxi w p z; rw [commD w p] at k; omega
  simp only [proj,Prod.mk.injEq] at a
  unfold dist at wz
  have zz := Prod.ext (small _ _ a.1 (by omega)) (small _ _ a.2 (by omega))
  exact zz ▸ g

theorem makeHole (large : 32 ≤ N) (fp : Footprint N C p c r)
    (d : dist p z = 1) (e : dist c z ≤ 9) (f : dist r z ≤ 9)
    (a : dist c z ≠ 3) (b : dist r z ≠ 3) : Hole N C (proj N z) := by
  refine ⟨⟨p,z,(fp _).mpr (Or.inl rfl),d,rfl⟩,?_⟩
  intro i hi h
  rcases (fp i).mp hi with rfl|rfl|rfl
  · have := nearHit large (p:=p) (z:=z) (by omega) h; omega
  · exact a (nearHit large e h)
  · exact b (nearHit large f h)

end Grid3.Packing

-- Leaf
namespace Grid3.Packing
set_option maxHeartbeats 1500000
variable {N : Int} {C R : V} {p c r : Point}
theorem seeProj {l : V} (h : seen N l p) : seen N l (proj N p) := by
  rintro z ⟨u,hu,rfl⟩
  exact oldHit h (reduceProj _ _) hu
def firstRing (N : Int) (c : Point) := steps.map (fun t => proj N (shift c t))
theorem firstSeen (N : Int) (c : Point) : seen N (firstRing N c) c := by
  rintro _ ⟨u,h,rfl⟩
  exact List.mem_map.mpr ⟨rel c u,stepOf _ _ h,congrArg _ (back _ _)⟩

theorem pairCap (h : RingUnion N C R) (a : ∀ i ∈ C, i = proj N c ∨ i = proj N p) :
    R.length ≤ 12 + (out (rel p c)).length := by
  let l := firstRing N c ++ (fresh p c).map (proj N)
  have k : R.length ≤ l.length := by
    apply cardBound _ _ h.1
    intro z hz
    obtain ⟨i,hi,g⟩ := (h.2 z).mp hz
    rcases a i hi with rfl|rfl
    · exact seeProj (keep (firstSeen N c) _) _ g
    · exact seeProj (addOne (firstSeen N c) rfl) _ g
  simpa only [l,firstRing,fresh,List.length_append,List.length_map,show steps.length = 12 from rfl] using k

theorem tripleCap (h : RingUnion N C R)
    (a : ∀ i ∈ C, i = proj N c ∨ i = proj N p ∨ i = proj N r) :
    R.length ≤ 12 + (out (rel p c)).length + (both (rel r c) (rel r p)).length := by
  let l := firstRing N c ++ (fresh p c).map (proj N)
  let m := l ++ (both (rel r c) (rel r p)).map (fun t => proj N (shift r t))
  have hc : seen N l c := keep (firstSeen N c) _
  have hp : seen N l p := addOne (firstSeen N c) rfl
  have hr : seen N m r := addTwo hc hp rfl rfl
  have k : R.length ≤ m.length := by
    apply cardBound _ _ h.1
    intro z hz
    obtain ⟨i,hi,g⟩ := (h.2 z).mp hz
    rcases a i hi with rfl|rfl|rfl
    · exact seeProj (keep hc _) _ g
    · exact seeProj (keep hp _) _ g
    · exact seeProj hr _ g
  simpa only [m,l,firstRing,fresh,List.length_append,List.length_map,show steps.length = 12 from rfl] using k

theorem diagProj {u v : Point} (d : diag u v) (p : Point) (N : Int) :
    diagonal N (proj N (shift p u)) (proj N (shift p v)) := by
  let i := shift p u
  let j := shift p v
  refine ⟨shift (proj N i) (rel i j),?_,?_⟩
  · have h : diag i j := by simp only [diag,i,j,shift] at *; omega
    change diag (proj N i) _
    simp only [diag,shift,rel] at h ⊢; omega
  · rw [congrShift (reduceProj N i),back]; exact (reduceProj _ _).symm

theorem leafHole (large : 32 ≤ N) (fp : Footprint N C p c r)
    (e : edge p c) (far : r = p ∨ dist p r = 8)
    {u : Point} (g : good (rel p c) u) : Hole N C (proj N (shift p u)) := by
  have h : dist p (shift p u) = 1 := (shiftEq _ _).trans g.1
  have n : dist c (shift p u) ≠ 3 := by
    rw [← commonShift p c (shift p u)]
    have t : rel p (shift p u) = u := by simp [rel,shift,Prod.ext_iff] <;> omega
    rw [t]; exact g.2
  have k := taxi c p (shift p u)
  rw [commD c p] at k
  have t := taxi r p (shift p u)
  rw [commD r p] at t
  have w := taxi p (shift p u) r
  rw [commD (shift p u) r] at w
  have dis : dist p r = 0 ∨ dist p r = 8 := far.imp_left (by intro a; simp [a,dist])
  unfold edge at e
  exact makeHole large fp h (by omega) (by omega) n (by omega)

theorem dup {P Q : Prop} : (P ∨ Q ∨ P) ↔ P ∨ Q := by
  constructor
  · rintro (a|a|a)
    · exact Or.inl a
    · exact Or.inr a
    · exact Or.inl a
  · exact Or.imp_right Or.inl

theorem axialHole (large : 32 ≤ N) {x : Point} {b : Bool}
    (h : ∀ i, i ∈ C ↔ i = coord N x b leftEnd ∨ i = coord N x b rightEnd) :
    AxialRequest N C := by
  refine ⟨x,b,h,?_⟩
  let l := tr x b leftEnd
  let j := tr x b rightEnd
  have f : Footprint N C l j l := by
    intro i
    rw [h]; unfold coord l j; exact dup.symm
  have a : dist l x = 1 := by cases b <;> simp [dist,l,tr,shift,leftEnd] <;> omega
  have z : dist j x = 1 := by cases b <;> simp [dist,j,tr,shift,rightEnd] <;> omega
  exact makeHole large f a (by omega) (by omega) (by omega) (by omega)

theorem axialForm (large : 32 ≤ N) (fp : Footprint N C p c p)
    (a : axial (rel p c)) : AxialRequest N C := by
  have form (x : Point) (b : Bool)
      (h : (p = tr x b leftEnd ∧ c = tr x b rightEnd) ∨
        (p = tr x b rightEnd ∧ c = tr x b leftEnd)) : AxialRequest N C := by
    apply axialHole (x:=x) (b:=b) large
    intro i
    rw [fp]
    unfold coord
    rcases h with ⟨h,k⟩|⟨h,k⟩ <;> rw [h,k]
    · exact dup
    · exact dup.trans or_comm
  rcases a with h|h|h|h
  · apply form (p.1+1,p.2) false
    simp [tr,shift,leftEnd,rightEnd,rel,Prod.ext_iff] at h ⊢; omega
  · apply form (p.1-1,p.2) false
    simp [tr,shift,leftEnd,rightEnd,rel,Prod.ext_iff] at h ⊢; omega
  · apply form (p.1,p.2+1) true
    simp [tr,shift,leftEnd,rightEnd,rel,Prod.ext_iff] at h ⊢; omega
  · apply form (p.1,p.2-1) true
    simp [tr,shift,leftEnd,rightEnd,rel,Prod.ext_iff] at h ⊢; omega

theorem classifyLeaf (large : 32 ≤ N) (fp : Footprint N C p c r)
    (e : edge p c) (far : r = p ∨ dist p r = 8)
    (er : r = p ∨ edge r c) (cost : 10 ≤ (out (rel p c)).length) :
    DiagRequest N C ∨ AxialRequest N C := by
  rcases pairTable _ (nearOf p c e) cost with a|⟨u,_,v,_,gu,gv,d⟩
  · rcases far with rfl|f
    · exact Or.inr (axialForm large fp a)
    · have l : dist p c = 2 := by
        simp only [axial,rel,Prod.ext_iff] at a; unfold dist; omega
      have t := taxi p c r
      rw [commD c r] at t
      rcases er with rfl|b
      · simp [dist] at f
      · unfold edge at b; omega
  · exact Or.inl ⟨_,_,leafHole large fp e far gu,leafHole large fp e far gv,diagProj d _ _⟩

end Grid3.Packing

-- Classify
namespace Grid3.Packing
set_option maxHeartbeats 1500000
variable {N : Int} {C R : V} {p c r : Point}

theorem oddOne (large : 32 ≤ N) (fp : Footprint N C p p p) : DiagRequest N C := by
  have h (u : Point) (d : dist mid u = 1) := by
    have k := (shiftEq p u).trans d
    exact makeHole large fp k (by omega) (by omega) (by omega) (by omega)
  exact ⟨_,_,h (1,0) (by decide),h (0,1) (by decide),diagProj (by decide) p N⟩

theorem tripleCase (large : 32 ≤ N) (hr : RingUnion N C R) (poor : 32 ≤ R.length)
    (fp : Footprint N C p c r) (ep : edge p c) (er : edge r c) :
    DiagRequest N C ∨ AxialRequest N C := by
  have cap := tripleCap (p:=p) (c:=c) (r:=r) hr (fun i hi => by
    rcases (fp i).mp hi with h|h|h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h))
  have a := nearOf p c ep
  have b := nearOf r c er
  have l := (table _ a).1
  have m := (table _ b).1
  have up : (both (rel r c) (rel r p)).length ≤ (out (rel r c)).length :=
    (List.filter_sublist _).length_le
  have eq : rel (rel p c) (rel r c) = rel r p := by
    simp only [rel,Prod.mk.injEq]; omega
  have d := farTable _ a _ b (by omega) (by rw [eq]; omega)
  have dr : dist p r = 8 := by
    have t : dist (rel p c) (rel r c) = dist p r := by
      simp only [rel,dist]
      rw [show c.1 - p.1 - (c.1 - r.1) = r.1 - p.1 by omega,
        show c.2 - p.2 - (c.2 - r.2) = r.2 - p.2 by omega]
      exact commD r p
    exact t.symm.trans d
  exact classifyLeaf large fp ep (.inr dr) (.inr er) (by omega)

theorem hub (h : Connected N [p,c,r]) (nd : [p,c,r].Nodup) :
    (linked N p c ∧ linked N p r) ∨ (linked N c p ∧ linked N c r) ∨
    (linked N r p ∧ linked N r c) := by
  simp at nd
  have bump (x y : Point) (hx : x ∈ [p,c,r]) (hy : y ∈ [p,c,r]) (n : y ≠ x) :
      ∃ z ∈ [p,c,r], z ≠ x ∧ linked N x z := by
    obtain ⟨z,hz,k,u,_,eq,e⟩ := h (fun t => t = x) ⟨x,hx,rfl⟩ ⟨y,hy,n⟩
    exact ⟨z,hz,k,eq ▸ linkSymm e⟩
  obtain ⟨u,hu,nu,e⟩ := bump p c (by simp) (by simp) (Ne.symm nd.1.1)
  obtain ⟨v,hv,nv,f⟩ := bump c r (by simp) (by simp) (Ne.symm nd.2)
  obtain ⟨w,hw,nw,g⟩ := bump r p (by simp) (by simp) nd.1.2
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu hv hw
  rcases hu with t|t|t
  · exact False.elim (nu t)
  · subst u
    rcases hw with t|t|t
    · subst w; exact Or.inl ⟨e,linkSymm g⟩
    · subst w; exact Or.inr (Or.inl ⟨linkSymm e,linkSymm g⟩)
    · exact False.elim (nw t)
  · subst u
    rcases hv with t|t|t
    · subst v; exact Or.inl ⟨linkSymm f,e⟩
    · exact False.elim (nv t)
    · subst v; exact Or.inr (Or.inr ⟨linkSymm e,linkSymm f⟩)

theorem classifyPoor (large : 32 ≤ N) (canon : ∀ i ∈ C, proj N i = i)
    (nd : C.Nodup) (co : Connected N C) (hr : RingUnion N C R)
    (poor : 2 * internalLoss C R < 3 * C.length) :
    DiagRequest N C ∨ AxialRequest N C := by
  have low := baseline C R nd co hr
  unfold internalLoss at poor
  have sz : C.length ≤ 3 := by unfold internalLoss at low; omega
  match C with
  | [] => simp at poor
  | [x] =>
    apply Or.inl
    exact oddOne (p:=x) large (by intro i; simp [canon x (by simp)])
  | [x,y] =>
    have ne : y ≠ x := by simp at nd; exact Ne.symm nd
    obtain ⟨i,hi,ni,j,_,eq,h⟩ := co (fun k => k = x)
      ⟨x,by simp,rfl⟩ ⟨y,by simp,ne⟩
    have iy : i = y := by simpa [ni] using hi
    subst i; subst j
    obtain ⟨p,e,a⟩ := linkSymm h
    have b := canon x (by simp)
    rw [canon y (by simp)] at a
    have cap := pairCap (c:=x) (p:=p) hr (by intro t ht; simpa [a,b] using ht)
    simp only [List.length_cons,List.length_nil] at poor
    have fp : Footprint N [x,y] p x p := by
      intro i; rw [dup,a,b]; simp [or_comm]
    exact classifyLeaf large fp ((edgeComm _ _).mp e) (.inl rfl) (.inl rfl) (by omega)
  | [x,y,z] =>
    simp only [List.length_cons,List.length_nil] at poor
    have applyHub (i j k : Point) (e : linked N i j) (f : linked N i k)
        (m : ∀ t, t ∈ [x,y,z] ↔ t = j ∨ t = i ∨ t = k) :
        DiagRequest N [x,y,z] ∨ AxialRequest N [x,y,z] := by
      obtain ⟨p,hp,a⟩ := e
      obtain ⟨r,hv,b⟩ := f
      rw [canon j ((m j).mpr (Or.inl rfl))] at a
      rw [canon k ((m k).mpr (Or.inr (Or.inr rfl)))] at b
      have fp : Footprint N [x,y,z] p i r := by
        intro t; rw [a,b,canon i ((m i).mpr (.inr (.inl rfl)))]; exact m t
      exact tripleCase large hr (by omega) fp ((edgeComm _ _).mp hp) ((edgeComm _ _).mp hv)
    rcases hub co nd with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩ <;>
      exact applyHub _ _ _ a b (by intro t; simp [or_comm,or_left_comm,or_assoc])
  | _::_::_::_::_ => simp at sz

end Grid3.Packing

-- Dispatch
namespace Grid3.Packing
variable {N : Int} {C B R : V} {x y z : Point} {S : Point → Prop}
theorem diagLink (a : diagonal N x y) : linked N x y := by
  obtain ⟨u,h,e⟩ := a
  exact ⟨u,Or.inl (by simp [dist,h.1,h.2]),e⟩
theorem diagDistinct (large : 32 ≤ N) (a : diagonal N x y) : x ≠ y := by
  intro eq; subst y
  exact noLoop large x (diagLink a)
def demand (C R : V) := 3 * C.length - 2 * internalLoss C R
inductive Ticket (N : Int) (S : Point → Prop) (C R : V) : Type where
  | none (paid : demand C R = 0)
  | diagPair (u v : Point) (hu : Hole N C u) (hv : Hole N C v)
      (adj : diagonal N u v) (cost : demand C R ≤ 3)
  | endpoint (u : Point) (mem : u ∈ C) (covered : ∃ y, S y ∧ proj N y = y ∧ hit N y u)
      (cost : demand C R ≤ 2)
  | share (u v : Point) (ne : u ≠ v) (hu : u ∈ R) (hv : v ∈ R)
      (xu : ∃ y, S y ∧ proj N y = y ∧ y ∉ C ∧ hit N y u)
      (xv : ∃ y, S y ∧ proj N y = y ∧ y ∉ C ∧ hit N y v)
      (cost : demand C R ≤ 2)
  | marked (u : Point) (hole : Hole N C u) (m : Mark (liftD N S) u)
      (cost : demand C R ≤ 2)
theorem hitRev (can : proj N x = x) (h : hit N x y) : hit N y x := by
  obtain ⟨v,d,rfl⟩ := h
  obtain ⟨u,a,b⟩ := transport (reduceProj N v).symm x
  exact ⟨u,by rw [commD,b]; exact d,a.trans can⟩
theorem axialDispatch (large : 32 ≤ N) (H : Dominates N S) (cl : ClosedPart N S C)
    (nd : C.Nodup) (co : Connected N C) (hr : RingUnion N C R)
    (a : AxialRequest N C) : Nonempty (Ticket N S C R) := by
  classical
  obtain ⟨p,b,k,hole⟩ := a
  let l := coord N p b leftEnd
  let r := (coord N p b rightEnd)
  change ∀ i, i ∈ C ↔ i = l ∨ i = r at k
  have ml := (k l).mpr (Or.inl rfl)
  have mr := (k r).mpr (Or.inr rfl)
  have sz : C.length = 2 := by
    have u := cardBound C [l,r] nd (by intro i h; simpa using (k i).mp h)
    have diff : l ≠ r := by
      intro eq
      exact (by decide : leftEnd ≠ rightEnd) (coordInj large eq (by decide))
    have t := cardBound [l,r] C (by simp [diff]) (by
      intro i h; apply (k i).mpr; simpa using h)
    simp only [List.length_cons,List.length_nil] at u t; omega
  have cost : demand C R ≤ 2 := by
    have := baseline C R nd co hr
    unfold demand; omega
  by_cases paid : ∃ i ∈ C, ∃ y, S y ∧ proj N y = y ∧ hit N y i
  · obtain ⟨i,hi,t⟩ := paid
    exact ⟨.endpoint i hi t cost⟩
  have decomp (z) (s : outsideShare N S l r z) : z ∈ R ∧
      ∃ y, S y ∧ proj N y = y ∧ y ∉ C ∧ hit N y z := by
    obtain ⟨e,y,cy,sy,nl,nr,hy⟩ := s
    refine ⟨(hr.2 _).mpr ?_,y,sy,cy,fun h => ((k _).mp h).elim nl nr,hy⟩
    exact e.elim (fun v => ⟨l,ml,v⟩) (fun v => ⟨r,mr,v⟩)
  by_cases du : ∃ u v, outsideShare N S l r u ∧ outsideShare N S l r v ∧ u ≠ v
  · obtain ⟨u,v,g,f,n⟩ := du
    exact ⟨.share u v n (decomp _ g).1 (decomp _ f).1 (decomp _ g).2 (decomp _ f).2 cost⟩
  have rem : Remaining N S l r := by
    refine ⟨(cl.1 _ ml).2,(cl.1 _ mr).2,?_,?_,?_⟩
    · intro y cy sy e
      apply (k y).mp
      exact e.elim (cl.2 _ ml _ cy sy) (cl.2 _ mr _ cy sy)
    · intro y cy sy e
      apply paid
      exact e.elim (fun h => ⟨l,ml,y,sy,cy,hitRev (cl.1 _ ml).1 h⟩)
        (fun h => ⟨r,mr,y,sy,cy,hitRev (cl.1 _ mr).1 h⟩)
    · intro u v f g
      exact Classical.byContradiction (fun ne => du ⟨u,v,f,g,ne⟩)
  have m : Mark (liftD N S) p := ⟨b,liftRemaining large rem⟩
  have per := (liftRegion large H cl).per
  exact ⟨.marked _ hole ((markPeriod per _ _ (reduceProj N p)).mpr m) cost⟩

theorem dispatch (large : 32 ≤ N) (H : Dominates N S) (cl : ClosedPart N S C)
    (nd : C.Nodup) (co : Connected N C) (hr : RingUnion N C R) :
    Nonempty (Ticket N S C R) := by
  by_cases poor : 2 * internalLoss C R < 3 * C.length
  · rcases classifyPoor large (fun i hi => (cl.1 i hi).1) nd co hr poor with ⟨u,v,a,b,d⟩|a
    · have low := baseline C R nd co hr
      exact ⟨.diagPair u v a b d (by unfold demand; omega)⟩
    · exact axialDispatch large H cl nd co hr a
  · exact ⟨.none (by unfold demand; omega)⟩

end Grid3.Packing

-- Route
namespace Grid3.Packing
noncomputable section
open Classical
variable {N : Int} {C B R : V} {S : Point → Prop}
structure Claim (N : Int) (S : Point → Prop) where
  src : V
  rings : V
  cl : ClosedPart N S src
  ticket : Ticket N S src rings
def Separate (a b : Claim N S) := ∀ i ∈ a.src, i ∉ b.src
def routed (C : V) (a : Claim N S) : List (Block N) :=
  match a.ticket with
  | .diagPair u v _ _ d _ => if u ∈ C then [.two u v d] else []
  | _ => []
def routedAll (C : V) (ds : List (Claim N S)) := ds.flatMap (routed C)
def diagonalCount (C : V) (a : Claim N S) := total (routed C a) pairs

theorem inRoute {a : Claim N S} {x : Point}
    (h : x ∈ (routed C a).flatMap pts) : Hole N a.src x := by
  unfold routed at h
  cases eq : a.ticket with
  | diagPair u v hu hv e cost =>
    by_cases m : u ∈ C
    · simp [eq,m,pts] at h
      rcases h with rfl|rfl <;> assumption
    · simp [eq,m] at h
  | _ => simp [eq] at h

theorem routeInside (H : Dominates N S) (cl : ClosedPart N S C)
    {a : Claim N S} {x : Point} (h : x ∈ (routed C a).flatMap pts) : x ∈ C := by
  unfold routed at h
  cases eq : a.ticket with
  | diagPair u v hu hv e cost =>
    by_cases m : u ∈ C
    · simp [eq,m,pts] at h
      rcases h with rfl|rfl
      · assumption
      · have k := force H a.cl hv
        exact cl.2 _ m _ k.1 k.2 (diagLink e)
    · simp [eq,m] at h
  | _ => simp [eq] at h

theorem routeND (large : 32 ≤ N) (a : Claim N S) : ((routed C a).flatMap pts).Nodup := by
  unfold routed
  cases a.ticket with
  | diagPair u v hu hv e cost =>
    by_cases m : u ∈ C <;> simp [m,pts,diagDistinct large e]
  | _ => simp

theorem ndJoin {a b : V} (ha : a.Nodup) (hb : b.Nodup) (d : ∀ x ∈ a, x ∉ b) :
    (a ++ b).Nodup := by
  induction a with
  | nil => exact hb
  | cons x xs ih =>
    obtain ⟨n,t⟩ := List.nodup_cons.mp ha
    apply List.nodup_cons.mpr
    exact ⟨fun h => (List.mem_append.mp h).elim n (d x (by simp)),ih t (fun y hy => d y (by simp [hy]))⟩

theorem routeFacts (large : 32 ≤ N) (H : Dominates N S) (cl : ClosedPart N S C)
    (ds : List (Claim N S)) (sep : ds.Pairwise Separate) :
    ((routedAll C ds).flatMap pts).Nodup ∧ ((routedAll C ds).flatMap pts ⊆ C) ∧
    total (routedAll C ds) pairs = total ds (diagonalCount C) := by
  induction ds with
  | nil => simp [routedAll,total]
  | cons a ds ih =>
    obtain ⟨s,t⟩ := List.pairwise_cons.mp sep
    obtain ⟨k,l,m⟩ := ih t
    change ((routed C a ++ routedAll C ds).flatMap pts).Nodup ∧
      (routed C a ++ routedAll C ds).flatMap pts ⊆ C ∧ _
    rw [List.flatMap_append]
    refine ⟨ndJoin (routeND large a) k ?_,?_,?_⟩
    · intro x hx hy
      obtain ⟨b,hb,p⟩ := List.mem_flatMap.mp hy
      obtain ⟨d,hd,db⟩ := List.mem_flatMap.mp hb
      exact exclusive a.cl d.cl (s d hd) (inRoute hx)
        (inRoute (C:=C) (List.mem_flatMap.mpr ⟨b,db,p⟩))
    · exact fun x hx => (List.mem_append.mp hx).elim (fun f => routeInside H cl f) (fun f => l f)
    · change total (routed C a ++ routedAll C ds) pairs = _
      rw [totalAppend,m,total]; rfl

theorem removePart (a rest C : V) (nd : C.Nodup) (ha : (a ++ rest).Nodup)
    (inc : a ++ rest ⊆ C) : ∃ l, (a ++ l).Perm C ∧ l.Nodup ∧ rest.Nodup ∧ rest ⊆ l := by
  induction a generalizing C with
  | nil => exact ⟨C,.refl _,nd,ha,inc⟩
  | cons x xs ind =>
    obtain ⟨l,p⟩ := pull (inc (by simp : x ∈ (x::xs) ++ rest))
    have n := List.nodup_cons.mp ha
    have q : xs ++ rest ⊆ l := by
      intro y hy
      have u := p.mem_iff.mpr (inc (List.mem_cons_of_mem x hy))
      exact (List.mem_cons.mp u).resolve_left (fun e => n.1 (e ▸ hy))
    obtain ⟨w,t,a',b',c'⟩ := ind l (List.nodup_cons.mp (p.nodup_iff.mpr nd)).2 n.2 q
    exact ⟨w,(t.cons x).trans p,a',b',c'⟩

theorem completeBlocks (C : V) (nd : C.Nodup) (bs : List (Block N))
    (h : (bs.flatMap pts).Nodup) (sub : bs.flatMap pts ⊆ C) :
    ∃ t : List (Block N), Partition C t ∧ total t pairs = total bs pairs ∧
      ∃ rest, t = bs ++ rest := by
  induction bs generalizing C with
  | nil =>
    refine ⟨C.map (@Block.one N),⟨nd,?_⟩,?_,_,rfl⟩
    · clear nd sub; induction C with
      | nil => exact .refl _
      | cons x xs ih => exact ih.cons x
    · clear nd sub; induction C with
      | nil => rfl
      | cons x xs ih => simpa [total,pairs] using ih
  | cons b bs ih =>
    simp only [List.flatMap_cons] at sub h
    obtain ⟨l,p,u,v,k⟩ := removePart _ _ _ nd h sub
    obtain ⟨t,⟨_,q⟩,z,r,eq⟩ := ih l u v k
    exact ⟨b::t,⟨nd,(List.Perm.append_left (pts b) q).trans p⟩,by rw [total,total,z],r,by rw [eq];rfl⟩

end

end Grid3.Packing

-- Credit
namespace Grid3.Packing
noncomputable section
open Classical
variable {N : Int} {C B R : V} {S : Point → Prop}
abbrev Batch (N : Int) (S : Point → Prop) := List (Claim N S)
def markAt (x : Point) (a : Claim N S) : Nat :=
  match a.ticket with
  | .marked u _ _ _ => bit (u = x)
  | _ => 0

theorem markInfo (x : Point) (a : Claim N S) (n : markAt x a ≠ 0) :
    Hole N a.src x ∧ Mark (liftD N S) x ∧ markAt x a = 1 := by
  unfold markAt at *
  cases eq : a.ticket with
  | marked u h m k =>
    by_cases b : u = x
    · subst u; exact ⟨h,m,by simp [bit]⟩
    · simp [eq,bit,b] at n
  | _ => simp [eq] at n

theorem uniqueDebit {α : Type} (l : List α) (P : α → α → Prop)
    (sep : l.Pairwise P) (f : α → Nat) (k : Nat)
    (small : ∀ a, f a ≤ k)
    (one : ∀ a b, P a b → f a ≠ 0 → f b = 0) : total l f ≤ k := by
  induction l with
  | nil => simp [total]
  | cons a l ih =>
    obtain ⟨w,t⟩ := List.pairwise_cons.mp sep
    by_cases n : f a = 0
    · simpa [total,n] using ih t
    · have z := monoTotal l f (fun _ => 0) (fun b h => Nat.le_of_eq (one a b (w b h) n))
      have zz : ∀ l' : List α, total l' (fun _ => 0) = 0 := by
        intro l'; induction l' <;> simp_all only [total,Nat.add_zero]
      rw [zz] at z; rw [total]; have := small a; omega

theorem markCap (ds : Batch N S) (sep : ds.Pairwise Separate) (x : Point) :
    total ds (markAt x) ≤ bit (Mark (liftD N S) x) := by
  apply uniqueDebit ds Separate sep
  · intro a
    by_cases n : markAt x a = 0
    · simp [n]
    obtain ⟨_,m,e⟩ := markInfo x a n
    simp [e,bit,m]
  · intro a b s n
    exact Classical.byContradiction (fun h =>
      exclusive a.cl b.cl s (markInfo x a n).1 (markInfo x b h).1)

def pay (C : V) (a : Claim N S) :=
  2 * total C (fun x => markAt x a) + 3 * diagonalCount C a

theorem thrice {α : Type} (l : List α) (f : α → Nat) :
    total l (fun x => 3 * f x) = 3 * total l f := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [total]; omega

theorem donorBound (large : 32 ≤ N) (H : Dominates N S) (cl : ClosedPart N S C)
    (nd : C.Nodup) (co : Connected N C) (hr : RingUnion N C R) (ne : 0 < C.length)
    (ds : Batch N S) (sep : ds.Pairwise Separate) :
    3 * C.length + total ds (pay C) ≤ 2 * internalLoss C R + demand C R := by
  obtain ⟨n,s,e⟩ := routeFacts large H cl ds sep
  obtain ⟨bs,p,k,_⟩ := completeBlocks C nd _ n s
  have b := torusBudget large H cl co hr bs p ne
  rw [k,e] at b
  have m := monoTotal C _ _ (fun x _ => markCap ds sep x)
  rw [swapTotal C ds markAt] at m
  unfold pay demand
  rw [plusTotal,twice,thrice]
  unfold num at b; omega

end

end Grid3.Packing

-- Balance
namespace Grid3.Packing
noncomputable section
open Classical
variable {N : Int} {S : Point → Prop} {ds : Batch N S} {z : Point}
def owners (ds : Batch N S) (x : Point) := total ds (fun a => bit (x ∈ a.src))
def multiplicity (ds : Batch N S) (x : Point) := total ds (fun a => bit (x ∈ a.rings))
def valid (a : Claim N S) := a.src.Nodup ∧ Connected N a.src ∧
    RingUnion N a.src a.rings ∧ 0 < a.src.length
structure Complete (ds : Batch N S) : Prop where
  sep : ds.Pairwise Separate
  ok : ∀ a ∈ ds, valid a
  all : ∀ x, proj N x = x → S x → ∃ a ∈ ds, x ∈ a.src

theorem ownerBound (h : Complete ds) (x : Point) : owners ds x ≤ 1 := by
  apply uniqueDebit ds Separate h.sep
  · intro a; unfold bit; split <;> omega
  · intro a b s n
    by_cases m : x ∈ a.src
    · simp [bit,s x m]
    · simp [bit,m] at n

theorem positive {α : Type} {l : List α} {f : α → Nat} {a : α} (h : a ∈ l) :
    f a ≤ total l f := by
  induction l with
  | nil => simp at h
  | cons b t ih =>
    rw [total]
    rcases List.mem_cons.mp h with rfl|k
    · omega
    · have := ih k; omega

theorem positiveTwo {α : Type} {l : List α} {f : α → Nat} {a b : α}
    (ha : a ∈ l) (hb : b ∈ l) (ne : a ≠ b) :
    f a + f b ≤ total l f := by
  induction l with
  | nil => simp at ha
  | cons c t ih =>
    rw [total]
    rcases List.mem_cons.mp ha with rfl|h
    · have k := positive (f:=f) ((List.mem_cons.mp hb).resolve_left (Ne.symm ne)); omega
    rcases List.mem_cons.mp hb with rfl|k
    · have := positive (f:=f) h; omega
    · have := ih h k; omega

theorem ringPositive (h : Complete ds)
    (cov : ∃ y, S y ∧ proj N y = y ∧ hit N y z) : 1 ≤ multiplicity ds z := by
  obtain ⟨y,sy,cy,e⟩ := cov
  obtain ⟨a,ha,m⟩ := h.all _ cy sy
  have mem := ((h.ok a ha).2.2.1.2 z).mpr ⟨y,m,e⟩
  have k := positive (f:=fun b => bit (z ∈ b.rings)) ha
  dsimp only at k
  rw [show bit (z ∈ a.rings) = 1 by simp [bit,mem]] at k
  exact k

theorem ringTwo (h : Complete ds) {a : Claim N S} (ha : a ∈ ds) (m : z ∈ a.rings)
    (cov : ∃ y, S y ∧ proj N y = y ∧ y ∉ a.src ∧ hit N y z) :
    2 ≤ multiplicity ds z := by
  obtain ⟨y,sy,cy,n,e⟩ := cov
  obtain ⟨b,hb,q⟩ := h.all _ cy sy
  have mem := ((h.ok b hb).2.2.1.2 z).mpr ⟨y,q,e⟩
  have k := positiveTwo (f:=fun t => bit (z ∈ t.rings)) ha hb (by intro eq; subst b; contradiction)
  dsimp only at k
  rw [show bit (z ∈ a.rings) = 1 by simp [bit,m],show bit (z ∈ b.rings) = 1 by simp [bit,mem]] at k
  exact k

def bonus (ds : Batch N S) (z : Point) (a : Claim N S) :=
  (if 1 ≤ multiplicity ds z then 2 * bit (z ∈ a.src) else 0) +
  (if 2 ≤ multiplicity ds z then bit (z ∈ a.rings) else 0)
def reserve (ds : Batch N S) (z : Point) :=
  2 * (multiplicity ds z - 1) + 2 * min (owners ds z) (multiplicity ds z)

theorem bonusBound (h : Complete ds) (z : Point) :
    total ds (bonus ds z) ≤ reserve ds z := by
  have o := ownerBound h z
  have zero : ∀ t : Batch N S, total t (fun _ => 0) = 0 := by
    intro t; induction t <;> simp_all only [total,Nat.add_zero]
  unfold bonus reserve
  rw [plusTotal]
  by_cases a : 1 ≤ multiplicity ds z
  · simp only [if_pos a,twice]
    by_cases b : 2 ≤ multiplicity ds z
    · simp only [if_pos b]
      unfold multiplicity owners at *; omega
    · simp only [if_neg b,zero]
      unfold multiplicity owners at *; omega
  · have b : ¬ 2 ≤ multiplicity ds z := by omega
    simp only [if_neg a,if_neg b,zero]; omega

end

end Grid3.Packing

-- Aggregate
namespace Grid3.Packing
noncomputable section
open Classical
variable {N : Int} {S : Point → Prop} {ds : Batch N S} {V₀ : V}
def Full (N : Int) (V₀ : V) := V₀.Nodup ∧ ∀ x, x ∈ V₀ ↔ proj N x = x
def send (a b : Claim N S) := pay a.src b
def due (a : Claim N S) := demand a.src a.rings
def lossAt (a : Claim N S) := internalLoss a.src a.rings
def cells (a : Claim N S) := a.src.length
def spanAt (a : Claim N S) := a.rings.length

theorem received (H : Dominates N S) (h : Complete ds) (f : Full N V₀) (a : Claim N S) (ha : a ∈ ds) :
    due a ≤ total ds (fun b => send b a) + total V₀ (fun z => bonus ds z a) := by
  unfold due
  cases eq : a.ticket with
  | none z => omega
  | diagPair u v hu hv e cost =>
    obtain ⟨cu,su⟩ := force H a.cl hu
    obtain ⟨b,hb,m⟩ := h.all u cu su
    have d : diagonalCount b.src a = 1 := by simp [diagonalCount,routed,eq,m,total,pairs]
    have t := positive (f:=fun b => send b a) hb
    dsimp only [send,pay] at t ⊢; rw [d] at t; omega
  | marked u hu _ cost =>
    obtain ⟨cu,su⟩ := force H a.cl hu
    obtain ⟨b,hb,m⟩ := h.all u cu su
    have d := positive (f:=fun z => markAt z a) m
    dsimp only at d
    rw [show markAt u a = 1 by simp [markAt,eq,bit]] at d
    have t := positive (f:=fun b => send b a) hb
    dsimp only [send,pay] at t ⊢; omega
  | endpoint u m e cost =>
    have k := positive (f:=fun z => bonus ds z a) ((f.2 u).mpr (a.cl.1 _ m).1)
    dsimp only at k
    have r : 2 ≤ bonus ds u a := by
      unfold bonus; rw [if_pos (ringPositive h e),show bit (u ∈ a.src) = 1 by simp [bit,m]]; omega
    omega
  | share u v ne hu hv xu xv cost =>
    have mem (z) (hz : z ∈ a.rings) : z ∈ V₀ := by
      obtain ⟨_,_,w,_,rfl⟩ := ((h.ok a ha).2.2.1.2 z).mp hz
      exact (f.2 _).mpr (reduceProj _ _)
    have k := positiveTwo (f:=fun z => bonus ds z a) (mem u hu) (mem v hv) ne
    dsimp only at k
    have r (z) (m : z ∈ a.rings) (p : 2 ≤ multiplicity ds z) : 1 ≤ bonus ds z a := by
      unfold bonus; rw [if_pos p,show bit (z ∈ a.rings) = 1 by simp [bit,m]]; omega
    have a1 := r u hu (ringTwo h ha hu xu)
    have a2 := r v hv (ringTwo h ha hv xv)
    omega

theorem sumFunds (large : 32 ≤ N) (H : Dominates N S) (h : Complete ds) (f : Full N V₀) :
    3 * total ds cells ≤ 2 * total ds lossAt + total V₀ (reserve ds) := by
  have recv := monoTotal ds _ _ (received H h f)
  rw [plusTotal,← swapTotal ds ds send,← swapTotal V₀ ds (bonus ds)] at recv
  have res := monoTotal V₀ _ _ (fun z _ => bonusBound h z)
  have donors : ∀ a ∈ ds, 3 * cells a + total ds (send a) ≤ 2 * lossAt a + due a := by
    intro a ha
    obtain ⟨nd,c,r,n⟩ := h.ok a ha
    exact donorBound large H a.cl nd c r n ds h.sep
  have b := monoTotal ds _ _ donors
  rw [plusTotal,thrice,plusTotal,twice] at b
  omega

theorem countMem (W L : V) (nd : W.Nodup) : total W (fun x => bit (x ∈ L)) ≤ L.length := by
  induction L with
  | nil =>
    have h := zeroBits (xs:=W) (P:=fun x => x ∈ ([] : V)) (by simp)
    exact Nat.le_of_eq h
  | cons x xs ih =>
    have k := atMostOne (P:=fun p => p=x) nd (fun _ _ _ _ a b => a.trans b.symm)
    have step : ∀ p ∈ W, bit (p ∈ x::xs) ≤ bit (p=x) + bit (p ∈ xs) := by
      intro p _
      simp only [List.mem_cons,bit]; split <;> split <;> split <;> simp_all
    have u := monoTotal W _ _ step
    rw [plusTotal] at u
    dsimp only at k; rw [List.length_cons]; omega

theorem siteIneq (H : Dominates N S) (h : Complete ds) (f : Full N V₀) :
    2 * V₀.length + total V₀ (reserve ds) ≤ 2 * total ds cells + 2 * total ds spanAt := by
  have each : ∀ x ∈ V₀, 2 * 1 + reserve ds x ≤ 2 * owners ds x + 2 * multiplicity ds x := by
    intro x hx
    have o := ownerBound h x
    unfold reserve
    rcases H x ((f.2 x).mp hx) with s|e
    · obtain ⟨a,ha,m⟩ := h.all x ((f.2 x).mp hx) s
      have k := positive (f:=fun b => bit (x ∈ b.src)) ha
      dsimp only at k
      rw [show bit (x ∈ a.src) = 1 by simp [bit,m]] at k
      unfold owners at *; omega
    · have := ringPositive h e; omega
  have b := monoTotal V₀ _ _ each
  rw [plusTotal,plusTotal,twice,twice,twice,sumOne] at b
  unfold owners multiplicity at b
  rw [swapTotal V₀ ds (fun x a => bit (x ∈ a.src)),swapTotal V₀ ds (fun x a => bit (x ∈ a.rings))] at b
  have o := monoTotal ds _ cells (fun a _ => countMem V₀ a.src f.1)
  have m := monoTotal ds _ spanAt (fun a _ => countMem V₀ a.rings f.1)
  omega

theorem incidenceBound (h : Complete ds) :
    total ds lossAt + total ds spanAt ≤ 12 * total ds cells := by
  have single : ∀ a ∈ ds, lossAt a + spanAt a ≤ 12 * cells a := by
    intro a ha
    obtain ⟨nd,c,r,n⟩ := h.ok a ha
    have eq : (a.src.map (@Block.one N)).flatMap pts = a.src := by
      generalize a.src = v
      induction v with
      | nil => rfl
      | cons x xs ih => simp [pts,ih]
    have p : Partition a.src (a.src.map (@Block.one N)) := ⟨nd,by rw [eq]⟩
    have u := partitionBound _ _ _ c r p
    unfold lossAt spanAt cells internalLoss
    omega
  have t := monoTotal ds _ _ single
  rw [plusTotal] at t
  have k : ∀ l : Batch N S, total l (fun a => 12 * cells a) = 12 * total l cells := by
    intro l; induction l with
    | nil => rfl
    | cons x l ih => rw [total,total,ih]; omega
  rw [k] at t; exact t

theorem batchBound (large : 32 ≤ N) (H : Dominates N S) (h : Complete ds) (f : Full N V₀) :
    2 * V₀.length ≤ 23 * total ds cells := by
  have a := sumFunds large H h f
  have b := siteIneq H h f
  have c := incidenceBound h
  omega

end

end Grid3.Packing

-- Assemble
namespace Grid3.Packing
noncomputable section
open Classical
variable {N : Int} {S : Point → Prop} {V₀ : V}
def Decomp (ds : Batch N S) (C : V) :=
  ds.Pairwise Separate ∧ (∀ a ∈ ds, valid a) ∧
  (∀ x, x ∈ C ↔ ∃ a ∈ ds, x ∈ a.src) ∧ total ds cells = C.length

theorem divideCount (C : V) (P : Point → Prop) :
    (C.filter (fun x => decide (P x))).length +
    (C.filter (fun x => decide (¬P x))).length = C.length := by
  induction C with
  | nil => rfl
  | cons x l ih =>
    by_cases h : P x <;> simp [h] at * <;> omega

theorem batchAppend (ds es : Batch N S) :
    total (ds ++ es) cells = total ds cells + total es cells := by
  induction ds with
  | nil => simp [total]
  | cons x l ih => simp [total,ih,Nat.add_assoc]

theorem components (large : 32 ≤ N) (H : Dominates N S) (f : Full N V₀)
    (C : V) (nd : C.Nodup) (cl : ClosedPart N S C) :
    ∃ ds : Batch N S, Decomp ds C := by
  by_cases empty : C = []
  · subst C; exact ⟨[],by simp [Decomp,total]⟩
  by_cases conn : Connected N C
  · let R := V₀.filter (fun z => decide (∃ x ∈ C, hit N x z))
    have hr : RingUnion N C R := by
      refine ⟨(List.filter_sublist _).nodup f.1,?_⟩
      intro z
      simp only [R,List.mem_filter,decide_eq_true_eq]
      apply and_iff_right_of_imp
      rintro ⟨_,_,u,_,rfl⟩
      exact (f.2 _).mpr (reduceProj _ _)
    obtain ⟨t⟩ := dispatch large H cl nd conn hr
    let a : Claim N S := ⟨C,R,cl,t⟩
    have n : 0 < C.length := by cases C <;> simp_all
    have ok : valid a := ⟨nd,conn,hr,n⟩
    exact ⟨[a],by simp [Decomp,ok,total,cells,a]⟩
  have cut : ∃ P : Point → Prop, (∃ x ∈ C, P x) ∧ (∃ x ∈ C, ¬P x) ∧
      ∀ x ∈ C, ¬P x → ∀ y ∈ C, P y → ¬linked N x y := by
    apply Classical.byContradiction
    intro no
    apply conn
    intro P a b
    apply Classical.byContradiction
    intro k
    exact no ⟨P,a,b,fun x hx nx y hy py e => k ⟨x,hx,nx,y,hy,py,e⟩⟩
  obtain ⟨P,⟨u,hu,pu⟩,⟨v,hv,pv⟩,cut⟩ := cut
  let A := C.filter (fun x => decide (P x))
  let B := C.filter (fun x => decide (¬P x))
  have ma (x) : x ∈ A ↔ x ∈ C ∧ P x := by simp [A]
  have mb (x) : x ∈ B ↔ x ∈ C ∧ ¬P x := by simp [B]
  have size : A.length + B.length = C.length := divideCount C P
  have a0 : 0 < A.length := List.length_pos_of_mem ((ma u).mpr ⟨hu,pu⟩)
  have b0 : 0 < B.length := List.length_pos_of_mem ((mb v).mpr ⟨hv,pv⟩)
  have ca : ClosedPart N S A := by
    refine ⟨fun x hx => cl.1 _ ((ma _).mp hx).1,?_⟩
    intro x hx y cy sy e
    obtain ⟨h,p⟩ := (ma _).mp hx
    have k := cl.2 _ h _ cy sy e
    exact (ma _).mpr ⟨k,Classical.byContradiction (fun n => cut y k n x h p (linkSymm e))⟩
  have cb : ClosedPart N S B := by
    refine ⟨fun x hx => cl.1 _ ((mb _).mp hx).1,?_⟩
    intro x hx y cy sy e
    obtain ⟨h,p⟩ := (mb _).mp hx
    have k := cl.2 _ h _ cy sy e
    exact (mb _).mpr ⟨k,fun q => cut x h p y k q e⟩
  obtain ⟨l,sl,ol,ml,tl⟩ := components large H f A ((List.filter_sublist _).nodup nd) ca
  obtain ⟨r,sr,or',mr,tr⟩ := components large H f B ((List.filter_sublist _).nodup nd) cb
  refine ⟨l ++ r,List.pairwise_append.mpr ⟨sl,sr,?_⟩,?_,?_,?_⟩
  · intro a ha b hb x hx hy
    exact ((mb x).mp ((mr x).mpr ⟨b,hb,hy⟩)).2 ((ma x).mp ((ml x).mpr ⟨a,ha,hx⟩)).2
  · intro a ha
    exact (List.mem_append.mp ha).elim (ol a) (or' a)
  · intro x
    constructor
    · intro h
      by_cases p : P x
      · obtain ⟨a,ha,k⟩ := (ml _).mp ((ma x).mpr ⟨h,p⟩)
        exact ⟨a,List.mem_append.mpr (.inl ha),k⟩
      · obtain ⟨a,ha,k⟩ := (mr _).mp ((mb x).mpr ⟨h,p⟩)
        exact ⟨a,List.mem_append.mpr (.inr ha),k⟩
    · rintro ⟨a,ha,k⟩
      rcases List.mem_append.mp ha with j|j
      · exact ((ma x).mp ((ml _).mpr ⟨a,j,k⟩)).1
      · exact ((mb x).mp ((mr _).mpr ⟨a,j,k⟩)).1
  · rw [batchAppend,tl,tr,size]
termination_by C.length
decreasing_by
  · change A.length < C.length; omega
  · change B.length < C.length; omega

theorem torusLower (large : 32 ≤ N) (H : Dominates N S) (f : Full N V₀) :
    2 * V₀.length ≤ 23 * (V₀.filter (fun x => decide (S x))).length := by
  let C := V₀.filter (fun x => decide (S x))
  have m (x) : x ∈ C ↔ proj N x = x ∧ S x := by simp [C,f.2]
  have cl : ClosedPart N S C :=
    ⟨fun x hx => (m x).mp hx, fun _ _ y cy sy _ => (m y).mpr ⟨cy,sy⟩⟩
  obtain ⟨ds,s,o,j,t⟩ := components large H f C ((List.filter_sublist _).nodup f.1) cl
  have k : Complete ds := ⟨s,o,fun x cx sx => (j x).mp ((m x).mpr ⟨cx,sx⟩)⟩
  have b := batchBound large H k f
  rw [t] at b
  exact b

end

end Grid3.Packing

-- Square
namespace Grid3.Packing

def inside (n : Nat) (p : Point) :=
  0 ≤ p.1 ∧ p.1 < (n:Int) ∧ 0 ≤ p.2 ∧ p.2 < (n:Int)
def square (n : Nat) : V :=
  (List.range n).flatMap (fun i => (List.range n).map (fun j : Nat => ((i:Int),(j:Int))))

theorem flatLength {α β : Type} (l : List α) (f : α → List β) (n : Nat)
    (sz : ∀ x, (f x).length = n) : (l.flatMap f).length = l.length * n := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih,sz,Nat.succ_mul,Nat.add_comm]

theorem squareSize (n : Nat) : (square n).length = n * n := by
  unfold square
  rw [flatLength _ _ n (by intro x; simp),List.length_range]

theorem squareMem (n : Nat) (p : Point) : p ∈ square n ↔ inside n p := by
  simp only [square,List.mem_flatMap,List.mem_map,List.mem_range,inside,Prod.ext_iff]
  constructor
  · rintro ⟨i,hi,j,hj,a,b⟩; omega
  · intro k; exact ⟨p.1.toNat,by omega,p.2.toNat,by omega,by omega,by omega⟩

theorem squareND (n : Nat) : (square n).Nodup := by
  have row (i : Nat) (l : List Nat) (h : l.Nodup) :
      (l.map (fun j : Nat => ((i:Int),(j:Int)))).Nodup := by
    induction l with
    | nil => simp
    | cons j js ih =>
      obtain ⟨x,y⟩ := List.nodup_cons.mp h
      apply List.nodup_cons.mpr
      exact ⟨by simp; intro t ht eq; exact x ((show t = j by omega) ▸ ht),ih y⟩
  have rows (l : List Nat) (h : l.Nodup) :
      (l.flatMap (fun i => (List.range n).map (fun j : Nat => ((i:Int),(j:Int))))).Nodup := by
    induction l with
    | nil => simp
    | cons i is' ih =>
      obtain ⟨a,b⟩ := List.nodup_cons.mp h
      rw [List.flatMap_cons]
      apply ndJoin (row i _ (List.nodup_range n)) (ih b)
      intro x hx hy
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨k,hk,m⟩ := List.mem_flatMap.mp hy
      obtain ⟨_,_,e⟩ := List.mem_map.mp m
      have eq : k = i := by simp at e; omega
      exact a (eq ▸ hk)
  exact rows _ (List.nodup_range n)

theorem insideProj {n : Nat} (pos : 0 < n) (x : Point) : inside n (proj n x) := by
  have p : (0:Int) < n := by omega
  exact ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ p,
    Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ p⟩
theorem fixedProj {n : Nat} {x : Point} (h : inside n x) : proj n x = x :=
  Prod.ext (Int.emod_eq_of_lt h.1 h.2.1) (Int.emod_eq_of_lt h.2.2.1 h.2.2.2)

theorem fullSquare {n : Nat} (pos : 0 < n) : Full (n:Int) (square n) := by
  refine ⟨squareND _,fun x => ?_⟩
  rw [squareMem]
  exact ⟨fixedProj,fun e => e ▸ insideProj pos x⟩

def finiteCover (n : Nat) (D : V) := ∀ z, inside n z →
  z ∈ D ∨ ∃ u ∈ D, dist u z = 3

theorem reduceTwice (n : Nat) (p : Point) :
    proj n (proj ((↑(32*n : Nat)):Int) p) = proj n p := by
  have dv : (n:Int) ∣ ((↑(32*n : Nat)):Int) := ⟨32,by omega⟩
  exact Prod.ext (Int.emod_emod_of_dvd _ dv) (Int.emod_emod_of_dvd _ dv)

theorem repeatCover {n : Nat} {D : V} (pos : 0 < n) (ok : ∀ u ∈ D, inside n u)
    (cov : finiteCover n D) :
    Dominates (↑(32*n : Nat)) (fun p => proj n p ∈ D) := by
  intro z hz
  rcases cov _ (insideProj pos z) with a|⟨u,hu,h⟩
  · exact Or.inl a
  right
  obtain ⟨w,pw,dw⟩ := transport (reduceProj n z) u
  refine ⟨proj (↑(32*n : Nat)) w,?_,reduceProj _ _,?_⟩
  · change proj n (proj (↑(32*n : Nat)) w) ∈ D
    rw [reduceTwice,pw,fixedProj (ok _ hu)]
    exact hu
  obtain ⟨v,pv,dv⟩ := transport (reduceProj (↑(32*n : Nat)) w).symm z
  exact ⟨v,by rw [commD,dv,commD,dw,h],pv.trans hz⟩

def copies (n : Nat) (D : V) : V :=
  D.flatMap (fun u => (square 32).map (fun t =>
    ((n:Int)*t.1+u.1,(n:Int)*t.2+u.2)))

theorem repeatCount {n : Nat} {D : V} (pos : 0 < n) :
    ((square (32*n)).filter (fun x => decide (proj n x ∈ D))).length ≤ D.length * 1024 := by
  have len : (copies n D).length = D.length * 1024 := by
    unfold copies
    apply flatLength; intro x; rw [List.length_map,squareSize]
  rw [← len]
  apply cardBound _ _ ((List.filter_sublist _).nodup (squareND _))
  intro x hx
  obtain ⟨mem,h⟩ := List.mem_filter.mp hx
  have k := (squareMem _ _).mp mem
  let t : Point := (x.1 / (n:Int),x.2 / (n:Int))
  have p : (0:Int) < n := by omega
  have b : inside 32 t := by
    unfold inside at k
    exact ⟨Int.ediv_nonneg k.1 (by omega),Int.ediv_lt_of_lt_mul p (by omega),
      Int.ediv_nonneg k.2.2.1 (by omega),Int.ediv_lt_of_lt_mul p (by omega)⟩
  apply List.mem_flatMap.mpr
  refine ⟨proj n x,of_decide_eq_true h,List.mem_map.mpr ⟨t,(squareMem _ _).mpr b,?_⟩⟩
  exact Prod.ext (Int.ediv_add_emod x.1 n) (Int.ediv_add_emod x.2 n)

theorem squareLower {n : Nat} {D : V} (ok : ∀ u ∈ D, inside n u) (cov : finiteCover n D) :
    2 * (n * n) ≤ 23 * D.length := by
  classical
  by_cases pos : 0 < n
  · have u := torusLower (by omega : (32:Int) ≤ (↑(32*n : Nat))) (repeatCover pos ok cov)
      (fullSquare (by omega : 0 < 32*n))
    have b := repeatCount (D:=D) pos
    have a : (32*n)*(32*n) = 1024*(n*n) := by
      rw [show 1024 = 32 * 32 from rfl]
      ac_rfl
    rw [squareSize,a] at u
    have de (x : Point) : @decide (proj n x ∈ D) (Classical.propDecidable _) = decide (proj n x ∈ D) := by simp
    simp only [de] at u
    have e := Nat.le_trans u (Nat.mul_le_mul_left 23 b)
    omega
  · have z : n = 0 := by omega
    simp [z]

end Grid3.Packing

#print axioms Grid3.splitCounts
#print axioms Grid3.siteIdentity
#print axioms Grid3.overlapIdentity
#print axioms Grid3.sharedCapacity
#print axioms Grid3.deficient
#print axioms Grid3.jointBudget
#print axioms Grid3.noDoubleRole
#print axioms Grid3.sumBudget
#print axioms Grid3.density
#print axioms Grid3.witnessEdge
#print axioms Grid3.midForced
#print axioms Grid3.onlyTwo
#print axioms Grid3.bothForced
#print axioms Grid3.topForbidden
#print axioms Grid3.noSingle
#print axioms Grid3.degreeQ
#print axioms Grid3.noTurn
#print axioms Grid3.plusTotal
#print axioms Grid3.swapTotal
#print axioms Grid3.monoTotal
#print axioms Grid3.twice
#print axioms Grid3.paidBound
#print axioms Grid3.totalMap
#print axioms Grid3.certifiedDensity
#print axioms Grid3.Packing.table
#print axioms Grid3.Packing.bound
#print axioms Grid3.Packing.lookup
#print axioms Grid3.Packing.stepOf
#print axioms Grid3.Packing.nearOf
#print axioms Grid3.Packing.back
#print axioms Grid3.Packing.commonShift
#print axioms Grid3.Packing.freshBound
#print axioms Grid3.Packing.diagBound
#print axioms Grid3.Packing.inFresh
#print axioms Grid3.Packing.congrShift
#print axioms Grid3.Packing.diagonalRev
#print axioms Grid3.Packing.keep
#print axioms Grid3.Packing.addOne
#print axioms Grid3.Packing.extendBlock
#print axioms Grid3.Packing.totalAppend
#print axioms Grid3.Packing.grow
#print axioms Grid3.Packing.startCover
#print axioms Grid3.Packing.cardBound
#print axioms Grid3.Packing.costs
#print axioms Grid3.Packing.matchingBound
#print axioms Grid3.Packing.partitionBound
#print axioms Grid3.Packing.strengthened
#print axioms Grid3.Packing.baseline
#print axioms Grid3.Packing.geometricBudget
#print axioms Grid3.Packing.seamDiagonal
#print axioms Grid3.Packing.seamHit
#print axioms Grid3.Packing.finishOrder
#print axioms Grid3.Packing.twoTable
#print axioms Grid3.Packing.oldHit
#print axioms Grid3.Packing.addTwo
#print axioms Grid3.Packing.saveOne
#print axioms Grid3.Packing.saveTwo
#print axioms Grid3.Packing.more
#print axioms Grid3.Packing.orderCover
#print axioms Grid3.Packing.sparseOrLoss
#print axioms Grid3.Packing.restrictSimple
#print axioms Grid3.Packing.eqSum
#print axioms Grid3.Packing.permSum
#print axioms Grid3.Packing.permVol
#print axioms Grid3.Packing.increment
#print axioms Grid3.Packing.bitPos
#print axioms Grid3.Packing.zeroBits
#print axioms Grid3.Packing.atMostOne
#print axioms Grid3.Packing.forest
#print axioms Grid3.Packing.twoRoots
#print axioms Grid3.Packing.numPerm
#print axioms Grid3.Packing.sumOne
#print axioms Grid3.Packing.auxVolume
#print axioms Grid3.Packing.activeSum
#print axioms Grid3.Packing.sizeBound
#print axioms Grid3.Packing.globalDegree
#print axioms Grid3.Packing.firstPair
#print axioms Grid3.Packing.thinAcyclic
#print axioms Grid3.Packing.pull
#print axioms Grid3.Packing.cycleLoss
#print axioms Grid3.Packing.chainEstimates
#print axioms Grid3.Packing.fromFrame
#print axioms Grid3.Packing.peel
#print axioms Grid3.Packing.oneColor
#print axioms Grid3.Packing.separated
#print axioms Grid3.Packing.straightAxis
#print axioms Grid3.Packing.axisTwo
#print axioms Grid3.Packing.acyclicEstimate
#print axioms Grid3.Packing.zeroEstimate
#print axioms Grid3.Packing.onto
#print axioms Grid3.Packing.trDist
#print axioms Grid3.Packing.pullCover
#print axioms Grid3.Packing.flipExceptional
#print axioms Grid3.Packing.markOptions
#print axioms Grid3.Packing.markAxis
#print axioms Grid3.Packing.edgeComm
#print axioms Grid3.Packing.markSide
#print axioms Grid3.Packing.reflectDegree
#print axioms Grid3.Packing.relayDegree
#print axioms Grid3.Packing.forbidden
#print axioms Grid3.Packing.aligned
#print axioms Grid3.Packing.sameMark
#print axioms Grid3.Packing.notMark
#print axioms Grid3.Packing.markPeriod
#print axioms Grid3.Packing.smallMod
#print axioms Grid3.Packing.localInj
#print axioms Grid3.Packing.linkSymm
#print axioms Grid3.Packing.noLoop
#print axioms Grid3.Packing.reduceProj
#print axioms Grid3.Packing.regionGraph
#print axioms Grid3.Packing.relayOf
#print axioms Grid3.Packing.relayThree
#print axioms Grid3.Packing.twoLow
#print axioms Grid3.Packing.threeLow
#print axioms Grid3.Packing.gRelay
#print axioms Grid3.Packing.twoMark
#print axioms Grid3.Packing.minimumOne
#print axioms Grid3.Packing.capTwo
#print axioms Grid3.Packing.incStraight
#print axioms Grid3.Packing.actualFrame
#print axioms Grid3.Packing.actualBudget
#print axioms Grid3.Packing.markSelected
#print axioms Grid3.Packing.uniqueOrientation
#print axioms Grid3.Packing.trivialBudget
#print axioms Grid3.Packing.liftCoverage
#print axioms Grid3.Packing.liftRegion
#print axioms Grid3.Packing.torusBudget
#print axioms Grid3.Packing.coordInj
#print axioms Grid3.Packing.chartHit
#print axioms Grid3.Packing.chartEdge
#print axioms Grid3.Packing.ringNear
#print axioms Grid3.Packing.liftShare
#print axioms Grid3.Packing.liftRemaining
#print axioms Grid3.Packing.remainingCharge
#print axioms Grid3.Packing.pairTable
#print axioms Grid3.Packing.farTable
#print axioms Grid3.Packing.shiftEq
#print axioms Grid3.Packing.transport
#print axioms Grid3.Packing.taxi
#print axioms Grid3.Packing.commD
#print axioms Grid3.Packing.force
#print axioms Grid3.Packing.exclusive
#print axioms Grid3.Packing.nearHit
#print axioms Grid3.Packing.makeHole
#print axioms Grid3.Packing.seeProj
#print axioms Grid3.Packing.firstSeen
#print axioms Grid3.Packing.pairCap
#print axioms Grid3.Packing.tripleCap
#print axioms Grid3.Packing.diagProj
#print axioms Grid3.Packing.leafHole
#print axioms Grid3.Packing.dup
#print axioms Grid3.Packing.axialHole
#print axioms Grid3.Packing.axialForm
#print axioms Grid3.Packing.classifyLeaf
#print axioms Grid3.Packing.oddOne
#print axioms Grid3.Packing.tripleCase
#print axioms Grid3.Packing.hub
#print axioms Grid3.Packing.classifyPoor
#print axioms Grid3.Packing.diagLink
#print axioms Grid3.Packing.diagDistinct
#print axioms Grid3.Packing.hitRev
#print axioms Grid3.Packing.axialDispatch
#print axioms Grid3.Packing.dispatch
#print axioms Grid3.Packing.inRoute
#print axioms Grid3.Packing.routeInside
#print axioms Grid3.Packing.routeND
#print axioms Grid3.Packing.ndJoin
#print axioms Grid3.Packing.routeFacts
#print axioms Grid3.Packing.removePart
#print axioms Grid3.Packing.completeBlocks
#print axioms Grid3.Packing.markInfo
#print axioms Grid3.Packing.uniqueDebit
#print axioms Grid3.Packing.markCap
#print axioms Grid3.Packing.thrice
#print axioms Grid3.Packing.donorBound
#print axioms Grid3.Packing.ownerBound
#print axioms Grid3.Packing.positive
#print axioms Grid3.Packing.positiveTwo
#print axioms Grid3.Packing.ringPositive
#print axioms Grid3.Packing.ringTwo
#print axioms Grid3.Packing.bonusBound
#print axioms Grid3.Packing.received
#print axioms Grid3.Packing.sumFunds
#print axioms Grid3.Packing.countMem
#print axioms Grid3.Packing.siteIneq
#print axioms Grid3.Packing.incidenceBound
#print axioms Grid3.Packing.batchBound
#print axioms Grid3.Packing.divideCount
#print axioms Grid3.Packing.batchAppend
#print axioms Grid3.Packing.components
#print axioms Grid3.Packing.torusLower
#print axioms Grid3.Packing.flatLength
#print axioms Grid3.Packing.squareSize
#print axioms Grid3.Packing.squareMem
#print axioms Grid3.Packing.squareND
#print axioms Grid3.Packing.insideProj
#print axioms Grid3.Packing.fixedProj
#print axioms Grid3.Packing.fullSquare
#print axioms Grid3.Packing.reduceTwice
#print axioms Grid3.Packing.repeatCover
#print axioms Grid3.Packing.repeatCount
#print axioms Grid3.Packing.squareLower
