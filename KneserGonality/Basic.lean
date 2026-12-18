module
public import Init

@[expose] public section
namespace KneserGonality

/-- Integer sum over the displayed enumeration. -/
def tot {V : Type} (L : List V) (w : V → Int) : Int := (L.map w).sum

/-- Indicator of a proposition, valued in the integers. -/
noncomputable def bit (p : Prop) : Int :=
  @ite Int p (Classical.propDecidable p) 1 0

/-- A finite simple graph with a complete duplicate-free vertex list and symmetric loopless adjacency. -/
structure Graph (V : Type) where
  vs : List V
  nodup : vs.Nodup
  full : ∀ x, x ∈ vs
  edge : V → V → Bool
  symm : ∀ x y, edge x y = edge y x
  loop : ∀ x, edge x x = false

variable {V : Type}
/-- A subset of the vertex type, represented by its membership predicate. -/
abbrev Side (V : Type) := V → Prop
/-- Integer chips at each vertex. Negative entries are allowed. -/
abbrev Divisor (V : Type) := V → Int
/-- Complement in the full vertex type. -/
def outside (A : Side V) : Side V := fun x => ¬ A x
/-- Inclusion of one subset in another. -/
def inside (C A : Side V) := ∀ x, C x → A x
/-- The two subsets have a common vertex. -/
def meets (C A : Side V) := ∃ x, C x ∧ A x
/-- All chip counts are nonnegative. -/
def Effective (D : Divisor V) : Prop := ∀ x, 0 ≤ D x
/-- Vertices carrying positive chips. -/
def supp (D : Divisor V) : Side V := fun x => 0 < D x

variable (G : Graph V)
/-- Degree of a divisor, the total number of chips with multiplicity. -/
def deg (D : Divisor V) := tot G.vs D
/-- The zero-one adjacency matrix entry. -/
def adj (x y : V) : Int := if G.edge x y then 1 else 0
/-- The combinatorial Laplacian, summing f(x) minus f(y) over neighbors y. -/
def lap (f : V → Int) (x : V) := tot G.vs fun y => adj G x y * (f x - f y)
/-- The divisor D − Lf for an arbitrary integer firing vector f. -/
def fire (D f : V → Int) : Divisor V := fun x => D x - lap G f x
/-- Rank at least one. Each target can receive a chip in an effective representative. -/
def RankOne (D : Divisor V) : Prop :=
  ∀ x, ∃ f : V → Int, Effective (fire G D f) ∧ 0 < fire G D f x
/-- Degrees of effective divisors of rank at least one. -/
def attainable (m : Int) := ∃ D, Effective D ∧ RankOne G D ∧ deg G D = m

/-- Cardinality of a set of vertices. -/
noncomputable def size (A : Side V) := tot G.vs (fun x => bit (A x))
/-- Number of crossing edges, counted from the given side to its complement. -/
noncomputable def cut (A : Side V) :=
  tot G.vs fun x => tot G.vs fun y => bit (A x) * adj G x y * bit (¬ A y)

/-- Connectivity by crossing every nontrivial bipartition of an egg. -/
def Egg (C : Side V) : Prop :=
  (∃ x, C x) ∧ ∀ A : Side V, meets C A → meets C (outside A) →
    ∃ x y, C x ∧ C y ∧ A x ∧ ¬ A y ∧ G.edge x y = true

/-- A finite family of nonempty connected sets. Order is insensitive to repeats. -/
def Scramble (S : List (Side V)) : Prop := ∀ C ∈ S, Egg G C
/-- The proposed hitting set meets every egg. -/
def Hits (S : List (Side V)) (A : Side V) := ∀ C ∈ S, meets C A
/-- Each side of the cut contains a whole egg. -/
def Splits (S : List (Side V)) (A : Side V) :=
  (∃ C ∈ S, inside C A) ∧ (∃ C ∈ S, inside C (outside A))

/-- Every hitting set has size at least t. -/
def hitGE (S : List (Side V)) (t : Int) := ∀ A, Hits S A → t ≤ size G A
/-- Every egg-cut has size at least t, vacuously true when the cut number is infinite. -/
def eggGE (S : List (Side V)) (t : Int) := ∀ A, Splits S A → t ≤ cut G A
/-- The minimum of the hitting number and the egg-cut number is at least t. -/
def orderGE (S : List (Side V)) (t : Int) := hitGE G S t ∧ eggGE G S t
/-- Some scramble has order at least t. -/
def feasible (t : Int) := ∃ S, Scramble G S ∧ orderGE G S t

/-- Least integer satisfying P, with default zero. Existence is proved for both uses below. -/
noncomputable def leastVal (P : Int → Prop) : Int := by
  classical
  exact if h : ∃ a, P a ∧ ∀ b, P b → a ≤ b then Classical.choose h else 0
/-- Divisorial gonality, the least attainable degree. -/
noncomputable def dgon := leastVal (attainable G)
/-- Scramble number, the greatest feasible order via negation of a minimum. -/
noncomputable def sn := -leastVal (fun m => feasible G (-m))

/-- Each adjacent pair is an egg. Both orientations name the same set. -/
def edgeEggs : List (Side V) :=
  G.vs.flatMap fun x => (G.vs.filter (G.edge x)).map fun y z => z = x ∨ z = y

/-- Two-element subsets of Fin n, encoded by their unique increasing pair. -/
abbrev PairV (n : Nat) := {p : Fin n × Fin n // p.1 < p.2}
variable {n : Nat}
/-- Membership of a ground element in a pair. -/
def has (x : PairV n) (i : Fin n) : Prop := i = x.val.1 ∨ i = x.val.2
/-- Two increasing pairs have no element in common. -/
def disj (x y : PairV n) : Bool :=
  decide (x.val.1 ≠ y.val.1 ∧ x.val.1 ≠ y.val.2 ∧ x.val.2 ≠ y.val.1 ∧ x.val.2 ≠ y.val.2)

/-- All ordered pairs of elements of Fin n. -/
def grid (n : Nat) := (List.finRange n).flatMap fun i => (List.finRange n).map (Prod.mk i)
/-- The increasing pairs, enumerated by filtering the full ordered grid. -/
def pairs (n : Nat) : List (PairV n) :=
  ((grid n).filter (fun p => decide (p.1 < p.2))).pmap
    (fun p h => (⟨p,h⟩ : PairV n)) (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)

theorem pairs_full (x : PairV n) : x ∈ pairs n := by
  apply List.mem_pmap.mpr
  refine ⟨x.val, List.mem_filter.mpr ⟨?_, decide_eq_true x.property⟩, rfl⟩
  exact List.mem_flatMap.mpr ⟨_, List.mem_finRange x.val.1,
    List.mem_map.mpr ⟨_, List.mem_finRange x.val.2, rfl⟩⟩

theorem pairs_nodup (n : Nat) : (pairs n).Nodup := by
  have hg : (grid n).Nodup := by
    apply List.pairwise_flatMap.mpr
    constructor
    · intro i _
      apply List.pairwise_map.mpr
      exact (List.nodup_finRange n).imp fun h e => h (congrArg Prod.snd e)
    · apply (List.nodup_finRange n).imp
      intro i j h x hx y hy e
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp hy
      exact h (congrArg Prod.fst e)
  apply (List.pairwise_pmap _).mpr
  apply (hg.filter _).imp
  intro x y h _ _ e
  exact h (congrArg Subtype.val e)

/-- The Kneser graph KG(n,2), with adjacency by disjointness. -/
def KG (n : Nat) : Graph (PairV n) where
  vs := pairs n
  nodup := pairs_nodup n
  full := pairs_full
  edge := disj
  symm := by
    intro x y
    apply Bool.eq_iff_iff.mpr
    unfold disj
    rw [decide_eq_true_iff,decide_eq_true_iff]
    constructor <;> intro h <;>
      exact ⟨Ne.symm h.1,Ne.symm h.2.2.1,Ne.symm h.2.1,Ne.symm h.2.2.2⟩
  loop := by intro x; simp [disj]

/-- The binomial coefficient m choose 2, computed in the integers. -/
def choose2 (m : Nat) : Int := (m : Int) * ((m : Int) - 1) / 2
/-- The exceptional value at five and the binomial formula for larger n. -/
def answer (n : Nat) : Int := if n = 5 then 4 else choose2 (n-1)
/-- Number of pairs in A containing the label i. -/
noncomputable def incidence (A : Side (PairV n)) (i : Fin n) :=
  size (KG n) (fun x => A x ∧ has x i)
/-- The divisor carrying two chips at 01, two at 23 and none elsewhere. -/
def D₀ (x : PairV 5) : Int :=
  if (x.val.1 = 0 ∧ x.val.2 = 1) ∨ (x.val.1 = 2 ∧ x.val.2 = 3) then 2 else 0

end KneserGonality
