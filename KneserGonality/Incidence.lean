module
public import KneserGonality.Sum

@[expose] public section
namespace KneserGonality
set_option maxHeartbeats 1000000
variable {V W : Type}


variable {n : Nat}
theorem ends (x : PairV n) : x.val.1 ≠ x.val.2 := by have := x.property; omega

theorem through_eq (x y : PairV n) :
    (has y x.val.1 ∧ has y x.val.2) ↔ y = x := by
  constructor
  · intro h
    have := x.property
    have := y.property
    unfold has at h
    apply Subtype.ext
    exact Prod.ext (by omega) (by omega)
  · rintro rfl
    exact ⟨Or.inl rfl, Or.inr rfl⟩

theorem through (i j : Fin n) (h : i ≠ j) :
    ∃ x : PairV n, ∀ y, (has y i ∧ has y j) ↔ y = x := by
  by_cases k : i < j
  · exact ⟨⟨(i,j),k⟩,fun y => through_eq ⟨(i,j),k⟩ y⟩
  · let x : PairV n := ⟨(j,i),by change j < i; omega⟩
    exact ⟨x, fun y => and_comm.trans (through_eq x y)⟩

theorem edge_iff (x y : PairV n) :
    (KG n).edge x y = true ↔ ¬has y x.val.1 ∧ ¬has y x.val.2 := by
  change disj x y = true ↔ _
  simp [disj,has,not_or,and_assoc]

theorem roll (x : PairV n) (w : Fin n → Int) :
    tot (List.finRange n) (fun i => bit (has x i) * w i) = w x.val.1 + w x.val.2 := by
  have h (i : Fin n) : bit (has x i) * w i =
      bit (i = x.val.1) * w i + bit (i = x.val.2) * w i := by
    have no : ¬(i = x.val.1 ∧ i = x.val.2) := fun p => ends x (p.1.symm.trans p.2)
    unfold has
    rw [bit_or,bit_n no,Int.sub_zero,Int.add_mul]
  simp only [h,tadd,delta _ _ (List.nodup_finRange _) (List.mem_finRange _)]

theorem two (x : PairV n) : tot (List.finRange n) (fun i => bit (has x i)) = 2 := by
  simpa using roll x (fun _ => 1)

theorem common (i j : Fin n) (h : i ≠ j) :
    size (KG n) (fun y => has y i ∧ has y j) = 1 := by
  obtain ⟨x,hx⟩ := through i j h
  unfold size
  simp only [hx]
  exact single x (KG n).nodup ((KG n).full _)

theorem star_card (i : Fin n) : size (KG n) (fun x => has x i) = (n : Int) - 1 := by
  let M := List.finRange n
  let L := (KG n).vs
  have pair (j : Fin n) :
      tot L (fun x => bit (has x i) * bit (has x j)) =
      bit (j = i) * size (KG n) (fun x => has x i) + (1 - bit (j = i)) := by
    by_cases h : j = i
    · subst j
      simp [← bit_and,L,size]
    · simpa [← bit_and,h,L,size] using common i j (Ne.symm h)
  have eq := swap L M (fun x j => bit (has x i) * bit (has x j))
  conv at eq => lhs; simp only [tscale,two,M,tright]
  conv at eq => rhs; simp only [pair,tadd,tsub,tright,tone,M,List.length_finRange,
    single _ (List.nodup_finRange _) (List.mem_finRange _)]
  unfold size at *
  unfold L at *
  simp only [Int.one_mul] at eq
  grind

theorem inc_mass (A : Side (PairV n)) :
    tot (List.finRange n) (incidence A) = 2 * size (KG n) A := by
  unfold incidence size
  simp only [bit_and]
  rw [swap]
  simp only [tscale,two,tright]
  rw [Int.mul_comm]

theorem vertex_count (n : Nat) : 2 * ((KG n).vs.length : Int) = (n : Int) * (n - 1 : Int) := by
  have h := inc_mass (n:=n) (fun _ => True)
  have h1 (i : Fin n) : incidence (fun _ => True) i = (n : Int) - 1 := by
    simpa [incidence] using star_card i
  rw [show incidence (n:=n) (fun _ => True) = (fun _ => (n:Int) - 1) from funext h1,
    tconst,List.length_finRange] at h
  simpa [size,tone] using h.symm

theorem adj_formula (x y : PairV n) :
    adj (KG n) x y = 1 - bit (has y x.val.1) - bit (has y x.val.2) + bit (y=x) := by
  rw [← through_eq x y]
  unfold adj
  split
  next h =>
    obtain ⟨p,q⟩ := (edge_iff x y).mp h
    simp [p,q]
  next h =>
    rw [edge_iff] at h
    by_cases p : has y x.val.1 <;> by_cases q : has y x.val.2 <;> simp_all

theorem adj_sum (x : PairV n) :
    tot (KG n).vs (adj (KG n) x) = ((KG n).vs.length:Int) - 2*((n:Int)-1) + 1 := by
  have star (i : Fin n) := star_card i
  unfold size at star
  conv => lhs; arg 2; ext y; rw [adj_formula]
  rw [tadd,tsub,tsub,tone,star,star,single _ (KG n).nodup ((KG n).full x)]
  omega

theorem degree_formula (hn : 2 ≤ n) (x : PairV n) :
    tot (KG n).vs (adj (KG n) x) = choose2 (n-2) := by
  rw [adj_sum]
  have h := vertex_count n
  unfold choose2
  rw [show ((n-2 : Nat):Int) = (n:Int)-2 by omega]
  symm
  apply Int.ediv_eq_of_eq_mul_right (by decide)
  grind

theorem target_formula (hn : 1 ≤ n) :
    ((KG n).vs.length:Int) - ((n:Int)-1) = choose2 (n-1) := by
  have := vertex_count n
  unfold choose2
  rw [show ((n-1 : Nat):Int) = (n:Int)-1 by omega]
  symm
  apply Int.ediv_eq_of_eq_mul_right (by decide)
  grind

end KneserGonality
