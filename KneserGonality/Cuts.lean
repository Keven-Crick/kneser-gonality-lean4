module
public import KneserGonality.Cover

@[expose] public section
namespace KneserGonality
set_option maxHeartbeats 1000000
variable {V W : Type}


variable (G : Graph V)
noncomputable def row (A : Side V) (x : V) :=
  tot G.vs fun y => adj G x y * bit (A y)

theorem cut_row (A : Side V) {d : Int} (hd : ∀ x, tot G.vs (adj G x) = d) :
    cut G A = tot G.vs (fun x => bit (A x) * (d - row G A x)) := by
  apply teq
  intro x
  unfold row
  rw [← hd x, ← tsub, ← tscale]
  apply teq
  intro y
  rw [bit_neg]
  grind

theorem near_bound (A : Side V) {x : V} (hx : A x) : row G A x ≤ size G A - 1 := by
  rw [← single x G.nodup (G.full _)]
  unfold size
  rw [← tsub]
  apply tle
  intro y
  by_cases h : y = x
  · subst y
    simp [adj,G.loop,hx]
  · rw [bit_n h,Int.sub_zero]
    rcases adj01 G x y with k|k <;> rw [k]
    · have := b01 (A y)
      simp only [Int.zero_mul]
      omega
    · simp

theorem small_bound (A : Side V) {d : Int} (hd : ∀ x, tot G.vs (adj G x) = d) :
    size G A * (d - (size G A - 1)) ≤ cut G A := by
  rw [cut_row G A hd]
  unfold size
  rw [← tright]
  apply tle
  intro x
  by_cases h : A x
  · have b := near_bound G A h
    rw [bit_y h,Int.one_mul,Int.one_mul]
    unfold size at b
    omega
  · simp [h]

theorem pair_cut {d : Int} (hd : ∀ x, tot G.vs (adj G x) = d)
    {x y : V} (e : G.edge x y = true) : cut G (fun z => z = x ∨ z = y) = 2*d - 2 := by
  have ne : x ≠ y := by intro r; subst y; simp [G.loop] at e
  have add (z : V) : bit (z = x ∨ z = y) = bit (z = x) + bit (z = y) := by
    have no : ¬(z = x ∧ z = y) := fun h => ne (h.1.symm.trans h.2)
    rw [bit_or,bit_n no,Int.sub_zero]
  have rr (w : V) : row G (fun z => z = x ∨ z = y) w = adj G w x + adj G w y := by
    unfold row
    conv => lhs; arg 2; ext z; rw [add, Int.mul_comm, Int.add_mul]
    rw [tadd,delta _ _ G.nodup (G.full _),delta _ _ G.nodup (G.full _)]
  rw [cut_row G _ hd]
  simp only [rr,add,Int.add_mul,tadd,delta _ _ G.nodup (G.full _)]
  rw [adj_swap G y x]
  simp [adj,G.loop,e]
  omega

variable {n : Nat}
theorem row_inc (A : Side (PairV n)) (x : PairV n) :
    row (KG n) A x = size (KG n) A - incidence A x.val.1 - incidence A x.val.2 + bit (A x) := by
  unfold row
  have h (y : PairV n) : adj (KG n) x y * bit (A y) =
      bit (A y) - bit (A y ∧ has y x.val.1) - bit (A y ∧ has y x.val.2) +
        bit (y=x) * bit (A y) := by
    rw [adj_formula,bit_and,bit_and]
    grind
  simp only [h,tadd,tsub,delta _ _ (KG n).nodup ((KG n).full _)]
  rfl

theorem inc_dual (A : Side (PairV n)) (w : Fin n → Int) :
    tot (KG n).vs (fun x => bit (A x) * (w x.val.1 + w x.val.2)) =
    tot (List.finRange n) (fun i => incidence A i * w i) := by
  conv => lhs; arg 2; ext x; rw [← roll x w,← tscale]
  rw [swap]
  apply teq
  intro i
  unfold incidence size
  rw [← tright]
  exact teq fun x => by rw [bit_and,Int.mul_assoc]

theorem cut_identity (hn : 2 ≤ n) (A : Side (PairV n)) :
    cut (KG n) A = (choose2 (n-2) - 1) * size (KG n) A - size (KG n) A * size (KG n) A +
      tot (List.finRange n) (fun i => incidence A i * incidence A i) := by
  rw [cut_row _ _ (degree_formula hn), ← inc_dual A (incidence A)]
  let s := size (KG n) A
  have h : (choose2 (n-2) - 1) * s - s * s =
      tot (KG n).vs (fun x => (choose2 (n-2) - 1 - s) * bit (A x)) := by
    rw [tscale,Int.sub_mul _ s _]
    rfl
  rw [h,← tadd]
  apply teq
  intro x
  rw [row_inc]
  unfold s
  rcases b01 (A x) with e|e <;> rw [e] <;> grind

theorem integer_cs (L : List V) (f : V → Int) :
    tot L f * tot L f ≤ (L.length:Int) * tot L (fun x => f x * f x) := by
  have q (x y : V) : f x * f y + f x * f y ≤ f x * f x + f y * f y := by
    have h := Int.sq_nonneg (f x - f y)
    rw [show (f x - f y)^2 = (f x * f x + f y * f y) - (f x * f y + f x * f y) by grind] at h
    omega
  have h : tot L (fun x => tot L (fun y => f x * f y + f x * f y)) ≤
           tot L (fun x => tot L (fun y => f x * f x + f y * f y)) :=
    tle fun x => tle fun y => q x y
  simp only [tadd,tscale,tconst,tright] at h
  have e : tot L (fun x => f x * ((L.length:Int) * f x)) = (L.length:Int) * tot L (fun x => f x * f x) := by
    rw [← tscale]; exact teq fun x => by grind
  rw [e] at h
  omega

theorem degree_double (hn : 2 ≤ n) :
    2 * choose2 (n-2) = ((n:Int) - 2) * ((n:Int) - 3) := by
  have count := vertex_count n
  have hd : choose2 (n-2) = ((KG n).vs.length:Int) - 2*((n:Int)-1) + 1 := by
    let x : PairV n := ⟨(⟨0,by omega⟩,⟨1,by omega⟩),by change (0:Nat) < 1; decide⟩
    exact (degree_formula hn x).symm.trans (adj_sum x)
  grind

theorem cut_cs (hn : 2 ≤ n) (A : Side (PairV n)) :
    ((n:Int) - 4) * size (KG n) A * ((KG n).vs.length - size (KG n) A : Int)
      ≤ (n:Int) * cut (KG n) A := by
  have cs := integer_cs (List.finRange n) (incidence A)
  rw [List.length_finRange,inc_mass] at cs
  rw [cut_identity hn,Int.mul_add]
  apply Int.le_trans _ (Int.add_le_add_left cs _)
  apply Int.le_of_eq
  have h := degree_double hn
  have k := vertex_count n
  grind

end KneserGonality
