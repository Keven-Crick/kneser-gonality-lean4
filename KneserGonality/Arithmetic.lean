module
public import KneserGonality.Cuts

@[expose] public section
namespace KneserGonality
set_option maxHeartbeats 1000000
variable {V W : Type}


/-- The requested cubic, with equality at six. -/
theorem cubic (n : Int) (h : 6 ≤ n) :
    12 ≤ n^3 - 6*n^2 - 4*n + 36 := by
  have a : 0 ≤ n-6 := by omega
  have b := Int.mul_nonneg a a
  have c := Int.mul_nonneg b a
  rw [show n^3 - 6*n^2 - 4*n + 36 =
    (n-6)*(n-6)*(n-6) + 12*((n-6)*(n-6)) + 32*(n-6) + 12 by grind]
  omega

theorem large_poly (n N d : Int) (hn : 5 ≤ n)
    (hN : 2*N = n*(n-1)) (hd : 2*d = (n-2)*(n-3)) :
    n*(2*d-2) ≤ (n-4)*3*(N-3) := by
  have a : 0 ≤ n-5 := by omega
  have b := Int.mul_nonneg a a
  have c := Int.mul_nonneg b a
  have id : 2*((n-4)*3*(N-3) - n*(2*d-2)) =
      (n-5)*(n-5)*(n-5) + 10*((n-5)*(n-5)) + 11*(n-5) + 2 := by grind
  omega

theorem large_side (n N d s c : Int) (hn : 5 ≤ n)
    (hN : 2*N = n*(n-1)) (hd : 2*d = (n-2)*(n-3))
    (hs : 3 ≤ s) (ht : 3 ≤ N-s) (hc : (n-4)*s*(N-s) ≤ n*c) :
    2*d-2 ≤ c := by
  have b := Int.mul_nonneg (show 0 ≤ s-3 by omega) (show 0 ≤ N-s-3 by omega)
  have e : (n-4)*s*(N-s) - (n-4)*3*(N-3) = (n-4)*((s-3)*(N-s-3)) := by grind
  have := Int.mul_nonneg (show 0 ≤ n-4 by omega) b
  have := large_poly n N d hn hN hd
  exact Int.le_of_mul_le_mul_left (a:=n) (by omega) (by omega)

variable {n : Nat}

theorem edge_threshold (hn : 6 ≤ n) : choose2 (n-1) ≤ 2*choose2 (n-2)-2 := by
  have h := degree_double (show 2 ≤ n by omega)
  rw [← target_formula (show 1 ≤ n by omega)]
  have k := vertex_count n
  have id : 2 * (2*choose2 (n-2)-2 - (((KG n).vs.length:Int) - ((n:Int)-1))) =
    ((n:Int)-6)*((n:Int)-1) := by grind
  have := Int.mul_nonneg (show 0 ≤ (n:Int)-6 by omega) (show 0 ≤ (n:Int)-1 by omega)
  omega

theorem edge_lower (hn : 5 ≤ n) :
    eggGE (KG n) (edgeEggs (KG n)) (2 * choose2 (n-2) - 2) := by
  intro A h
  have s := side_big (KG n) h.1
  have t := side_big (KG n) h.2
  have hn2 : 2 ≤ n := by omega
  by_cases b : size (KG n) A = 2
  · have l := small_bound (KG n) A (degree_formula hn2)
    rw [b] at l
    omega
  by_cases b' : size (KG n) (outside A) = 2
  · have l := small_bound (KG n) (outside A) (degree_formula hn2)
    rw [b',cut_out] at l
    omega
  rw [size_out] at t b'
  exact large_side n _ _ _ _ (by omega) (vertex_count n) (degree_double hn2)
    (by omega) (by omega) (cut_cs hn2 A)

theorem edge_upper (hn : 5 ≤ n) :
    ∃ A, Splits (edgeEggs (KG n)) A ∧ cut (KG n) A = 2 * choose2 (n-2) - 2 := by
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  let c : Fin n := ⟨2,by omega⟩
  let d : Fin n := ⟨3,by omega⟩
  let x : PairV n := ⟨(a,b),by change (0:Nat) < 1; decide⟩
  let y : PairV n := ⟨(c,d),by change (2:Nat) < 3; decide⟩
  let u : PairV n := ⟨(a,c),by change (0:Nat) < 2; decide⟩
  let v : PairV n := ⟨(b,d),by change (1:Nat) < 3; decide⟩
  have xy : (KG n).edge x y = true := by
    rw [edge_iff]; simp [has,x,y,a,b,c,d,Fin.ext_iff]
  have uv : (KG n).edge u v = true := by
    rw [edge_iff]; simp [has,u,v,a,b,c,d,Fin.ext_iff]
  refine ⟨_,⟨⟨_,(edge_mem _).mpr ⟨x,y,xy,rfl⟩,fun _ h => h⟩,
    ⟨_,(edge_mem _).mpr ⟨u,v,uv,rfl⟩,?_⟩⟩,pair_cut _ (degree_formula (by omega)) xy⟩
  rintro z (rfl|rfl) <;> simp [outside,x,y,u,v,a,b,c,d,Fin.ext_iff]

theorem lower_all (hn : 5 ≤ n) : feasible (KG n) (answer n) := by
  have ht : answer n ≤ choose2 (n-1) ∧ answer n ≤ 2 * choose2 (n-2) - 2 := by
    by_cases h : n = 5
    · subst n; decide
    · simp [answer,h,edge_threshold (show 6 ≤ n by omega)]
  exact ⟨edgeEggs (KG n),edges_valid _,
    fun A h => Int.le_trans ht.1 (cover_lower hn A h),
    fun A h => Int.le_trans ht.2 (edge_lower hn A h)⟩

end KneserGonality
