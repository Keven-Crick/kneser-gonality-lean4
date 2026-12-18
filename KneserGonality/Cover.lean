module
public import KneserGonality.Incidence
public import KneserGonality.Scramble

@[expose] public section
namespace KneserGonality
set_option maxHeartbeats 1000000
variable {V W : Type}


variable (G : Graph V)
theorem edge_mem {C : Side V} : C ∈ edgeEggs G ↔
    ∃ x y, G.edge x y = true ∧ (fun z => z = x ∨ z = y) = C := by
  simp [edgeEggs,G.full,List.mem_flatMap]

theorem edges_valid : Scramble G (edgeEggs G) := by
  intro C hc
  obtain ⟨x,y,h,rfl⟩ := (edge_mem G).mp hc
  refine ⟨⟨x,Or.inl rfl⟩,?_⟩
  rintro A ⟨a,ha,h1⟩ ⟨b,hb,h2⟩
  refine ⟨a,b,ha,hb,h1,h2,?_⟩
  unfold outside at h2
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> first | contradiction | exact h | exact (G.symm _ _).trans h

theorem size_out (A : Side V) : size G (outside A) = (G.vs.length : Int) - size G A := by
  simp only [outside,size,bit_neg,tsub,tone]

theorem cut_out (A : Side V) : cut G (outside A) = cut G A := by
  unfold cut outside
  rw [swap]
  apply teq
  intro x
  apply teq
  intro y
  rw [adj_swap G y x,Classical.not_not]
  grind

theorem two_size {x y : V} (h : x ≠ y) :
    size G (fun z => z = x ∨ z = y) = 2 := by
  have H (z : V) : bit (z = x ∨ z = y) = bit (z = x) + bit (z = y) := by
    have no : ¬ (z = x ∧ z = y) := fun e => h (e.1.symm.trans e.2)
    rw [bit_or,bit_n no,Int.sub_zero]
  unfold size
  simp only [H,tadd,single _ G.nodup (G.full _)]
  decide

theorem side_big {A : Side V} (h : ∃ C ∈ edgeEggs G, inside C A) : 2 ≤ size G A := by
  obtain ⟨C,hC,hi⟩ := h
  obtain ⟨x,y,e,rfl⟩ := (edge_mem G).mp hC
  have ne : x ≠ y := by intro r; subst y; simp [G.loop] at e
  rw [← two_size G ne]
  apply tle
  intro z
  by_cases hz : z = x ∨ z = y
  · rw [bit_y hz,bit_y (hi z hz)]
    exact Int.le_refl _
  · rw [bit_n hz]
    have := b01 (A z)
    omega

variable {n : Nat}
theorem incidence_le {A : Side (PairV n)} (i : Fin n) :
    incidence A i ≤ (n : Int) - 1 := by
  rw [← star_card i]
  apply tle
  intro x
  by_cases h : A x <;> simp [h]
  have := b01 (has x i)
  omega

def Independent (A : Side (PairV n)) :=
  ∀ x y, A x → A y → (KG n).edge x y ≠ true

theorem overlap {A : Side (PairV n)} (hi : Independent A) {x y : PairV n}
    (hx : A x) (hy : A y) : has y x.val.1 ∨ has y x.val.2 := by
  have h := hi x y hx hy
  unfold Ne at h
  rw [edge_iff] at h
  exact Classical.or_iff_not_imp_left.mpr (fun p => Classical.byContradiction fun q => h ⟨p,q⟩)

theorem cap_two {A : Side (PairV n)} (hi : Independent A) (i : Fin n)
    (hm : ∃ x, A x ∧ ¬has x i) : incidence A i ≤ 2 := by
  obtain ⟨x,hx,hn⟩ := hm
  have h1 : i ≠ x.val.1 := fun e => hn (Or.inl e)
  have h2 : i ≠ x.val.2 := fun e => hn (Or.inr e)
  have b : incidence A i ≤ size (KG n) (fun y => has y i ∧ has y x.val.1) +
      size (KG n) (fun y => has y i ∧ has y x.val.2) := by
    unfold incidence size
    rw [← tadd]
    apply tle
    intro y
    simp only
    by_cases h : A y ∧ has y i
    · have u := overlap hi hx h.1
      rw [bit_y h]
      have k := b01 (has y i ∧ has y x.val.1)
      have l := b01 (has y i ∧ has y x.val.2)
      rcases u with p|p
      · rw [bit_y (And.intro h.2 p)]; omega
      · rw [bit_y (And.intro h.2 p)]; omega
    · rw [bit_n h]
      have := b01 (has y i ∧ has y x.val.1)
      have := b01 (has y i ∧ has y x.val.2)
      omega
  rw [common _ _ h1,common _ _ h2] at b
  exact b

theorem ekr_two (hn : 5 ≤ n) {A : Side (PairV n)} (hi : Independent A) :
    size (KG n) A ≤ (n:Int) - 1 := by
  by_cases hs : ∃ i, ∀ x, A x → has x i
  · obtain ⟨i,h⟩ := hs
    rw [← star_card i]
    apply tle
    intro x
    by_cases p : A x
    · simp [p,h x p]
    · rw [bit_n p]
      have := b01 (has x i)
      grind
  have cap (i : Fin n) : incidence A i ≤ 2 := by
    apply cap_two hi
    apply Classical.byContradiction
    intro h
    exact hs ⟨i, fun x hx => Classical.byContradiction fun e => h ⟨x,hx,e⟩⟩
  obtain ⟨x,hx⟩ : ∃ x, A x := by
    apply Classical.byContradiction
    intro h
    exact hs ⟨⟨0,by omega⟩,fun x hx => False.elim (h ⟨x,hx⟩)⟩
  have b : size (KG n) A + 1 ≤ incidence A x.val.1 + incidence A x.val.2 := by
    rw [← single x (KG n).nodup ((KG n).full _)]
    unfold incidence size
    rw [← tadd,← tadd]
    apply tle
    intro y
    rw [← through_eq x y]
    by_cases hy : A y
    · have e := bit_or (has y x.val.1) (has y x.val.2)
      rw [bit_y (overlap hi hx hy)] at e
      simp [hy]
      omega
    · have no : ¬(has y x.val.1 ∧ has y x.val.2) := by
        rw [through_eq x y]
        intro e
        subst y
        contradiction
      simp [hy,no]
  have := cap x.val.1
  have := cap x.val.2
  omega

theorem cover_lower (hn : 5 ≤ n) : hitGE (KG n) (edgeEggs (KG n)) (choose2 (n-1)) := by
  intro A hA
  have hi : Independent (outside A) := by
    intro x y hx hy e
    obtain ⟨z,hz,p⟩ := hA _ ((edge_mem (KG n)).mpr ⟨x,y,e,rfl⟩)
    rcases hz with rfl|rfl
    · exact hx p
    · exact hy p
  have h := ekr_two hn hi
  rw [size_out] at h
  rw [← target_formula (by omega : 1 ≤ n)]
  omega

def cover {n : Nat} (i : Fin n) : Side (PairV n) := fun x => ¬has x i

theorem adjacent_covered {x y : PairV n} {i : Fin n}
    (hx : has x i) (he : (KG n).edge x y = true) : cover i y := by
  have := (edge_iff x y).mp he
  rcases hx with rfl|rfl
  · exact this.1
  · exact this.2

theorem cover_hits (i : Fin n) : Hits (edgeEggs (KG n)) (cover i) := by
  intro C hc
  obtain ⟨x,y,e,rfl⟩ := (edge_mem _).mp hc
  by_cases h : has x i
  · exact ⟨y,Or.inr rfl,adjacent_covered h e⟩
  · exact ⟨x,Or.inl rfl,h⟩

theorem cover_size (i : Fin n) : size (KG n) (cover i) = choose2 (n-1) := by
  change size (KG n) (outside (fun x => has x i)) = _
  have := i.isLt
  rw [size_out,star_card,target_formula (by omega : 1 ≤ n)]

end KneserGonality
