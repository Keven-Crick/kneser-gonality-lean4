module
public import KneserGonality.Firing

@[expose] public section
namespace KneserGonality
set_option maxHeartbeats 1000000
variable {V W : Type}


variable (G : Graph V)

theorem top_hit {D f : Divisor V} {C : Side V} (hc : Egg G C) (hD : Effective D)
    (miss : ¬ meets C (supp D)) (hE : Effective (fire G D f))
    (gain : meets C (supp (fire G D f))) :
    ∃ t, inside C (outside (high f t)) ∧ meets C (supp (fire G D (trim f t))) := by
  obtain ⟨a,ha,hm⟩ := finiteMax G C f hc.1
  refine ⟨f a,fun x hx => Int.not_lt.mpr (hm x hx),?_⟩
  apply Classical.byContradiction
  intro hn
  have zero : ∀ x, C x → D x ≤ 0 := fun x hx => Int.le_of_not_gt fun h => miss ⟨x,hx,h⟩
  have le (x : V) (hx : C x) (p : f x = f a) (y : V) :
      0 ≤ adj G x y * (f x - f y) := by
    by_cases he : G.edge x y = true
    · have hy : f y ≤ f a := Int.le_of_not_gt fun h =>
        hn ⟨x,hx,trim_hit G hD (hm x hx) h he⟩
      simp [adj,he]
      omega
    · simp [adj,he]
  have flat : ∀ x, C x → f x = f a := by
    intro x hx
    apply Classical.byContradiction
    intro h
    obtain ⟨u,v,hu,hv,pu,pv,e⟩ := hc.2 (fun y => f y = f a) ⟨a,ha,rfl⟩ ⟨x,hx,h⟩
    have pos : 0 < lap G f u := by
      rw [← tzero G.vs]
      apply tlt (fun y _ => le u hu pu y)
      refine ⟨v,G.full v,?_⟩
      have := hm v hv
      simp [adj,e]
      omega
    have := zero u hu
    have h' := hE u
    unfold fire at h'
    omega
  obtain ⟨x,hx,hp⟩ := gain
  have h0 := zero x hx
  have h1 : 0 ≤ lap G f x := tpos (le x hx (flat x hx))
  unfold supp fire at hp
  omega

theorem transfer {D f : Divisor V} {C : Side V} (hc : Egg G C) (hD : Effective D)
    {t : Int} (low : meets C (outside (high f t))) (old : meets C (supp D)) :
    meets C (supp (fire G D (trim f t))) := by
  by_cases h : meets C (high f t)
  · obtain ⟨x,y,hx,hy,px,py,e⟩ := hc.2 _ h low
    rw [G.symm] at e
    exact ⟨y,hy,trim_hit G hD (Int.le_of_not_gt py) px e⟩
  obtain ⟨x,hx,hp⟩ := old
  have hl : f x ≤ t := Int.le_of_not_gt fun hh => h ⟨x,hx,hh⟩
  exact ⟨x,hx,Int.lt_of_lt_of_le hp (trim_low G hl)⟩

noncomputable def score (S : List (Side V)) (D : Divisor V) :=
  tot S (fun C => bit (meets C (supp D)))

theorem best {S : List (Side V)} {m : Int} (hm : attainable G m) :
    ∃ D, (Effective D ∧ RankOne G D ∧ deg G D = m) ∧
      ∀ E, (Effective E ∧ RankOne G E ∧ deg G E = m) → score S E ≤ score S D := by
  apply boundedMax (b := (S.length : Int)) hm
  intro D _
  rw [← tone S]
  exact tle fun x => by have := b01 (meets x (supp D)); omega

theorem scramble_bound {S : List (Side V)} {m r : Int} (hs : Scramble G S)
    (ho : orderGE G S r) (hm : attainable G m) : r ≤ m := by
  obtain ⟨D,⟨hD,hr,hd⟩,opt⟩ := best G (S:=S) hm
  by_cases h : Hits S (supp D)
  · apply Int.le_trans (ho.1 _ h)
    rw [← hd]
    apply tle
    intro x
    have := hD x
    unfold supp
    by_cases p : 0 < D x <;> simp [p] <;> omega
  have miss : ∃ C ∈ S, ¬ meets C (supp D) := by
    apply Classical.byContradiction
    intro hn
    exact h fun C hc => Classical.byContradiction fun e => hn ⟨C,hc,e⟩
  obtain ⟨C,hc,hm0⟩ := miss
  obtain ⟨a,ha⟩ := (hs C hc).1
  obtain ⟨f,he,hp⟩ := hr a
  obtain ⟨t,lo,gain⟩ := top_hit G (hs C hc) hD hm0 he ⟨a,ha,hp⟩
  by_cases hegg : ∃ B ∈ S, inside B (high f t)
  · rw [← hd]
    exact Int.le_trans (ho.2 _ ⟨hegg,C,hc,lo⟩) (level_cut G hD he t)
  let F := fire G D (trim f t)
  have hF : Effective F := trim_eff G hD he t
  have hle := opt F ⟨hF,rank_move G D _ hr,(conserve G D _).trans hd⟩
  have hlt : score S D < score S F := by
    apply tlt
    · intro B hb
      have low : meets B (outside (high f t)) := by
        apply Classical.byContradiction
        intro hn
        exact hegg ⟨B,hb,fun x hx => Classical.byContradiction fun e => hn ⟨x,hx,e⟩⟩
      by_cases old : meets B (supp D)
      · have new : meets B (supp F) := transfer G (hs _ hb) hD low old
        simp [old,new]
      · rw [bit_n old]
        have := b01 (meets B (supp F))
        omega
    · exact ⟨C,hc,by unfold F; simp [hm0,gain]⟩
  omega

theorem minimum {P : Int → Prop} (h : ∃ a, P a) {b : Int} (hb : ∀ x, P x → b ≤ x) :
    P (leastVal P) ∧ ∀ y, P y → leastVal P ≤ y := by
  obtain ⟨u,hu,hw⟩ := boundedMax (w := fun x : Int => -x) (b := -b) h
    (fun x hx => by have := hb x hx; omega)
  have he : ∃ a, P a ∧ ∀ y, P y → a ≤ y :=
    ⟨u,hu,fun y hy => by have := hw y hy; omega⟩
  unfold leastVal
  rw [dite_eq_left he]
  exact Classical.choose_spec he

theorem gon_min : attainable G (dgon G) ∧ ∀ m, attainable G m → dgon G ≤ m := by
  apply minimum (b := 0)
  · refine ⟨_,fun _ => 1,fun _ => by show (0:Int) ≤ 1; decide,?_,rfl⟩
    intro x
    refine ⟨fun _ => 0,?_⟩
    rw [fire_zero]
    exact ⟨fun _ => by show (0:Int) ≤ 1; decide, by decide⟩
  · rintro _ ⟨D,h,_,rfl⟩
    exact tpos h

theorem sn_max : feasible G (sn G) ∧ ∀ r, feasible G r → r ≤ sn G := by
  have h0 : feasible G (-0) := by
    refine ⟨[],by simp [Scramble],?_,?_⟩
    · intro A _
      rw [Int.neg_zero]
      exact tpos fun x => by have := b01 (A x); omega
    · simp [Splits,eggGE]
  have h := minimum (P:=fun m => feasible G (-m)) (b := -dgon G) ⟨0,h0⟩
    (by rintro m ⟨S,hs,ho⟩; have := scramble_bound G hs ho (gon_min G).1; omega)
  refine ⟨h.1,fun r hr => ?_⟩
  have := h.2 (-r) (by simpa using hr)
  unfold sn
  omega

theorem sn_le_dgon : sn G ≤ dgon G := by
  obtain ⟨S,hs,ho⟩ := (sn_max G).1
  exact scramble_bound G hs ho (gon_min G).1

theorem sandwich {r : Int} (h : feasible G r) (k : attainable G r) :
    sn G = r ∧ dgon G = r := by
  have := (sn_max G).2 _ h
  have := (gon_min G).2 _ k
  have := sn_le_dgon G
  omega

end KneserGonality
