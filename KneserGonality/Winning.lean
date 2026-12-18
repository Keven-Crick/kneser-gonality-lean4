module
public import KneserGonality.Arithmetic

@[expose] public section
namespace KneserGonality
set_option maxHeartbeats 1000000
variable {V W : Type}


variable (G : Graph V)
noncomputable def exceptAt (x : V) : Divisor V := fun y => 1 - bit (y = x)

theorem except_lap (x y : V) :
    lap G (exceptAt x) y = adj G y x - bit (y=x) * tot G.vs (adj G y) := by
  unfold lap exceptAt
  rw [← delta x (adj G y) G.nodup (G.full _), ← tscale, ← tsub]
  exact teq fun z => by grind

noncomputable def ones (A : Side V) : Divisor V := fun y => bit (A y)
theorem ones_eff (A : Side V) : Effective (ones A) := by
  intro x
  unfold ones
  have := b01 (A x)
  omega

theorem winning_cover {A : Side V} (h : Hits (edgeEggs G) A)
    (hp : ∀ x, 0 < tot G.vs (adj G x)) : RankOne G (ones A) := by
  intro x
  by_cases hx : A x
  · refine ⟨fun _ => 0,?_⟩
    rw [fire_zero]
    exact ⟨ones_eff A,by simp [ones,hx]⟩
  have hit : 0 < fire G (ones A) (exceptAt x) x := by
    simpa [fire,except_lap,ones,hx,adj,G.loop] using hp x
  refine ⟨exceptAt x,?_,hit⟩
  intro y
  by_cases e : y = x
  · subst y; exact Int.le_of_lt hit
  unfold fire
  rw [except_lap,bit_n e,Int.zero_mul,Int.sub_zero]
  by_cases p : G.edge y x = true
  · have hy : A y := by
      obtain ⟨z,hz,ha⟩ := h _ ((edge_mem G).mpr ⟨y,x,p,rfl⟩)
      rcases hz with rfl|rfl
      · exact ha
      · contradiction
    simp [ones,hy,adj,p]
  · simpa [adj,p] using (ones_eff A y)

theorem upper_large {n : Nat} (hn : 6 ≤ n) : attainable (KG n) (choose2 (n-1)) := by
  let i : Fin n := ⟨0,by omega⟩
  refine ⟨ones (cover i),ones_eff _,winning_cover _ (cover_hits i) ?_,cover_size i⟩
  intro x
  rw [degree_formula (by omega)]
  have h := degree_double (show 2 ≤ n by omega)
  have h' := Int.mul_pos (show 0 < (n:Int)-2 by omega) (show 0 < (n:Int)-3 by omega)
  omega

/-- The two crossing pairs 02 and 13. The other two are 03 and 12. -/
def firstCross (x : PairV 5) : Bool :=
  decide ((x.val.1 = 0 ∧ x.val.2 = 2) ∨ (x.val.1 = 1 ∧ x.val.2 = 3))

def petFire (v y : PairV 5) : Int :=
  if D₀ v = 2 then 0
  else if v.val.2 = 4 then (if D₀ y = 2 then 1 else 0)
  else if D₀ y = 2 then 2
  else if y.val.2 = 4 then 1
  else if firstCross y = firstCross v then 0 else 1

def petCheck (v : PairV 5) : Bool :=
  let E := fire (KG 5) D₀ (petFire v)
  decide (0 < E v) && (pairs 5).all (fun y => decide (0 ≤ E y))

set_option maxRecDepth 8000 in
theorem pet_vectors : (pairs 5).all petCheck = true := by decide +kernel

theorem petersen_divisor :
    Effective D₀ ∧ RankOne (KG 5) D₀ ∧ deg (KG 5) D₀ = 4 := by
  refine ⟨?_,?_,by decide +kernel⟩
  · intro x; unfold D₀; split <;> decide
  intro v
  have h := List.all_eq_true.mp pet_vectors v (pairs_full v)
  unfold petCheck at h
  obtain ⟨p,b⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨petFire v,fun y => of_decide_eq_true (List.all_eq_true.mp b y (pairs_full y)),
    of_decide_eq_true p⟩

end KneserGonality
