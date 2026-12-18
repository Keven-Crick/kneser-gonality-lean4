module
public import KneserGonality.Sum

@[expose] public section
namespace KneserGonality
set_option maxHeartbeats 1000000
variable {V W : Type}


variable (G : Graph V)

theorem adj_swap (x y : V) : adj G x y = adj G y x := by simp only [adj,G.symm x y]
theorem adj01 (x y : V) : adj G x y = 0 ∨ adj G x y = 1 := by unfold adj; split <;> simp
theorem adj_nn (x y : V) : 0 ≤ adj G x y := by have := adj01 G x y; omega

theorem lap_sum (f : V → Int) : tot G.vs (lap G f) = 0 := by
  unfold lap
  simp only [Int.mul_sub,tsub]
  have eq : tot G.vs (fun x => tot G.vs (fun y => adj G x y * f y)) =
      tot G.vs (fun x => tot G.vs (fun y => adj G x y * f x)) := by
    rw [swap]
    exact teq fun x => teq fun y => by rw [adj_swap]
  rw [eq,Int.sub_self]

theorem conserve (D f : Divisor V) : deg G (fire G D f) = deg G D := by
  unfold deg fire
  rw [tsub,lap_sum,Int.sub_zero]

theorem lap_sub (f g : Divisor V) (x : V) :
    lap G (fun y => f y - g y) x = lap G f x - lap G g x := by
  unfold lap
  rw [← tsub]
  exact teq fun y => by grind

theorem rank_move (D g : Divisor V) (h : RankOne G D) : RankOne G (fire G D g) := by
  intro x
  obtain ⟨f,hf,hx⟩ := h x
  refine ⟨fun y => f y - g y, ?_⟩
  have he : fire G (fire G D g) (fun y => f y - g y) = fire G D f := by
    funext y
    unfold fire
    rw [lap_sub]
    omega
  rw [he]
  exact ⟨hf,hx⟩

theorem fire_zero (D : Divisor V) : fire G D (fun _ => 0) = D := by
  funext x
  simp [fire,lap,tzero]

/-- Cancellation of the internal pairs leaves the net outflow of the side. -/
theorem flux (f : V → Int) (A : Side V) :
    tot G.vs (fun x => bit (A x) * lap G f x) =
    tot G.vs (fun x => tot G.vs (fun y => bit (A x) * adj G x y * bit (¬ A y) * (f x - f y))) := by
  let F : V → V → Int := fun x y => bit (A x) * adj G x y * bit (A y) * (f x - f y)
  have eq : tot G.vs (fun x => tot G.vs (F x)) = 0 := by
    have h : tot G.vs (fun x => tot G.vs (F x)) =
        0 - tot G.vs (fun x => tot G.vs (F x)) := by
      conv => lhs; rw [swap]
      rw [← tzero G.vs, ← tsub]
      apply teq
      intro x
      rw [← tzero G.vs, ← tsub]
      apply teq
      intro y
      unfold F
      rw [adj_swap G y x]
      grind
    omega
  have plus (z : Int) : z + tot G.vs (fun x => tot G.vs (F x)) = z := by rw [eq,Int.add_zero]
  refine Eq.trans ?_ (plus _)
  rw [← tadd]
  apply teq
  intro x
  unfold lap
  rw [← tscale, ← tadd]
  apply teq
  intro y
  unfold F
  rw [bit_neg]
  grind

def high (f : V → Int) (t : Int) : Side V := fun x => t < f x
def trim (f : V → Int) (t : Int) : V → Int := fun x => max (f x - t) 0

theorem level_cut {D f : Divisor V} (hD : Effective D) (hE : Effective (fire G D f)) (t : Int) :
    cut G (high f t) ≤ deg G D := by
  calc
    _ ≤ tot G.vs (fun x => bit (high f t x) * lap G f x) := by
      rw [flux]
      apply tle
      intro x
      apply tle
      intro y
      by_cases hx : high f t x
      · by_cases hy : high f t y
        · simp [hy]
        · simp only [bit_y hx,bit_y hy,Int.one_mul,Int.mul_one]
          unfold high at hx hy
          rcases adj01 G x y with h|h <;> simp [h] <;> omega
      · simp [hx]
    _ ≤ deg G D := by
      apply tle
      intro x
      have h := hE x
      unfold fire at h
      rcases b01 (high f t x) with k|k <;> simp [k] <;> first | omega | exact hD x

theorem trim_low {D f : Divisor V} {t : Int} {x : V} (hx : f x ≤ t) :
    D x ≤ fire G D (trim f t) x := by
  have : lap G (trim f t) x ≤ 0 := by
    rw [← tzero G.vs]
    apply tle
    intro y
    unfold trim
    rcases adj01 G x y with k|k <;> simp [k] <;> omega
  unfold fire
  omega

theorem trim_hit {D f : Divisor V} (hD : Effective D) {t : Int} {x y : V}
    (hx : f x ≤ t) (hy : t < f y) (e : G.edge x y = true) :
    0 < fire G D (trim f t) x := by
  have : lap G (trim f t) x < 0 := by
    rw [← tzero G.vs]
    apply tlt
    · intro z _
      unfold trim
      rcases adj01 G x z with k|k <;> simp [k] <;> omega
    · exact ⟨y,G.full y,by simp [adj,e,trim]; omega⟩
  have := hD x
  unfold fire
  omega

theorem trim_eff {D f : Divisor V} (hD : Effective D) (hE : Effective (fire G D f))
    (t : Int) : Effective (fire G D (trim f t)) := by
  intro x
  by_cases hx : f x ≤ t
  · exact Int.le_trans (hD x) (trim_low G hx)
  have h : lap G (trim f t) x ≤ lap G f x := by
    apply tle
    intro y
    unfold trim
    rcases adj01 G x y with k|k <;> simp [k] <;> omega
  have := hE x
  unfold fire at *
  omega

end KneserGonality
