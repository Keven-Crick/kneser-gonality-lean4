module
public import KneserGonality.Basic

@[expose] public section
namespace KneserGonality
set_option maxHeartbeats 1000000
variable {V W : Type}


@[simp] theorem bit_y {p : Prop} (h : p) : bit p = 1 := by simp [bit,h]
@[simp] theorem bit_n {p : Prop} (h : ¬p) : bit p = 0 := by simp [bit,h]
theorem b01 (p : Prop) : bit p = 0 ∨ bit p = 1 := by by_cases h : p <;> simp [h]
theorem bit_neg (p : Prop) : bit (¬p) = 1 - bit p := by by_cases h : p <;> simp [h]
theorem bit_and (p q : Prop) : bit (p ∧ q) = bit p * bit q := by by_cases h : p <;> simp [h]
theorem bit_or (p q : Prop) : bit (p ∨ q) = bit p + bit q - bit (p ∧ q) := by
  by_cases h : p <;> by_cases g : q <;> simp [h,g]

variable {L : List V} {f g : V → Int}
theorem teq (h : ∀ x, f x = g x) : tot L f = tot L g := by rw [funext h]
theorem tcons (x : V) : tot (x::L) f = f x + tot L f := by simp [tot]
theorem tadd (L : List V) (f g : V → Int) :
    tot L (fun x => f x + g x) = tot L f + tot L g := by
  induction L with
  | nil => simp [tot]
  | cons x l ih => simp only [tcons,ih]; omega
theorem tsub (L : List V) (f g : V → Int) :
    tot L (fun x => f x - g x) = tot L f - tot L g := by
  induction L with
  | nil => simp [tot]
  | cons x l ih => simp only [tcons,ih]; omega
theorem tscale (L : List V) (a : Int) (f : V → Int) :
    tot L (fun x => a * f x) = a * tot L f := by
  induction L with
  | nil => simp [tot]
  | cons x l ih => simp only [tcons,ih,Int.mul_add]
theorem tright (L : List V) (f : V → Int) (a : Int) :
    tot L (fun x => f x * a) = tot L f * a := by
  induction L with
  | nil => simp [tot]
  | cons x l ih => simp only [tcons,ih,Int.add_mul]
theorem tconst (L : List V) (a : Int) : tot L (fun _ => a) = L.length * a := by
  induction L with
  | nil => simp [tot]
  | cons x l ih => simp [tcons,ih,Int.add_mul,Int.add_comm]
theorem tzero (L : List V) : tot L (fun _ => 0) = 0 := by simp [tconst]
theorem tone (L : List V) : tot L (fun _ => 1) = L.length := by simp [tconst]
theorem swap (L : List V) (M : List W) (f : V → W → Int) :
    tot L (fun x => tot M (fun y => f x y)) = tot M (fun y => tot L (fun x => f x y)) := by
  induction L with
  | nil =>
    have zz (g : V → Int) : tot [] g = 0 := rfl
    simp only [zz,tzero]
  | cons x l ih => simp only [tcons,ih,tadd]

theorem tleM (h : ∀ x ∈ L, f x ≤ g x) : tot L f ≤ tot L g := by
  induction L with
  | nil => exact Int.le_refl 0
  | cons a l ih =>
    rw [tcons,tcons]
    exact Int.add_le_add (h _ (by simp)) (ih fun x hx => h _ (by simp [hx]))
theorem tle (h : ∀ x, f x ≤ g x) : tot L f ≤ tot L g := tleM fun x _ => h x
theorem tpos (h : ∀ x, 0 ≤ f x) : 0 ≤ tot L f := by
  rw [← tzero L]
  exact tle h
theorem tlt (h : ∀ x ∈ L, f x ≤ g x) (k : ∃ x ∈ L, f x < g x) : tot L f < tot L g := by
  induction L with
  | nil => simp at k
  | cons a l ih =>
    rw [tcons,tcons]
    have h1 := h a (by simp)
    have h2 : ∀ x ∈ l, f x ≤ g x := fun x hx => h x (by simp [hx])
    obtain ⟨x,hx,hg⟩ := k
    rcases List.mem_cons.mp hx with rfl|hx
    · have := tleM h2; omega
    · have := ih h2 ⟨x,hx,hg⟩; omega

theorem delta (u : V) (f : V → Int) (hn : L.Nodup) (hu : u ∈ L) :
    tot L (fun x => bit (x = u) * f x) = f u := by
  induction L with
  | nil => simp at hu
  | cons x l ih =>
    rw [tcons]
    obtain ⟨h1,h2⟩ := List.nodup_cons.mp hn
    rcases List.mem_cons.mp hu with rfl|hu
    · have e : tot l (fun y => bit (y = u) * f y) = 0 := by
        rw [← tzero l]
        unfold tot
        congr 1
        apply List.map_congr_left
        intro y hy
        have n : y ≠ u := by intro he; subst y; contradiction
        simp [n]
      simp [e]
    · have n : x ≠ u := by intro he; subst x; contradiction
      simp [ih h2 hu,n]

theorem single (u : V) (hn : L.Nodup) (hu : u ∈ L) : tot L (fun x => bit (x = u)) = 1 := by
  simpa using delta u (fun _ => 1) hn hu

theorem maxAux (P : V → Prop) (w : V → Int) (b : Int)
    (hb : ∀ x, P x → w x ≤ b) (k : Nat) (a : V) (ha : P a) (hk : b ≤ w a + k) :
    ∃ x, P x ∧ ∀ y, P y → w y ≤ w x := by
  induction k generalizing a with
  | zero => exact ⟨a,ha,fun y hy => by have := hb y hy; omega⟩
  | succ k ih =>
    by_cases h : ∃ y, P y ∧ w a < w y
    · obtain ⟨y,hy,he⟩ := h
      exact ih y hy (by omega)
    · exact ⟨a,ha,fun y hy => Int.le_of_not_gt fun e => h ⟨y,hy,e⟩⟩

theorem boundedMax {P : V → Prop} {w : V → Int} {b : Int}
    (ha : ∃ x, P x) (hb : ∀ x, P x → w x ≤ b) :
    ∃ x, P x ∧ ∀ y, P y → w y ≤ w x := by
  obtain ⟨x,hx⟩ := ha
  exact maxAux P w b hb (b - w x).toNat x hx (by omega)

theorem finiteMax (G : Graph V) (P : Side V) (w : V → Int) (ha : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, P y → w y ≤ w x := by
  apply boundedMax (b := tot G.vs (fun x => max (w x) 0)) ha
  intro x _
  rw [← delta x w G.nodup (G.full x)]
  apply tle
  intro y
  rcases b01 (y=x) with h|h <;> simp [h] <;> omega

end KneserGonality
