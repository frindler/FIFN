module

public import Std

/-!
# Shared parity thresholds for cubical lifting

The scalar part of Sections 4–5 of the cubical proof. Fix one test rectangle.
Record a height by the first integer enlargement of the rectangle containing it.
No representation of cubical chains is needed here.

The theorem `facet_bound_of_pointwise` needs the boundary identity only at
individual heights. It sums it over every threshold, counting both endpoints
of each transverse edge. The cubical identification is proved in
`Incidence` for every binary test simultaneously.
-/

@[expose] public section
namespace FIFN.Young.ParityCuts

/-- Number of true values of a binary test before threshold n. -/
def score (a : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => score a n + (a n).toNat

/-- Membership in the enlargement at time t for a height entering at d. -/
def inside (d t : Nat) : Bool := decide (d ≤ t)

/-- The two endpoints of a transverse edge contribute modulo two. -/
def cut (e : Nat × Nat) (t : Nat) : Bool :=
  xor (inside e.1 t) (inside e.2 t)

/-- Parity of a list, with multiplicity, against a test. -/
def oddCount {α : Type} (p : α → Bool) : List α → Bool
  | [] => false
  | x :: xs => xor (p x) (oddCount p xs)

/-- Sum a list of binary contributions modulo two at each threshold. -/
def parity {α : Type} (f : α → Nat → Bool) (xs : List α) (t : Nat) : Bool :=
  oddCount (fun x => f x t) xs

private theorem xor_bounds (x y : Bool) :
    (xor x y).toNat ≤ x.toNat + y.toNat ∧
    x.toNat ≤ y.toNat + (xor x y).toNat ∧
    y.toNat ≤ x.toNat + (xor x y).toNat := by
  cases x <;> cases y <;> decide

/-- All three triangle inequalities for two binary tests and their discrepancy. -/
theorem score_triangle (a b : Nat → Bool) (n : Nat) :
    let c := fun t => xor (a t) (b t)
    score c n ≤ score a n + score b n ∧
    score a n ≤ score b n + score c n ∧
    score b n ≤ score a n + score c n := by
  dsimp only
  induction n with
  | zero => simp [score]
  | succ n ih =>
    have h := xor_bounds (a n) (b n)
    simp only [score]
    omega

/-- Exact count of thresholds separating two endpoints, including truncation. -/
theorem cut_count (e : Nat × Nat) (n : Nat) :
    score (cut e) n =
      ((n - e.1) - (n - e.2)) + ((n - e.2) - (n - e.1)) := by
  induction n with
  | zero => simp [score]
  | succ n ih =>
    rw [score, ih]
    unfold cut inside
    by_cases a : e.1 ≤ n <;> by_cases b : e.2 ≤ n <;> simp [a, b] <;> omega

/-- Entry times differ by at most one on a unit edge. -/
def adjacentTimes (e : Nat × Nat) : Prop :=
  e.1 ≤ e.2 + 1 ∧ e.2 ≤ e.1 + 1

theorem unit_edge (e : Nat × Nat) (h : adjacentTimes e) (n : Nat) :
    score (cut e) n ≤ 1 := by
  rw [cut_count]
  unfold adjacentTimes at h
  omega

private theorem score_le (a : Nat → Bool) (n : Nat) : score a n ≤ n := by
  induction n with
  | zero => simp [score]
  | succ n ih =>
    rw [score]
    cases a n <;> simp <;> omega

private theorem parity_bound {α : Type} (f : α → Nat → Bool) (xs : List α)
    (n c : Nat) (bound : ∀ x ∈ xs, score (f x) n ≤ c) :
    score (parity f xs) n ≤ xs.length * c := by
  induction xs with
  | nil =>
    induction n with
    | zero => simp [score]
    | succ n ih => simp [score, parity, oddCount] at ih ⊢; omega
  | cons x xs ih =>
    have hx := bound x (by simp)
    have hr := ih (fun y hy => bound y (by simp [hy]))
    change score (fun t => xor (f x t) (parity f xs t)) n ≤ (xs.length + 1) * c
    rw [Nat.succ_mul]
    have ht := (score_triangle (f x) (parity f xs) n).1
    omega

private theorem score_eq {a b : Nat → Bool} {n : Nat}
    (h : ∀ t < n, a t = b t) : score a n = score b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [score, score, h n (by omega), ih (fun t ht => h t (by omega))]

/-- Bound the number of thresholds at which the two parities disagree. -/
theorem facet_discrepancy (a b : Nat → Bool) (edges : List (Nat × Nat))
    (defects : List Nat) (n : Nat)
    (unit : ∀ e ∈ edges, adjacentTimes e)
    (incidence : ∀ t < n, xor (a t) (b t) =
      xor (parity cut edges t) (parity inside defects t)) :
    score (fun t => xor (a t) (b t)) n ≤ edges.length + defects.length * n := by
  rw [score_eq incidence]
  have he := parity_bound cut edges n 1 (fun e h => unit_edge e (unit e h) n)
  have hd := parity_bound inside defects n n (fun d _ => score_le (inside d) n)
  have hs := (score_triangle (parity cut edges) (parity inside defects) n).1
  omega

/-- Disagreements through h control every shorter difference of scores. -/
theorem score_bound (a b : Nat → Bool) {n h c : Nat} (hn : n ≤ h)
    (hc : score (fun t => xor (a t) (b t)) h ≤ c) :
    score a n ≤ score b n + c ∧ score b n ≤ score a n + c := by
  have mono (f : Nat → Bool) : score f n ≤ score f h := by
    clear hc
    induction hn with
    | refl => exact Nat.le_refl _
    | step _ ih => rw [score]; omega
  have := Nat.le_trans (mono _) hc
  have ht := (score_triangle a b n).2
  omega

/-- The local shared-threshold estimate. Each transverse face contributes
at most one, and each boundary defect contributes at most n. The two
inequalities express an absolute difference without choosing a sign. -/
theorem facet_bound (a b : Nat → Bool) (edges : List (Nat × Nat))
    (defects : List Nat) (n : Nat)
    (unit : ∀ e ∈ edges, adjacentTimes e)
    (incidence : ∀ t < n, xor (a t) (b t) =
      xor (parity cut edges t) (parity inside defects t)) :
    let budget := edges.length + defects.length * n
    score a n ≤ score b n + budget ∧ score b n ≤ score a n + budget :=
  score_bound a b (Nat.le_refl n) (facet_discrepancy a b edges defects n unit incidence)

private theorem score_constant (p : Bool) (n : Nat) :
    score (fun _ => p) n = if p then n else 0 := by
  induction n with
  | zero => simp [score]
  | succ n ih => rw [score, ih]; cases p <;> simp

/-- If neither column changes parity for b+1 steps, a score discrepancy
bounded by b forces equal initial parities. This detects isolated rectangles. -/
theorem stable_parity (a b : Nat → Bool) (r : Nat)
    (ha : ∀ t < r + 1, a t = a 0) (hb : ∀ t < r + 1, b t = b 0)
    (hab : score a (r + 1) ≤ score b (r + 1) + r)
    (hba : score b (r + 1) ≤ score a (r + 1) + r) : a 0 = b 0 := by
  have ea : score a (r + 1) = score (fun _ => a 0) (r + 1) := score_eq ha
  have eb : score b (r + 1) = score (fun _ => b 0) (r + 1) := score_eq hb
  rw [ea, eb, score_constant, score_constant] at hab hba
  split at hab <;> split at hab <;> simp_all <;> omega


section Incidence

variable {α : Type}

private theorem interchange (a b c d : Bool) :
    xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem oddCount_xor (p q : α → Bool) (xs : List α) :
    oddCount (fun z => xor (p z) (q z)) xs = xor (oddCount p xs) (oddCount q xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [oddCount, oddCount, oddCount, ih, interchange]

private theorem oddCount_false (p : α → Bool) (xs : List α)
    (hp : ∀ x ∈ xs, p x = false) : oddCount p xs = false := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [oddCount, hp x (by simp), ih (fun y hy => hp y (by simp [hy]))]
    rfl

private theorem oddCount_append (p : α → Bool) (xs ys : List α) :
    oddCount p (xs ++ ys) = xor (oddCount p xs) (oddCount p ys) := by
  induction xs with
  | nil => simp [oddCount]
  | cons x xs ih => simp only [List.cons_append, oddCount, ih, Bool.xor_assoc]

/-- If every height occurs an even number of times, its contributions cancel
against every binary test. Peel off a singleton test at a time. -/
theorem oddCount_of_singletons [DecidableEq α] (xs : List α)
    (h : ∀ z, oddCount (fun x => decide (x = z)) xs = false)
    (p : α → Bool) : oddCount p xs = false := by
  suffices ∀ s : List α, ∀ q : α → Bool, (∀ x ∈ xs, q x = true → x ∈ s) →
      oddCount q xs = false from this xs p (fun _ hx _ => hx)
  intro s
  induction s with
  | nil =>
    intro q hq
    apply oddCount_false
    intro x hx
    simpa using hq x hx
  | cons z s ih =>
    intro q hq
    by_cases hz : q z = true
    · let r := fun x => xor (q x) (decide (x = z))
      have hr : oddCount r xs = false := by
        apply ih
        intro x hx hxr
        by_cases e : x = z
        · simp [r, e, hz] at hxr
        · have := hq x hx (by simpa [r, e] using hxr)
          simpa [e] using this
      unfold r at hr
      simpa [oddCount_xor, h z] using hr
    · apply ih
      intro x hx hqx
      have e : x ≠ z := fun e => hz (e ▸ hqx)
      simpa [e] using hq x hx hqx

/-- At a single height the two horizontal columns, the two endpoints of
each transverse edge, and the boundary defects sum to zero modulo two. -/
def incidenceAt (left right : List α) (edges : List (α × α)) (defects : List α)
    (p : α → Bool) : Prop :=
  xor (oddCount p left) (oddCount p right) =
    xor (oddCount (fun e => xor (p e.1) (p e.2)) edges) (oddCount p defects)

private theorem oddCount_endpoints (p : α → Bool) (edges : List (α × α)) :
    oddCount p (edges.flatMap fun e => [e.1, e.2]) =
      oddCount (fun e => xor (p e.1) (p e.2)) edges := by
  induction edges with
  | nil => rfl
  | cons e edges ih =>
    simp only [List.flatMap_cons, oddCount_append, oddCount, Bool.xor_false, ih]

private theorem incidenceAt_iff (left right : List α) (edges : List (α × α))
    (defects : List α) (p : α → Bool) :
    incidenceAt left right edges defects p ↔
      oddCount p ((left ++ right) ++ ((edges.flatMap fun e => [e.1, e.2]) ++ defects)) = false := by
  have hx (a b : Bool) : a = b ↔ xor a b = false := by cases a <;> cases b <;> decide
  simp only [incidenceAt, oddCount_append, oddCount_endpoints]
  exact hx _ _

/-- Sum the pointwise mod-two identity over an arbitrary set of heights. -/
theorem incidenceAt_of_singletons [DecidableEq α] (left right : List α)
    (edges : List (α × α)) (defects : List α)
    (h : ∀ z, incidenceAt left right edges defects (fun x => decide (x = z)))
    (p : α → Bool) : incidenceAt left right edges defects p := by
  apply (incidenceAt_iff ..).mpr
  exact oddCount_of_singletons _ (fun z => (incidenceAt_iff ..).mp (h z)) p

private theorem oddCount_map {β : Type} (p : β → Bool) (f : α → β) (xs : List α) :
    oddCount p (xs.map f) = oddCount (fun x => p (f x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, oddCount, ih]

/-- Parity inside the region at threshold t, for a column of heights. -/
def column (entry : α → Nat) (xs : List α) (t : Nat) : Bool :=
  oddCount (fun z => inside (entry z) t) xs

/-- Apply the discrepancy estimate to a common family of height tests. -/
theorem discrepancy_of_incidence (left right : List α) (edges : List (α × α))
    (defects : List α) (inc : ∀ p, incidenceAt left right edges defects p)
    (entry : α → Nat) (unit : ∀ e ∈ edges, adjacentTimes (entry e.1, entry e.2)) (h : Nat) :
    score (fun t => xor (column entry left t) (column entry right t)) h ≤
      edges.length + defects.length * h := by
  let times := fun e : α × α => (entry e.1, entry e.2)
  have hu : ∀ e ∈ edges.map times, adjacentTimes e := by
    intro e he
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
    exact unit a ha
  have bound := facet_discrepancy (column entry left) (column entry right) (edges.map times)
    (defects.map entry) h hu (by
      intro t _
      unfold parity
      rw [oddCount_map, oddCount_map]
      exact inc (fun z => inside (entry z) t))
  simpa only [List.length_map] using bound

/-- The shared threshold estimate from pointwise incidence. The same budget
works for every test region whose entry times change by at most one along
each transverse edge, and every number of thresholds up to h. -/
theorem facet_bound_of_pointwise [DecidableEq α] (left right : List α)
    (edges : List (α × α)) (defects : List α)
    (pointwise : ∀ z, incidenceAt left right edges defects (fun x => decide (x = z)))
    (entry : α → Nat)
    (unit : ∀ e ∈ edges, adjacentTimes (entry e.1, entry e.2))
    {n h : Nat} (hn : n ≤ h) :
    let budget := edges.length + defects.length * h
    score (column entry left) n ≤ score (column entry right) n + budget ∧
    score (column entry right) n ≤ score (column entry left) n + budget :=
  score_bound _ _ hn (discrepancy_of_incidence left right edges defects
    (incidenceAt_of_singletons left right edges defects pointwise) entry unit h)

private theorem column_constant (entry : α → Nat) (xs : List α) (r : Nat)
    (gap : ∀ z ∈ xs, entry z = 0 ∨ r < entry z) (t : Nat) (ht : t < r + 1) :
    column entry xs t = column entry xs 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx : inside (entry x) t = inside (entry x) 0 := by
      unfold inside
      rcases gap x (by simp) with h | h
      · simp [h]
      · simp [show ¬ entry x ≤ t by omega, show entry x ≠ 0 by omega]
    have hr := ih (fun z hz => gap z (by simp [hz]))
    unfold column at *
    rw [oddCount, oddCount, hx, hr]

/-- A test region separated from every outside height by more than r has
the same parity in both columns whenever their scores differ by at most r.
Here the columns may be far apart, after applying the maximal estimate. -/
theorem isolated_parity (entry : α → Nat) (left right : List α) (r : Nat)
    (gap : ∀ z ∈ left ++ right, entry z = 0 ∨ r < entry z)
    (hab : score (column entry left) (r + 1) ≤ score (column entry right) (r + 1) + r)
    (hba : score (column entry right) (r + 1) ≤ score (column entry left) (r + 1) + r) :
    column entry left 0 = column entry right 0 :=
  stable_parity _ _ r
    (column_constant entry left r (fun z hz => gap z (by simp [hz])))
    (column_constant entry right r (fun z hz => gap z (by simp [hz]))) hab hba

end Incidence

end FIFN.Young.ParityCuts
