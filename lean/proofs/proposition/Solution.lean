import Target

-- A label which decreases towards z and varies by at most one on edges
-- gives both a walk of the claimed length and a lower bound on every walk.
private theorem wp_distance {V : Type} (G : SimpleGraph V) (z : V) (f : V → ℕ)
    (hz : f z = 0)
    (edge : ∀ x y, G.Adj x y → f x ≤ f y + 1)
    (step : ∀ x, x = z ∨ ∃ y, G.Adj x y ∧ f y < f x)
    (x : V) : G.dist x z = f x := by
  have upper (v : V) : ∃ p : G.Walk v z, p.length ≤ f v := by
    induction v using (measure f).wf.induction with
    | h v ih =>
      rcases step v with rfl | ⟨w, e, lt⟩
      · exact ⟨.nil, Nat.zero_le _⟩
      obtain ⟨p, hp⟩ := ih w lt
      exact ⟨.cons e p, Nat.succ_le_of_lt (hp.trans_lt lt)⟩
  have lower {v w : V} (p : G.Walk v w) : f v ≤ p.length + f w := by
    induction p with
    | nil => simp
    | cons e p ih =>
      have := edge _ _ e
      rw [SimpleGraph.Walk.length_cons]
      omega
  obtain ⟨p, hp⟩ := upper x
  refine le_antisymm ((SimpleGraph.dist_le p).trans hp) ?_
  have reach : G.Reachable x z := ⟨p⟩
  obtain ⟨q, hq⟩ := reach.exists_walk_length_eq_dist
  simpa [hz, hq] using lower q

private abbrev WpV (r : ℕ) := ThetaVertex (thetaLengths 3 3 r)
private abbrev wpG (r : ℕ) := thetaGraph (thetaLengths 3 3 r)

-- The index t of the long path is zero at y₁.
private def wpLong (r t : ℕ) : ℕ × ℕ :=
  (min (t + 2) (r - (t + 1) + 2), min t (r - (t + 1) + 4))

private def wpLabel (r : ℕ) : WpV r → ℕ × ℕ
  | .inl u => if u = 0 then (1, 1) else (2, min (r - 1) 4)
  | .inr ⟨i, j⟩ =>
    if i = 2 then wpLong r j.val
    else (if i = 0 then j.val else j.val + 2, if j.val = 0 then 2 else min r 3)

private theorem wp_cases {r : ℕ} (x : WpV r) :
    x = .inl 0 ∨ x = .inl 1 ∨
    x = shortVertex r 0 0 ∨ x = shortVertex r 0 1 ∨
    x = shortVertex r 1 0 ∨ x = shortVertex r 1 1 ∨
    ∃ j, x = longVertex r j := by
  rcases x with u | ⟨i, j⟩
  · fin_cases u <;> simp
  fin_cases i
  · change Fin 2 at j
    fin_cases j
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr (.inl rfl)))
  · change Fin 2 at j
    fin_cases j
    · exact .inr (.inr (.inr (.inr (.inl rfl))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl rfl)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr ⟨j, rfl⟩)))))

private def wpNear (a b : ℕ × ℕ) : Prop :=
  a.1 ≤ b.1 + 1 ∧ a.2 ≤ b.2 + 1 ∧ b.1 ≤ a.1 + 1 ∧ b.2 ≤ a.2 + 1

private def wpForward (r : ℕ) (x y : WpV r) : Prop :=
  let lengths := thetaLengths 3 3 r
  match x, y with
  | .inl u, .inl v => u = 0 ∧ v = 1 ∧ ∃ i, lengths i = 1
  | .inl u, .inr ⟨_, j⟩ => u = 0 ∧ j.val = 0
  | .inr ⟨i, j⟩, .inl v => v = 1 ∧ j.val + 1 = lengths i - 1
  | .inr ⟨i, j⟩, .inr ⟨i', j'⟩ => i = i' ∧ j.val + 1 = j'.val

private theorem wp_forward {r : ℕ} (hr : 2 ≤ r) (x y : WpV r)
    (h : wpForward r x y) : wpNear (wpLabel r x) (wpLabel r y) := by
  rcases x with u | ⟨i,j⟩ <;> rcases y with v | ⟨k,l⟩
  · obtain ⟨_, _, m, hm⟩ := h
    fin_cases m
    · exact absurd hm (show (3 : ℕ) ≠ 1 by decide)
    · exact absurd hm (show (3 : ℕ) ≠ 1 by decide)
    · change r = 1 at hm
      omega
  · obtain ⟨rfl, hl⟩ := h
    fin_cases k <;> simp [wpNear, wpLabel, wpLong, hl]
  · obtain ⟨rfl, hj⟩ := h
    fin_cases i
    · change j.val + 1 = 2 at hj
      simp [wpNear, wpLabel, show j.val = 1 by omega]
      omega
    · change j.val + 1 = 2 at hj
      simp [wpNear, wpLabel, show j.val = 1 by omega]
      omega
    · change j.val + 1 = r - 1 at hj
      simp [wpNear, wpLabel, wpLong]
      omega
  · obtain ⟨rfl, hstep⟩ := h
    have hl := l.isLt
    fin_cases i
    · change l.val < 2 at hl
      simp [wpNear, wpLabel, show j.val = 0 by omega, show l.val = 1 by omega]
      omega
    · change l.val < 2 at hl
      simp [wpNear, wpLabel, show j.val = 0 by omega, show l.val = 1 by omega]
      omega
    · simp [wpNear, wpLabel, wpLong]
      omega

private theorem wp_edge {r : ℕ} (hr : 2 ≤ r) (x y : WpV r)
    (e : (wpG r).Adj x y) : wpNear (wpLabel r x) (wpLabel r y) := by
  have dirs : wpForward r x y ∨ wpForward r y x := by
    rcases x with u | ⟨i,j⟩ <;> rcases y with v | ⟨k,l⟩ <;> exact e.2
  rcases dirs with h | h
  · exact wp_forward hr x y h
  obtain ⟨a,b,c,d⟩ := wp_forward hr y x h
  exact ⟨c,d,a,b⟩

private theorem wp_long_edge {r : ℕ} (j l : LongInterior r)
    (h : j.val + 1 = l.val) : (wpG r).Adj (longVertex r j) (longVertex r l) := by
  refine ⟨?_, Or.inl ⟨rfl, h⟩⟩
  intro he
  have hj : j.val = l.val := congrArg (fun x : WpV r =>
    match x with
    | .inl _ => 0
    | .inr p => p.2.val) he
  omega

private theorem wp_left {r : ℕ} (j : LongInterior r) (h : j.val = 0) :
    (wpG r).Adj (.inl 0) (longVertex r j) :=
  ⟨by simp [longVertex], Or.inl ⟨rfl, h⟩⟩

private theorem wp_right {r : ℕ} (j : LongInterior r) (h : j.val + 1 = r - 1) :
    (wpG r).Adj (longVertex r j) (.inl 1) :=
  ⟨by simp [longVertex], Or.inl ⟨rfl, h⟩⟩

private def wpDrop {r : ℕ} (c : ℕ × ℕ → ℕ) (x : WpV r) : Prop :=
  ∃ y, (wpG r).Adj x y ∧ c (wpLabel r y) < c (wpLabel r x)

private theorem wp_long_fst {r : ℕ} (j : LongInterior r) :
    wpDrop Prod.fst (longVertex r j) := by
  have hj : j.val < r - 1 := j.isLt
  by_cases h : j.val ≤ r - (j.val + 1)
  · by_cases h0 : j.val = 0
    · refine ⟨.inl 0, (wp_left j h0).symm, ?_⟩
      change 1 < (wpLong r j.val).1
      unfold wpLong
      dsimp
      omega
    let l : LongInterior r := ⟨j.val - 1, show j.val - 1 < r - 1 by omega⟩
    refine ⟨longVertex r l, (wp_long_edge l j (by dsimp [l]; omega)).symm, ?_⟩
    change (wpLong r (j.val - 1)).1 < (wpLong r j.val).1
    dsimp [wpLong]
    omega
  by_cases hv : j.val + 1 = r - 1
  · refine ⟨.inl 1, wp_right j hv, ?_⟩
    change 2 < (wpLong r j.val).1
    dsimp [wpLong]
    omega
  let l : LongInterior r := ⟨j.val + 1, show j.val + 1 < r - 1 by omega⟩
  refine ⟨longVertex r l, wp_long_edge j l rfl, ?_⟩
  change (wpLong r (j.val + 1)).1 < (wpLong r j.val).1
  dsimp [wpLong]
  omega

private theorem wp_long_snd {r : ℕ} (first j : LongInterior r) (hf : first.val = 0) :
    longVertex r j = longVertex r first ∨ wpDrop Prod.snd (longVertex r j) := by
  have hj : j.val < r - 1 := j.isLt
  by_cases h0 : j.val = 0
  · exact Or.inl (congrArg (longVertex r) (Fin.ext (h0.trans hf.symm)))
  right
  by_cases h : j.val ≤ r - (j.val + 1) + 4
  · let l : LongInterior r := ⟨j.val - 1, show j.val - 1 < r - 1 by omega⟩
    refine ⟨longVertex r l, (wp_long_edge l j (by dsimp [l]; omega)).symm, ?_⟩
    change (wpLong r (j.val - 1)).2 < (wpLong r j.val).2
    dsimp [wpLong]
    omega
  by_cases hv : j.val + 1 = r - 1
  · refine ⟨.inl 1, wp_right j hv, ?_⟩
    change min (r - 1) 4 < (wpLong r j.val).2
    dsimp [wpLong]
    omega
  let l : LongInterior r := ⟨j.val + 1, show j.val + 1 < r - 1 by omega⟩
  refine ⟨longVertex r l, wp_long_edge j l rfl, ?_⟩
  change (wpLong r (j.val + 1)).2 < (wpLong r j.val).2
  dsimp [wpLong]
  omega

private theorem wp_short {r : ℕ} (i : Fin 2) :
    (wpG r).Adj (.inl 0) (shortVertex r i 0) ∧
    (wpG r).Adj (shortVertex r i 0) (shortVertex r i 1) ∧
    (wpG r).Adj (shortVertex r i 1) (.inl 1) := by
  fin_cases i <;> refine ⟨⟨?_, Or.inl ⟨rfl,rfl⟩⟩, ⟨?_, Or.inl ⟨rfl,rfl⟩⟩,
    ⟨?_, Or.inl ⟨rfl,rfl⟩⟩⟩ <;> simp [shortVertex]
  all_goals
    intro h
    have eq := congrArg (fun p : Σ i : Fin 3, Fin (thetaLengths 3 3 r i - 1) => p.2.val) h
    exact Nat.zero_ne_one eq

private theorem wp_fst {r : ℕ} (x : WpV r) :
    x = shortVertex r 0 0 ∨ wpDrop Prod.fst x := by
  obtain ⟨ua,ab,bv⟩ := wp_short (r := r) 0
  obtain ⟨uc,cd,_⟩ := wp_short (r := r) 1
  rcases wp_cases x with rfl | rfl | rfl | rfl | rfl | rfl | ⟨j,rfl⟩
  · exact .inr ⟨_, ua, Nat.zero_lt_one⟩
  · exact .inr ⟨_, bv.symm, Nat.lt_succ_self 1⟩
  · exact .inl rfl
  · exact .inr ⟨_, ab.symm, Nat.zero_lt_one⟩
  · exact .inr ⟨_, uc.symm, Nat.lt_succ_self 1⟩
  · exact .inr ⟨_, cd.symm, Nat.lt_succ_self 2⟩
  · exact .inr (wp_long_fst j)

private theorem wp_snd {r : ℕ} (hr : 2 ≤ r) (first : LongInterior r)
    (hf : first.val = 0) (x : WpV r) :
    x = longVertex r first ∨ wpDrop Prod.snd x := by
  obtain ⟨ua,ab,bv⟩ := wp_short (r := r) 0
  obtain ⟨uc,cd,dv⟩ := wp_short (r := r) 1
  rcases wp_cases x with rfl | rfl | rfl | rfl | rfl | rfl | ⟨j,rfl⟩
  · refine .inr ⟨_, wp_left first hf, ?_⟩
    change (wpLong r first.val).2 < 1
    simp [wpLong, hf]
  · by_cases h : r ≤ 4
    · let j : LongInterior r := ⟨r - 2, show r - 2 < r - 1 by omega⟩
      refine .inr ⟨_, (wp_right j (by dsimp [j]; omega)).symm, ?_⟩
      change (wpLong r (r - 2)).2 < min (r - 1) 4
      dsimp [wpLong]
      omega
    refine .inr ⟨_, bv.symm, ?_⟩
    change min r 3 < min (r - 1) 4
    omega
  · exact .inr ⟨_, ua.symm, Nat.lt_succ_self 1⟩
  · by_cases h : r = 2
    · refine .inr ⟨_, bv, ?_⟩
      change min (r - 1) 4 < min r 3
      omega
    refine .inr ⟨_, ab.symm, ?_⟩
    change 2 < min r 3
    omega
  · exact .inr ⟨_, uc.symm, Nat.lt_succ_self 1⟩
  · by_cases h : r = 2
    · refine .inr ⟨_, dv, ?_⟩
      change min (r - 1) 4 < min r 3
      omega
    refine .inr ⟨_, cd.symm, ?_⟩
    change 2 < min r 3
    omega
  · exact wp_long_snd first j hf

private theorem wp_profile {r : ℕ} (hr : 2 ≤ r) (first : LongInterior r)
    (hf : first.val = 0) : distanceProfile r first = wpLabel r := by
  funext x
  apply Prod.ext
  · exact wp_distance (wpG r) (shortVertex r 0 0) (fun y => (wpLabel r y).1) rfl
      (fun a b e => (wp_edge hr a b e).1) wp_fst x
  · refine wp_distance (wpG r) (longVertex r first) (fun y => (wpLabel r y).2) ?_
      (fun a b e => (wp_edge hr a b e).2.1) (wp_snd hr first hf) x
    change (wpLong r first.val).2 = 0
    simp [wpLong, hf]

private def wpNamed {r : ℕ} (x : WpV r) : Prop :=
  x = .inl 0 ∨ x = .inl 1 ∨
  x = shortVertex r 0 0 ∨ x = shortVertex r 0 1 ∨
  x = shortVertex r 1 0 ∨ x = shortVertex r 1 1

private theorem wp_split {r : ℕ} (x : WpV r) :
    wpNamed x ∨ ∃ j, x = longVertex r j := by
  simpa only [wpNamed, or_assoc] using wp_cases x

private theorem wp_named_inj {r : ℕ} (hr : r = 2 ∨ r = 4 ∨ 6 ≤ r)
    {x y : WpV r} (hx : wpNamed x) (hy : wpNamed y)
    (h : wpLabel r x = wpLabel r y) : x = y := by
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | rfl | simp [wpLabel, shortVertex] at h
  all_goals omega

-- The two coordinates switch to the route through v at different indices.
private theorem wp_long_inj {r : ℕ} (i j : LongInterior r)
    (h : wpLabel r (longVertex r i) = wpLabel r (longVertex r j)) : i = j := by
  have hi : i.val < r - 1 := i.isLt
  have hj : j.val < r - 1 := j.isLt
  change wpLong r i.val = wpLong r j.val at h
  simp only [wpLong, Prod.mk.injEq] at h
  apply Fin.ext
  omega

private theorem wp_separate {r : ℕ} (hr : r = 2 ∨ r = 4 ∨ 6 ≤ r)
    {x : WpV r} (hx : wpNamed x) (j : LongInterior r) :
    wpLabel r x ≠ wpLabel r (longVertex r j) := by
  have hj : j.val < r - 1 := j.isLt
  intro h
  change wpLabel r x = wpLong r j.val at h
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [wpLabel, shortVertex, wpLong] at h <;> omega

private theorem wp_inj {r : ℕ} (hr : r = 2 ∨ r = 4 ∨ 6 ≤ r) :
    Function.Injective (wpLabel r) := by
  intro x y h
  rcases wp_split x with hx | ⟨i,rfl⟩ <;> rcases wp_split y with hy | ⟨j,rfl⟩
  · exact wp_named_inj hr hx hy h
  · exact (wp_separate hr hx j h).elim
  · exact (wp_separate hr hy i h.symm).elim
  · exact congrArg (longVertex r) (wp_long_inj i j h)

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    let first : LongInterior r := ⟨0, show 0 < r - 1 by omega⟩
    refine ⟨first, rfl, ?_⟩
    dsimp only
    rw [wp_profile (r := r) (by omega) first rfl]
    refine ⟨wp_inj (.inr (.inr hr)), rfl, ?_, rfl, ?_, rfl, ?_, ?_⟩
    · change (2, min (r - 1) 4) = (2, 4)
      rw [min_eq_right (by omega : 4 ≤ r - 1)]
    · change (1, min r 3) = (1, 3)
      rw [min_eq_right (by omega : 3 ≤ r)]
    · change (3, min r 3) = (3, 3)
      rw [min_eq_right (by omega : 3 ≤ r)]
    · intro j
      change wpLong r j.val = _
      rfl
  · dsimp only
    rw [wp_profile (r := 2) (by decide) (0 : Fin 1) rfl]
    exact ⟨wp_inj (.inl rfl), rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · dsimp only
    rw [wp_profile (r := 4) (by decide) (0 : Fin 3) rfl]
    exact ⟨wp_inj (.inr (.inl rfl)), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
