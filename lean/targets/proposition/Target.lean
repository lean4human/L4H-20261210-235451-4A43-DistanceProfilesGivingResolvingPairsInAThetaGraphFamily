import Mathlib

-- note.tex, Sections 1 and 4. Two terminals and the interior vertices of three paths.
abbrev ThetaVertex (lengths : Fin 3 → ℕ) :=
  Fin 2 ⊕ (Σ i : Fin 3, Fin (lengths i - 1))

-- note.tex, Section 4. Adjacency consists precisely of the edges along the three paths.
def thetaGraph (lengths : Fin 3 → ℕ) : SimpleGraph (ThetaVertex lengths) :=
  SimpleGraph.fromRel fun x y =>
    match x, y with
    | .inl u, .inl v => u = 0 ∧ v = 1 ∧ ∃ i, lengths i = 1
    | .inl u, .inr ⟨_, j⟩ => u = 0 ∧ j.val = 0
    | .inr ⟨i, j⟩, .inl v => v = 1 ∧ j.val + 1 = lengths i - 1
    | .inr ⟨i, j⟩, .inr ⟨i', j'⟩ => i = i' ∧ j.val + 1 = j'.val

-- note.tex, Section 4. The three path lengths in order.
abbrev thetaLengths (a b c : ℕ) : Fin 3 → ℕ :=
  ![a, b, c]

-- note.tex, Section 2. J indexes y_{j} with j = J.val + 1.
abbrev LongInterior (r : ℕ) :=
  Fin (thetaLengths 3 3 r 2 - 1)

-- note.tex, Section 2. The entries a,b and c,d are the interiors of the short paths.
abbrev shortVertex (r : ℕ) (i j : Fin 2) : ThetaVertex (thetaLengths 3 3 r) :=
  if i = 0 then .inr ⟨0, j⟩ else .inr ⟨1, j⟩

-- note.tex, Section 2. Interior vertices of the long path in order from u.
abbrev longVertex (r : ℕ) (j : LongInterior r) : ThetaVertex (thetaLengths 3 3 r) :=
  .inr ⟨2, j⟩

-- note.tex, Section 2. The two distances to a and y_1.
noncomputable def distanceProfile (r : ℕ) (first : LongInterior r)
    (x : ThetaVertex (thetaLengths 3 3 r)) : ℕ × ℕ :=
  let G := thetaGraph (thetaLengths 3 3 r)
  (G.dist x (shortVertex r 0 0), G.dist x (longVertex r first))

def wishpool_target_prop : Prop :=
  (∀ r : ℕ, 6 ≤ r →
    ∃ first : LongInterior r, first.val = 0 ∧
      let profile := distanceProfile r first
      Function.Injective profile ∧
      profile (.inl 0) = (1, 1) ∧ profile (.inl 1) = (2, 4) ∧
      profile (shortVertex r 0 0) = (0, 2) ∧ profile (shortVertex r 0 1) = (1, 3) ∧
      profile (shortVertex r 1 0) = (2, 2) ∧ profile (shortVertex r 1 1) = (3, 3) ∧
      ∀ j : LongInterior r,
        let k := j.val + 1
        profile (longVertex r j) = (min (k + 1) (r - k + 2), min (k - 1) (r - k + 4))) ∧
  (let profile := distanceProfile 2 (0 : Fin 1)
   Function.Injective profile ∧
   profile (.inl 0) = (1, 1) ∧ profile (.inl 1) = (2, 1) ∧
   profile (shortVertex 2 0 0) = (0, 2) ∧ profile (shortVertex 2 0 1) = (1, 2) ∧
   profile (shortVertex 2 1 0) = (2, 2) ∧ profile (shortVertex 2 1 1) = (3, 2) ∧
   profile (longVertex 2 (0 : Fin 1)) = (2, 0)) ∧
  (let profile := distanceProfile 4 (0 : Fin 3)
   Function.Injective profile ∧
   profile (.inl 0) = (1, 1) ∧ profile (.inl 1) = (2, 3) ∧
   profile (shortVertex 4 0 0) = (0, 2) ∧ profile (shortVertex 4 0 1) = (1, 3) ∧
   profile (shortVertex 4 1 0) = (2, 2) ∧ profile (shortVertex 4 1 1) = (3, 3) ∧
   profile (longVertex 4 (0 : Fin 3)) = (2, 0) ∧
   profile (longVertex 4 (1 : Fin 3)) = (3, 1) ∧
   profile (longVertex 4 (2 : Fin 3)) = (3, 2))
