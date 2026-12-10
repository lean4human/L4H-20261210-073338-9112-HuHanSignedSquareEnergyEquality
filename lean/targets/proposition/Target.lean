import Mathlib

open scoped BigOperators Classical Matrix

noncomputable def huHanSignedAdj {n : ℕ} (G : SimpleGraph (Fin n))
    (σ : Sym2 (Fin n) → Bool) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if G.Adj i j then (if σ s(i,j) then 1 else -1) else 0

theorem huHanSignedAdj_isHermitian {n : ℕ} (G : SimpleGraph (Fin n))
    (σ : Sym2 (Fin n) → Bool) : (huHanSignedAdj G σ).IsHermitian := by
  change (huHanSignedAdj G σ)ᴴ = huHanSignedAdj G σ
  ext i j
  have hSwap : s(j,i) = s(i,j) := by rw [Sym2.eq_swap (a := j)]
  by_cases hij : G.Adj i j
  · cases hs : σ s(i,j) <;>
      simp [Matrix.conjTranspose_apply, huHanSignedAdj, hij, hij.symm, hSwap, hs]
  · have hji : ¬ G.Adj j i := fun h => hij h.symm
    simp [Matrix.conjTranspose_apply, huHanSignedAdj, hij, hji]

/-- Sum the squares of positive adjacency eigenvalues with multiplicity. -/
noncomputable def huHanPositiveSquareEnergy {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) : ℝ :=
  ∑ i : Fin n, if 0 < hA.eigenvalues i then (hA.eigenvalues i) ^ 2 else 0

def huHanBalanced {n : ℕ} (G : SimpleGraph (Fin n)) (σ : Sym2 (Fin n) → Bool) : Prop :=
  ∃ θ : Fin n → ℝ, (∀ i, θ i = 1 ∨ θ i = -1) ∧
    ∀ i j, G.Adj i j → huHanSignedAdj G σ i j = θ i * θ j

def huHanAntibalanced {n : ℕ} (G : SimpleGraph (Fin n)) (σ : Sym2 (Fin n) → Bool) : Prop :=
  ∃ θ : Fin n → ℝ, (∀ i, θ i = 1 ∨ θ i = -1) ∧
    ∀ i j, G.Adj i j → huHanSignedAdj G σ i j = -(θ i * θ j)

/-- The two equality classifications in Hu–Han Problem 6.1. -/
def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (σ : Sym2 (Fin n) → Bool),
    G.Connected →
      let sPlus := huHanPositiveSquareEnergy (huHanSignedAdj_isHermitian G σ)
      (sPlus = 2 * (G.edgeFinset.card : ℝ) - (n : ℝ) + 1 ↔
        G.IsTree ∨ (G = ⊤ ∧ huHanBalanced G σ)) ∧
      (sPlus = (n : ℝ) - 1 ↔ G.IsTree ∨ (G = ⊤ ∧ huHanAntibalanced G σ))
