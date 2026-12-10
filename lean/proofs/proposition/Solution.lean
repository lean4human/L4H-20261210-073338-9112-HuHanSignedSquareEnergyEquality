-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.Combinatorics.SignedGraphSpectral.HuHanSquareEnergy

open scoped Classical
open D5.S3.Combinatorics.SignedGraphSpectral

private theorem huHanEnergy_congr {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (h : A = B) :
    huHanPositiveSquareEnergy hA = huHanPositiveSquareEnergy hB := by
  subst B
  rfl

theorem wishpool_solution : wishpool_target_prop := by
  intro n G σ hG
  have hAdj : huHanSignedAdj G σ = MO479815.signedAdj G σ := by
    ext i j
    by_cases hij : G.Adj i j
    · cases hs : σ s(i,j) <;> simp [huHanSignedAdj, MO479815.signedAdj, hij, hs]
    · simp [huHanSignedAdj, MO479815.signedAdj, hij]
  have hEnergy :
      huHanPositiveSquareEnergy (huHanSignedAdj_isHermitian G σ) = HuHanSquareEnergy.sPlus G σ := by
    calc
      _ = huHanPositiveSquareEnergy (MO479815.signed_hermitian G σ) :=
        huHanEnergy_congr _ _ hAdj
      _ = HuHanSquareEnergy.sPlus G σ := by
        unfold huHanPositiveSquareEnergy HuHanSquareEnergy.sPlus
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : 0 < (MO479815.signed_hermitian G σ).eigenvalues i <;> simp [hi]
  simp only [hEnergy]
  simpa only [huHanBalanced, huHanAntibalanced, hAdj, HuHanSquareEnergy.endpoint,
    HuHanSquareEnergy.Balanced, HuHanSquareEnergy.Antibalanced] using
    HuHanSquareEnergy.result G σ hG
