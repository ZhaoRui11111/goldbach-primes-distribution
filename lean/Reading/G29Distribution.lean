import G25Decay
import G26Rows
import G28Recovery

/-!
# 29　加强稿的结论

建议从文末的 `improved_distribution` 反向阅读。

* 第 25 章给出式 (2) 的小弧估计。第 26 章把它和主弧估计合成全长行界。
* 第 27 章的 Fejér 核满足第 28 章的恢复条件。两个步骤只要求带宽足够大。
* 以下的 P 都是带宽 T = (log X)^P 的实指数。先固定 P，最后才令 X 趋于无穷。
-/

set_option autoImplicit false

namespace GoldbachReview
open Real

/-- 全长调制行界。令 D 为小弧求和的对数损失，G = D + 2(A+2)。
平方平均开方后仍有 A+2 次节省，留两次给区间恢复。 -/
theorem full_distribution {θ A b : ℝ}
    (hθ : 0 < θ) (hhalf : θ < 1/2) (hA : 0 < A) (hb : 0 ≤ b) :
    ∃ P₀ : ℝ, 0 < P₀ ∧ ∀ P : ℝ, P₀ ≤ P → FullRowGoal θ A b P := by
  let G := (rowLossExponent b : ℝ) + 2 * (A + 2)
  have hG : 0 < G := by unfold G; positivity
  obtain ⟨Pminor, hminor, minor⟩ := minor_unconditional hG.le hhalf

  -- 主弧截尾要求 P/2 至少为 mainArcExponent b + A + 2。
  let Pmajor := 2 * ((mainArcExponent b : ℝ) + (A + 2))
  have hpos : 0 < Pminor := by linarith
  refine ⟨max Pminor Pmajor, hpos.trans_le (le_max_left ..), ?_⟩
  intro P hP
  obtain ⟨hm, hM⟩ := max_le_iff.mp hP
  have power : (mainArcExponent b : ℝ) + (A + 2) ≤ P / 2 := by
    unfold Pmajor at hM
    linarith only [hM]
  exact row_full_of_minorGoal hθ.le hhalf hb hA.le power (le_refl G) (minor P hm)

/-- 合稿式 (1)。对每个固定 0 < θ < 1/2，保留逐模的余类和双区间选择。
第 4 章的 `distribution_iff` 负责把一个区间还原为两个任意实区间。 -/
theorem improved_distribution : ImprovedGoal := by
  intro θ hθ hhalf
  rw [distribution_iff]
  intro A b hA hb

  obtain ⟨Pfull, _, full⟩ := full_distribution hθ hhalf hA hb
  obtain ⟨Pwindow, _, recover⟩ := recover_outcome (@fejer_window) hθ.le hhalf hA b

  -- 两个阈值使用同一个 P。这样恢复所需的每个频率都落在全长估计的范围内。
  let P := max Pfull Pwindow
  exact recover P (le_max_right ..) (full P (le_max_left ..))

end GoldbachReview
