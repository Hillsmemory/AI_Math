import Mathlib

/-
图片题目转录：
在正方形 ABCD 中，M、N 分别是 BC、CD 的中点。
若向量 AC = λ·AM + μ·BN，则 λ + μ 的值为 8/5。

证明时取 A(0,0), B(1,0), C(1,1), D(0,1)。
于是 M(1,1/2), N(1/2,1)，
AC=(1,1), AM=(1,1/2), BN=N-B=(-1/2,1)。
题设化为
(1,1) = λ·(1,1/2) + μ·(-1/2,1)。
比较两个分量即可解出 λ, μ，并得到 λ+μ=8/5。
-/
theorem lambda_add_mu_eq_eight_fifths (lam mu : ℝ)
    (h : ((1 : ℝ), (1 : ℝ)) =
      lam • ((1 : ℝ), (1 / 2 : ℝ)) + mu • ((-1 / 2 : ℝ), (1 : ℝ))) :
    lam + mu = 8 / 5 := by
  -- 分别取向量等式的第一个、第二个分量
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  -- 化简坐标表示，得到两个线性方程
  simp at h1 h2
  -- 联立求解：lam + mu = 8/5
  nlinarith