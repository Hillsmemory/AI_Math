import Mathlib

/- 图片内容转录：
由牛顿第二定律，对第 i 个质点有
  m_i • a_i = F_i + ∑_j f_{ij}；
对系统内成对的内力有
  f_{ij} + f_{ji} = 0；
于是内力总矢量和为零，得到
  ∑_i m_i • a_i = ∑_i F_i。
质心加速度定义为
  a_C = (∑_i m_i • a_i) / (∑_i m_i)，
因此质心运动定理为
  ∑_i F_i = (∑_i m_i) • a_C。
图片第二页进一步写出质心位矢、速度、加速度的求导公式：
  r_C = (∑ m_i r_i)/(∑ m_i)，
  v_C = (∑ m_i v_i)/(∑ m_i)，
  a_C = (∑ m_i a_i)/(∑ m_i)。
下面形式化其中的核心结论：质心运动定理。 -/

/-- 辅助引理：若系统内力两两满足“作用力与反作用力之和为零”，
则所有内力的总矢量和为零。 -/
private lemma helper_internal_force_sum_zero
    {n : ℕ}
    (f : Fin n → Fin n → Fin 3 → ℝ)
    (h : ∀ i j, f i j + f j i = 0) :
    (∑ i : Fin n, ∑ j : Fin n, f i j) = 0 := by
  -- 第 1 步：交换求和次序，说明“互换指标后的双重和”等于“原双重和”
  have h_swap :
      (∑ i : Fin n, ∑ j : Fin n, f j i)
        = (∑ i : Fin n, ∑ j : Fin n, f i j) := by
    rw [Finset.sum_comm]

  -- 第 2 步：所有成对内力相加，总和为零
  have h_pair :
      (∑ i : Fin n, ∑ j : Fin n, (f i j + f j i)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    exact h i j

  -- 第 3 步：把 S + S 改写成 S + T（T 为互换指标后的和）
  have hSS :
      (∑ i : Fin n, ∑ j : Fin n, f i j)
        + (∑ i : Fin n, ∑ j : Fin n, f i j)
      = (∑ i : Fin n, ∑ j : Fin n, f i j)
        + (∑ i : Fin n, ∑ j : Fin n, f j i) := by
    rw [h_swap]

  -- 第 4 步：把 S + T 用求和分配律合并为 ∑∑ (f i j + f j i)
  have h_add :
      (∑ i : Fin n, ∑ j : Fin n, f i j)
        + (∑ i : Fin n, ∑ j : Fin n, f j i)
      = ∑ i : Fin n, ∑ j : Fin n, (f i j + f j i) := by
    -- 外层使用求和分配律
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    -- 内层使用求和分配律
    rw [← Finset.sum_add_distrib]

  -- 第 5 步：证明 2 • S = 0
  have h_two_zero :
      (2 : ℝ) • (∑ i : Fin n, ∑ j : Fin n, f i j) = 0 := by
    -- 5.1：把 2 • S 展开成 S + S
    rw [show (2 : ℝ) = 1 + 1 by norm_num]
    rw [add_smul]
    rw [one_smul]
    -- 5.2：把第二个 S 换成互换指标后的和 T
    rw [hSS]
    -- 5.3：合并成 ∑∑ (f i j + f j i)
    rw [h_add]
    -- 5.4：代入成对内力之和为零
    rw [h_pair]

  -- 第 6 步：由 2 • S = 0 且 2 ≠ 0，得到 S = 0
  exact (smul_eq_zero.mp h_two_zero).resolve_left (by norm_num)

/-- 质心运动定理：质点系所受外力的矢量和等于总质量乘以质心加速度。 -/
theorem center_of_mass_theorem
    {n : ℕ}
    (m : Fin n → ℝ)
    (a : Fin n → Fin 3 → ℝ)
    (F : Fin n → Fin 3 → ℝ)
    (f : Fin n → Fin n → Fin 3 → ℝ)
    (hm : (∑ i : Fin n, m i) ≠ 0)
    (hNewton : ∀ i : Fin n,
      m i • a i = F i + ∑ j : Fin n, f i j)
    (hInternal : ∀ i j : Fin n, f i j + f j i = 0)
    (aC : Fin 3 → ℝ)
    (hC : aC =
      ((∑ i : Fin n, m i)⁻¹) • (∑ i : Fin n, m i • a i)) :
    (∑ i : Fin n, F i) = (∑ i : Fin n, m i) • aC := by
  -- 第 1 步：对每个质点的牛顿第二定律求和
  have h_sum_newton :
      (∑ i : Fin n, m i • a i)
        = (∑ i : Fin n, F i)
          + (∑ i : Fin n, ∑ j : Fin n, f i j) := by
    calc
      (∑ i : Fin n, m i • a i)
          = ∑ i : Fin n, (F i + ∑ j : Fin n, f i j) := by
              apply Finset.sum_congr rfl
              intro i _
              exact hNewton i
      _ = (∑ i : Fin n, F i)
            + (∑ i : Fin n, ∑ j : Fin n, f i j) := by
              rw [Finset.sum_add_distrib]

  -- 第 2 步：利用辅助引理，所有内力的总矢量和为零
  have h_internal_zero :
      (∑ i : Fin n, ∑ j : Fin n, f i j) = 0 := by
    exact helper_internal_force_sum_zero f hInternal

  -- 第 3 步：代入内力总和为零，得到 ∑ m_i a_i = ∑ F_i
  have h_sum_ext :
      (∑ i : Fin n, m i • a i) = ∑ i : Fin n, F i := by
    rw [h_sum_newton]
    rw [h_internal_zero]
    simp

  -- 第 4 步：把质心加速度定义化为乘法形式 (∑ m_i) • a_C = ∑ m_i a_i
  have hC_mul :
      (∑ i : Fin n, m i) • aC = ∑ i : Fin n, m i • a i := by
    -- 4.1：用 M、V 缩写总质量与总动量变化率
    let M : ℝ := ∑ i : Fin n, m i
    let V : Fin 3 → ℝ := ∑ i : Fin n, m i • a i
    -- 4.2：M ≠ 0
    have hMne : M ≠ 0 := by
      simpa [M] using hm
    -- 4.3：质心加速度定义改写为 a_C = M⁻¹ • V
    have hC' : aC = M⁻¹ • V := by
      simpa [M, V] using hC
    -- 4.4：计算 M • a_C = V
    have hcalc : M • aC = V := by
      calc
        M • aC = M • (M⁻¹ • V) := by
              rw [hC']
        _ = (M * M⁻¹) • V := by
              rw [smul_smul]
        _ = (1 : ℝ) • V := by
              rw [mul_inv_cancel₀ hMne]
        _ = V := by
              rw [one_smul]
    -- 4.5：还原缩写 M、V
    simpa [M, V] using hcalc

  -- 第 5 步：合并外力总和公式与质心加速度定义
  calc
    (∑ i : Fin n, F i)
        = (∑ i : Fin n, m i • a i) := h_sum_ext.symm
    _ = (∑ i : Fin n, m i) • aC := hC_mul.symm

-- 方法总结：牛顿第二定律逐项求和 → 内力成对抵消（辅助引理）→ 得到外力总和等于 ∑ m_i a_i → 代入质心加速度定义完成证明。