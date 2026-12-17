import CnLaw.Generated.Social.LaborContractLaw
import CnLaw.Semantics.Social.LaborContract.LaborDispatchFine
import CnLaw.Kernel.LegalModel.Attributes

/-!
# 第 92 条第 1 款罚款断崖的修法补丁模型

《劳动合同法》2012 年修正本第 92 条第 1 款：未经许可擅自经营劳务派遣业务的，
「没收违法所得，并处违法所得一倍以上五倍以下的罚款；没有违法所得的，可以处五万元以下的罚款」。
原模型 `LaborDispatchFine.ceiling_lower_iff` 已证：违法所得 `g ∈ (0, 100 万分)`（即 `(0 元, 1 万元)`）
全区间内，倍比档罚款上限 `5·g` 严格低于无违法所得档的 5 万元上限——
违法所得 1 分时罚款上限仅 5 分，由 0 变为 1 分即发生上限断崖。

本模块按同一罚则结构在现行法中的成熟立法例建模候选补丁：
「没有违法所得或者违法所得不足一万元的，可以处五万元以下的罚款；
违法所得一万元以上的，并处违法所得一倍以上五倍以下的罚款」
（对照《商业银行法》第 73、74、76、79、83 条、《银行业监督管理法》第 44、45 条、
《保险法》第 158–160、173 条、《证券投资基金法》第 119 条等的「不足 X 万元」桥接结构；
阈值取 1 万元＝5 万元上限 ÷ 5 倍，恰好使两档在临界点衔接）。
补丁仅调整罚款上限的档间衔接，不改动没收违法所得与裁量构造。

金额单位一律为分。本模块只证明补丁的算术性质，不重复原模型的原文绑定。
-/

namespace CnLaw.Semantics.LaborDispatchFinePatched

open CnLaw.Generated.LaborContractLaw
open CnLaw.Semantics.LaborDispatchFine

/-- 补丁临界点：违法所得不足 1 万元（100 万分）适用定额档；
达到 1 万元起适用倍比档。 -/
@[legal_auxiliary "候选修法补丁的临界点常量（1 万元 = 100 万分），系算术参数，不新增法源绑定"]
def patchedThresholdFen : Nat := 1_000_000

/-- 补丁后的罚则表：
`gain < 100 万分` 适用定额档（可处 5 万元以下罚款）；
否则适用倍比档（并处违法所得一倍以上五倍以下罚款）。 -/
@[legal_auxiliary "候选修法补丁的罚则表，与原 LaborDispatchFine 模型同法源，仅作算术对照"]
def schedulePatched (gainFen : Nat) : Terms :=
  if gainFen < patchedThresholdFen then .discretionary 5_000_000
  else .fineAndConfiscation gainFen (5 * gainFen) gainFen

/-- 补丁与原条文的差集边界：在 `(0, 100 万分)` 上行为不同，其余一致。 -/
@[legal_auxiliary "补丁与原条文差集边界的算术刻画"]
theorem patched_differs_exactly_on_small_gain (g : Nat) :
    schedulePatched g ≠ schedule g ↔ 0 < g ∧ g < patchedThresholdFen := by
  unfold schedulePatched
  by_cases hg0 : g = 0
  · subst g
    unfold schedule
    simp [patchedThresholdFen]
  by_cases hlt : g < patchedThresholdFen
  · have hpos : 0 < g := by omega
    constructor
    · intro _
      exact ⟨hpos, hlt⟩
    · intro _
      simp [schedule, hg0, hlt]
  · have hle : patchedThresholdFen ≤ g := Nat.le_of_not_gt hlt
    constructor
    · intro hneq
      have heq : schedulePatched g = schedule g := by
        simp [schedulePatched, schedule, hg0, hlt]
      exact False.elim (hneq heq)
    · intro hgt
      exact False.elim (hlt hgt.2)

/-- 全称下限保持：补丁后任意违法所得的罚款上限都不低于无违法所得档的 5 万元上限。 -/
@[legal_auxiliary "补丁下限保持的算术性质"]
theorem patched_ceiling_floor (g : Nat) :
    5_000_000 ≤ (schedulePatched g).ceiling := by
  unfold schedulePatched Terms.ceiling
  by_cases h : g < patchedThresholdFen
  · simp [h]
  · simp [h]
    unfold patchedThresholdFen at *
    omega

/-- 断崖消除：补丁后不存在任何违法所得使罚款上限低于无违法所得（`g = 0`）时的上限。 -/
@[legal_auxiliary "补丁消除断崖的算术性质"]
theorem patched_eliminates_cliff (g : Nat) :
    ¬ (schedulePatched g).ceiling < (schedulePatched 0).ceiling := by
  have h0 : (schedulePatched 0).ceiling = 5_000_000 := by
    unfold schedulePatched Terms.ceiling
    simp [patchedThresholdFen]
  rw [h0]
  exact Nat.not_lt_of_ge (patched_ceiling_floor g)

/-- 原条文倒挂区间在补丁下全部恢复至 5 万元上限：原模型证得
`(schedule g).ceiling < (schedule 0).ceiling ↔ 0 < g ∧ g < 100 万`，
补丁恰在该区间把上限恢复为 5 万元。 -/
@[legal_auxiliary "补丁恢复原倒挂区间的算术性质"]
theorem patched_restores_inverted_interval (g : Nat)
    (hInv : (schedule g).ceiling < (schedule 0).ceiling) :
    (schedulePatched g).ceiling = 5_000_000 := by
  have hg : 0 < g ∧ g < 1_000_000 :=
    (LaborDispatchFine.ceiling_lower_iff g).mp hInv
  unfold schedulePatched Terms.ceiling
  have hgl : g < patchedThresholdFen := by
    unfold patchedThresholdFen
    exact hg.2
  simp [hgl]

/-- 补丁后罚款上限对违法所得单调不减：违法所得越高，罚款上限不降低。 -/
@[legal_auxiliary "补丁罚款上限单调性的算术性质"]
theorem patched_ceiling_monotone {g₁ g₂ : Nat} (h : g₁ ≤ g₂) :
    (schedulePatched g₁).ceiling ≤ (schedulePatched g₂).ceiling := by
  unfold schedulePatched Terms.ceiling
  by_cases h1 : g₁ < patchedThresholdFen <;> by_cases h2 : g₂ < patchedThresholdFen
  · simp [h1, h2]
  · simp [h1, h2]
    unfold patchedThresholdFen at *
    omega
  · unfold patchedThresholdFen at *
    omega
  · simp [h1, h2]
    unfold patchedThresholdFen at *
    omega

/-- 临界点衔接：恰好不足 1 万元（999,999 分）与恰好达到 1 万元（1,000,000 分）
的罚款上限同为 5 万元，两档无缝相接。 -/
@[legal_auxiliary "补丁临界点无缝衔接的算术性质"]
theorem patched_continuity_at_threshold :
    (schedulePatched (patchedThresholdFen - 1)).ceiling = 5_000_000 ∧
    (schedulePatched patchedThresholdFen).ceiling = 5_000_000 := by
  constructor
  · unfold schedulePatched Terms.ceiling
    have h1 : patchedThresholdFen - 1 < patchedThresholdFen := by
      unfold patchedThresholdFen
      omega
    simp [h1]
  · unfold schedulePatched Terms.ceiling
    have h2 : ¬ patchedThresholdFen < patchedThresholdFen := Nat.lt_irrefl _
    simp [h2]
    unfold patchedThresholdFen
    omega

/-- 对照算例：违法所得 1 分时，原条文罚款上限 5 分，补丁后恢复为 5 万元；
违法所得恰为 1 万元时两档相同；违法所得 2 万元时补丁与原条文同为倍比档。 -/
@[legal_auxiliary "补丁对照算例的算术核验"]
theorem patched_acceptance :
    (schedule 1).ceiling = 5 ∧
    (schedulePatched 1).ceiling = 5_000_000 ∧
    (schedulePatched (patchedThresholdFen - 1)).ceiling = 5_000_000 ∧
    (schedulePatched patchedThresholdFen).ceiling = 5_000_000 ∧
    (schedulePatched (2 * patchedThresholdFen)).ceiling = 10_000_000 := by
  constructor
  · unfold schedule Terms.ceiling
    decide
  constructor
  · unfold schedulePatched Terms.ceiling
    have h1 : 1 < patchedThresholdFen := by unfold patchedThresholdFen; omega
    simp [h1]
  constructor
  · unfold schedulePatched Terms.ceiling
    have h1 : patchedThresholdFen - 1 < patchedThresholdFen := by
      unfold patchedThresholdFen
      omega
    simp [h1]
  constructor
  · unfold schedulePatched Terms.ceiling
    have h2 : ¬ patchedThresholdFen < patchedThresholdFen := Nat.lt_irrefl _
    simp [h2]
    unfold patchedThresholdFen
    omega
  · unfold schedulePatched Terms.ceiling
    have h3 : ¬ 2 * patchedThresholdFen < patchedThresholdFen := by omega
    simp [h3]
    unfold patchedThresholdFen
    omega

end CnLaw.Semantics.LaborDispatchFinePatched
