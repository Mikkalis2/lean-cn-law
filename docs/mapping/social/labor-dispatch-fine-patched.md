## 劳务派遣非法经营罚款断崖的修法补丁

[《劳动合同法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_0abfdd261c03417b949df19d869add8d.html)（2012 年修正，修正决定自 2013 年 7 月 1 日起施行）第 92 条第 1 款以「有无违法所得」分档：无违法所得可处 5 万元以下罚款，有违法所得并处违法所得一倍以上五倍以下罚款。[`LaborDispatchFine`](../../../CnLaw/Semantics/Social/LaborContract/LaborDispatchFine.lean) 已证该分档在违法所得 `g ∈ (0, 1 万元)` 全区间发生罚款上限倒挂（`ceiling_lower_iff`：`0 < g < 1,000,000` 分时上限 `5g < 5,000,000` 分）。

本模块 [`LaborDispatchFinePatched`](../../../CnLaw/Semantics/Social/LaborContract/LaborDispatchFinePatched.lean) 按现行法中的成熟立法例给出候选补丁（对照《商业银行法》第 73、74、76、79、83 条、《银行业监督管理法》第 44、45 条、《保险法》第 158–160、173 条、《证券投资基金法》第 119 条等的「不足 X 万元」桥接结构）：

> 没有违法所得或者违法所得不足一万元的，可以处五万元以下的罚款；违法所得一万元以上的，并处违法所得一倍以上五倍以下的罚款。

阈值取 1 万元＝5 万元 ÷ 5 倍，恰好衔接。补丁不改动没收违法所得与裁量构造，金额单位一律为分。

| 定理 | 结论 |
|---|---|
| `patched_differs_exactly_on_small_gain` | 补丁与原条文仅在 `(0, 100 万分)` 上不同 |
| `patched_ceiling_floor` | 补丁后任意违法所得罚款上限不低于 5 万元 |
| `patched_eliminates_cliff` | 不存在违法所得使上限低于无违法所得档 |
| `patched_restores_inverted_interval` | 原倒挂区间全部恢复至 5 万元上限 |
| `patched_ceiling_monotone` | 罚款上限对违法所得单调不减 |
| `patched_continuity_at_threshold` | 999,999 分与 1,000,000 分上限同为 5 万元 |
| `patched_acceptance` | 1 分所得：原上限 5 分、补丁后 5 万元；2 万元所得上限 10 万元 |

候选补丁的立法定性（立法技术瑕疵 / 待补解释空白 / 立法有意留白）与是否纳入修法建议，留待法学复核（[议题 #446 第 8 项](https://github.com/lean-cn-law/lean-cn-law/issues/446)）。
