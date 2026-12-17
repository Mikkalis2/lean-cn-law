## Drafting Patch for the Fine Cliff in Unlicensed Labor Dispatch

Article 92(1) of the [Labor Contract Law](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_0abfdd261c03417b949df19d869add8d.html) (2012 amendment effective July 1, 2013) splits penalties by whether there are unlawful gains: with no gains, a fine of up to CNY 50,000 may be imposed; with gains, an additional fine of one to five times the gains is imposed. [`LaborDispatchFine`](../../../../CnLaw/Semantics/Social/LaborContract/LaborDispatchFine.lean) proves that this split inverts the fine ceiling on the whole interval `g ∈ (0, CNY 10,000)` (`ceiling_lower_iff`: for `0 < g < 1,000,000` fen, the ceiling `5g < 5,000,000` fen).

This module, [`LaborDispatchFinePatched`](../../../../CnLaw/Semantics/Social/LaborContract/LaborDispatchFinePatched.lean), proposes a candidate patch following the mature statutory pattern already in force (cf. Commercial Bank Law arts. 73, 74, 76, 79, 83; Banking Supervision Law arts. 44, 45; Insurance Law arts. 158–160, 173; Securities Investment Fund Law art. 119, which use the "no gains or gains below X" bridging structure):

> Where there are no unlawful gains or the unlawful gains are below CNY 10,000, a fine of up to CNY 50,000 may be imposed; where the unlawful gains are CNY 10,000 or more, an additional fine of one to five times the unlawful gains is imposed.

The threshold CNY 10,000 = CNY 50,000 ÷ 5 joins the two bands exactly. The patch leaves confiscation and discretion untouched. Amounts are in fen.

| Theorem | Claim |
|---|---|
| `patched_differs_exactly_on_small_gain` | Patch differs from the statute only on `(0, 1,000,000)` fen |
| `patched_ceiling_floor` | Under the patch, no fine ceiling falls below CNY 50,000 |
| `patched_eliminates_cliff` | No gains make the ceiling lower than the zero-gain band |
| `patched_restores_inverted_interval` | The whole inverted interval is restored to the CNY 50,000 ceiling |
| `patched_ceiling_monotone` | The fine ceiling is monotone non-decreasing in gains |
| `patched_continuity_at_threshold` | Ceilings at 999,999 and 1,000,000 fen are both CNY 50,000 |
| `patched_acceptance` | One fen of gains: original ceiling 5 fen, patched CNY 50,000; CNY 20,000 of gains: ceiling CNY 100,000 |

The legislative classification of the candidate patch (legislative defect / interpretive gap / constructive leave) and whether to adopt it remain for legal review ([issue #446, item 8](https://github.com/lean-cn-law/lean-cn-law/issues/446)).
