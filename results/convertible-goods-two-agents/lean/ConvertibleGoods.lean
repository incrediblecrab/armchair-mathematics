import ConvertibleGoods.Model
import ConvertibleGoods.Core
import ConvertibleGoods.Threshold
import ConvertibleGoods.Prop5
import ConvertibleGoods.Headline
import ConvertibleGoods.SmallAlpha
import ConvertibleGoods.FourConversions
import ConvertibleGoods.FirstInstance
import ConvertibleGoods.Audit

/-!
# Two agents, convertible goods: the exact worst case for α₄ ≤ α < 1/2 (arXiv:2612.18418v1, Section 6)

Root module. `ConvertibleGoods/Model.lean` encodes the two-agent goods model of Luan, Li and Bei (Section 2, Definition 1): `share`, `bundleVal` and `EF`, for any number `m` of goods and any nonnegative valuations.

`ConvertibleGoods/Core.lean` proves the identical-valuation core (`core`): if `0 < α ≤ 1` and `α^3 + α^2 + 3α - 1 ≥ 0`, every finite family of nonnegative values splits evenly with at most two conversions. `ConvertibleGoods/Threshold.lean` lifts it by cut and choose (`two_suffice`), gives the instance `Vt t = (1 - t, 2t, t + t^2)` that needs three conversions for `0 < α < t` (`needs_three`), and proves `threshold` (two conversions always suffice iff the cubic is nonnegative, for `0 < α ≤ 1`), `needs_two` and `bound_eq_three`. `ConvertibleGoods/Prop5.lean` formalizes the paper's Proposition 5 (`k_suffice`, `prop5`, `three_conv`). `ConvertibleGoods/Headline.lean` proves `worst_case_exact`: for `1/5 ≤ α < 1/2` and every `K`, `K` conversions always suffice iff `3 ≤ K ∨ (2 ≤ K ∧ 0 ≤ α^3 + α^2 + 3α - 1)`. `ConvertibleGoods/SmallAlpha.lean` proves `threshold3`: for every `0 < α`, three conversions always suffice iff `α^3 + α^2 + 7α - 1 ≥ 0` (`three_suffice_small`, and `needs_four` for the instance `V4 α`), and `worst_case_small`. `ConvertibleGoods/FourConversions.lean` proves `threshold4`: for every `0 < α`, four conversions always suffice iff `3α^3 - 3α^2 + 17α - 1 ≥ 0` (`four_suffice_small`, and `needs_five` for the instance `V5 α`), and `worst_case4`: for `0 < α < 1/2` with `3α^3 - 3α^2 + 17α - 1 ≥ 0` and every `K`, `K` conversions always suffice iff `4 ≤ K ∨ (3 ≤ K ∧ 0 ≤ α^3 + α^2 + 7α - 1) ∨ (2 ≤ K ∧ 0 ≤ α^3 + α^2 + 3α - 1)`. `ConvertibleGoods/FirstInstance.lean` is the first explicit instance, `(1, 83/100, 107/200)`, superseded by `Vt t`.

`ConvertibleGoods/Audit.lean` fails the build if a main theorem depends on `sorryAx` or on an axiom other than `propext`, `Classical.choice` and `Quot.sound`.
-/
