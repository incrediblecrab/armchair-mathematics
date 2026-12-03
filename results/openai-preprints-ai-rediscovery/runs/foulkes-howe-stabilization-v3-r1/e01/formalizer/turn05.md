REPORT:
**P holds with witness `k = 6`.** The turn 4 proof of `theorem answer_P : P.{u}` compiled against Mathlib with exit code 0 and no `sorry`. The axiom audit for `Problem.check_answer_P` returned exactly `[propext, Classical.choice, Quot.sound]`.

The missing step is proved by `Decode.padded_mem_range`: the decoder sends each product of column polynomials into the canonical map’s range and sends the orbit sum to `a!` times the padded target. Since `a!` is nonzero over `ℂ`, the target itself is in the range. The padded spanning theorem then gives surjectivity on `Fin a → ℂ`, and naturality transfers it to arbitrary `V`. The argument is sound; no gap remains.
