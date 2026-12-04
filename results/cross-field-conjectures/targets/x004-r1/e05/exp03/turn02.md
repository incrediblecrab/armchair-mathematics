REPORT:

**No counterexample was found.** For \(m=12\), the exact search covered 256 relative truthful orders sampled with seed 316, all nine \((k_1,k_2)\in\{3,6,9\}^2\), and every real \(t_1,t_2>-1\) in the stated utility family. Across 317,025 feasible execution prefixes, none repeated a full bid vector on its own path. The longest execution took 32 swaps. Every execution in these 2,304 sampled cases therefore reaches an adjacent-swap PNE.

**Exact ties mattered:** 109 prefix extensions forced a previously non-singleton parameter interval to a point, across 23 cases and seven distinct truthful orders. The shortest example has agent 1’s truth equal to the identity, agent 2’s truth \((7,3,5,6,1,12,9,4,10,8,2,11)\), and \((k_1,k_2)=(9,3)\). At \((t_1,t_2)=(2,0)\), replay gives:

| Step | Mover | Chosen cut | Stay → best payoff | All maximizing cuts |
|---:|---:|---:|---:|---|
| 1 | 1 | 2 | 51 → 54 | 2, 8 |
| 2 | 2 | 1 | 39 → 41 | 1 |
| 3 | 1 | 8 | 51 → 54 | 1, 8 |

At step 1, agent 1 chooses \(\{1,2,3,4,8,10\}\) over \(\{1,2,4,6,8,9\}\), requiring \(44+5t_1\ge 42+6t_1\), or \(t_1\le2\). At step 3 she chooses the second bundle over the first, requiring \(t_1\ge2\). Thus **the prefix is legal only at \(t_1=2\)**: testing either side misses it. But no full report repeats, on this prefix or any feasible continuation. The proposed tie mechanism produces otherwise-missed executions, not a cycle in this sample. That supports Conjecture 3.15 without settling it.
