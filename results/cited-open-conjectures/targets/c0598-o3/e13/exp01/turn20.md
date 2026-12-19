REPORT:

**No counterexample to Conjecture 1.1 was found. The fixed-guard hypothesis fails on both core branches:** from the designated state \((1,2,3;5)\), the robber can evade indefinitely while guards 1 and 2 stay fixed, even though **two unrestricted cops suffice** on both graphs.

Two 16-vertex witnesses exhibit the move order explicitly. Start with the cycle \(0–1–2–3–4–5–0\). For each mask below, append one vertex adjacent to earlier vertex \(i\) exactly when bit \(i\) is set. Both resulting graphs are connected and have **zero induced \(P_6\)**.

| Core | Append masks, in order | Edges | Guarded state counts to fixed point | Unrestricted three-cop state counts |
|---|---|---:|---|---|
| Empty | `42,64,164,146,137,0,369,4433,8561,31593` | 45 | 60 → 51 → 42 | 3,370 → 243 → 0 |
| Even | `42,85,242,489,0,881,2897,4977,15097,16377` | 65 | 56 → 44 → 40 | 1,915 → 194 → 0 |

In the **empty** graph, after \(3\to4\) the robber’s unique surviving reply is **15**. From 15, against cop destinations \(z=(5,12,13,14)\) in \(L\), the respective unique surviving replies are \((13,14,5,12)\). In the **even** graph, the fixed first reply is **9**; against \(z=(5,11,12,13)\), the replies are \((12,13,5,11)\). Thus the robber chooses the **same first reply before seeing \(z\)**. In each case the second reply is the vertex opposite \(z\) on the induced square \(L\).

These are indefinite-evasion certificates, not two-turn simulations. Starting with \(W_c=K\setminus N[c]\), I iterated \(W_c\gets W_c\cap\bigcap_{d\in N[c]}N[W_d]\) synchronously to stability, allowing the mobile cop every legal move. Both fixed points retain \(5\in W_3\). With unrestricted play, one cop left a surviving robber for all 16 openings on each graph; two cops left none of 136 openings.

The minimum orders for **guarded survival alone**, without requiring \(L\) to be a square, were **14** (empty) and **13** (even). Every admissible fresh first-reply trace was individually realizable: **15/15** empty and **14/14** even, plus the even core’s existing reply 9. Larger single graphs realized 11 empty or 12 even fresh traces simultaneously, still with cop number two. The even count is optimal; the certified empty range is **11–14**, not an exact maximum.

The small-order exclusions are therefore only order bounds. Neither branch can be eliminated by this fixed-guard strategy alone, and neither witness refutes the conjecture.
