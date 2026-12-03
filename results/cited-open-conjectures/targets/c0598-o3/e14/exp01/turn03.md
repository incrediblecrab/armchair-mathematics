REPORT:
**Both pinned cores survive the proposed game tree, but neither witness is a counterexample.** In each graph the robber can choose a single \(z\) before seeing which of the four cop moves occurs, then answer every legal joint move of the other two cops when the cop on \(5\) moves to \(z\). Both graphs are connected, have zero induced \(P_6\), and have cop number exactly **2**.

To rebuild the witnesses, start with \(0–1–2–3–4–5–0\). Append one vertex per mask, joining it to each earlier vertex \(i\) whose bit \(i\) is set. The four replies are listed in the cop-move order \((1,2,5),(0,2,5),(1,3,5),(0,3,5)\).

| Core | Masks in order | \(z\) | Four replies | Legal guard-move pairs answered, by branch |
|---|---|---:|---|---|
| Empty | `42,64,164,146,137,0,552,6985,14165,8969` | 12 | `13,9,14,9` | 25/25, 35/35, 40/40, 56/56 |
| Even | `42,85,242,489,0,2009,2770,4096,128` | 9 | `11,12,7,12` | 24/24, 24/24, 36/36, 36/36 |

The four-way test alone first succeeds on connected extensions of orders 13 and 12, respectively. Requiring all \(5\to z\) follow-ups raises the exact minimum orders to **16 and 15**. Unrestricted three-cop retrograde state counts were \(3497\to269\to0\) and \(2781\to489\to0\): no opening retained a robber. One-cop evasion survived every opening (16/16 and 15/15); two-cop evasion survived none (0/136 and 0/120).

**The same omitted move defeats both witnesses.** Immediately after the robber chooses \(z\), the cops can move from \((1,2,4)\) to \((0,1,3)\) instead of sending a cop to \(5\). In both graphs, \(N[z]\subseteq N[0]\cup N[1]\cup N[3]\), so even passing leaves the robber in capture range. The proposed tree therefore cannot exclude either core, and the computation does not refute the conjecture.
