{
  "action": "deepen",
  "reason": "Three magnitudes in one row is the smallest change that escapes the all-length two-tier certificate for three agents. A threshold search can either extend that certificate or identify words on which to test exact rational utilities.",
  "hypothesis": {
    "idea": "Test three tiers in one row and two in the others first (71 common-sign columns, including zero). If that closes, allow three tiers in every row (127 columns).",
    "why": "Normalize three magnitudes to 1, 1+s, 1+s+t with s,t>0 chosen separately per row. For the three nested threshold projections, one largest eligible item maximizes every projected repair. The exact shortfall is therefore Q1+s·Q2+t·Q3, where Qk=Dk−3Rk. A history with all projected shortfalls nonpositive works for every ratio, but failure to find such a history does not itself refute TPROP1.",
    "compute": "Run the dominance closure with one (D,Q) pair per threshold. An uncovered transition adds a reference; only an empty projected frontier triggers ratio synthesis. For that explicit word, start with positive rational tier gaps and run the exact row-mask partition test. If it returns a fair map, constrain the gaps so that this map has strictly positive shortfall at some agent and prefix, then solve again. Each clause excludes that map, so this finite loop either rules out the word for all ratios or yields rational gaps for which no map survives. In the latter case, scale rows to integers and independently recompute the retained masks and reachable unions to certify absence of the full mask."
  }
}
