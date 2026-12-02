{
  "action": "deepen",
  "reason": "Test iterated matroid cones with optional apex deletion. Unlike a hyperplane replacement, deleting an apex before the next lift changes flats at several ranks, and a single flag can meet several of those changes. The extension counts remain exact even when the ground set is too large to enumerate.",
  "hypothesis": {
    "idea": "Start with the reduced incidence columns of K_{3,3}. At each step over F_q, replace every column v by all (v,a) for a in F_q, and independently retain or omit the apex (0,1). Use nested fields so each step preserves the previous representation.",
    "why": "The position of a deletion controls which later flats it affects; the field size controls how many extensions those flats have. Moving a field-size jump across a deletion tests this interaction without changing the rank or seed.",
    "compute": "For each old flat F of rank k, the new flats are graphs H_F of linear functionals on span(F), of rank k, and one vertical flat V_F of rank k+1. V_empty exists only if the apex is retained. For each old inclusion F⊆G of rank difference d, a fixed H_F has q^d horizontal extensions over G and one vertical extension if present; a V_F has only the vertical extension. Multiply these counts by the old type multiplicities and apply the logged recurrence. Sweep all apex choices in ranks 9–13, first at fixed q=2,3, then varying the jump positions in the field tower F_2⊂F_4⊂F_16. Screen on the gamma polynomial; certify any failure on H* itself by recomputing from the reduced characteristic kernel and giving square-free factors with exact Sturm counts."
  }
}
