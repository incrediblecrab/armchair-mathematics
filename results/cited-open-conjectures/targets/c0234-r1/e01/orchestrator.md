{
  "action": "extremes",
  "reason": "Start with the smallest field, q=4, and prioritize even k. The target lengths satisfy g_{2s-1}=g_{2s}, but dimension 2s imposes one more closure equation. It is also cheap to test: every backtrackless walk has only three choices per step after the first.",
  "hypothesis": {
    "idea": "For some even k over F_4, the extra coordinate prevents every length-(k+4) circuit from closing, although such circuits exist in dimension k-1.",
    "why": "Equation (1) gives a unique neighbor for each choice of its zeroth coordinate. Truncation therefore preserves backtracklessness, so any target circuit upstairs must project to a target circuit downstairs.",
    "compute": "Use F_4=F_2[t]/(t^2+t+1) and scan even k from 2 through 20. First justify reduction to the zero left root by a transitivity proof or applicable theorem. From that root enumerate all backtrackless paths of length (k+4)/2 using (1), grouping by exact endpoint. A pair forms a target circuit exactly when its first edges differ and its last edges differ. Record the exact compatible-pair count for each k. For the first zero, retain reproducible enumeration code and counts, and independently check the obstruction by lifting the dimension-(k-1) target circuits through the last equation."
  }
}
