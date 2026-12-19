{
  "action": "extremes",
  "reason": "Start with q=4 and even k. The smallest allowed field gives only three nonbacktracking continuations per step. Also, k and k−1 have the same target girth when k is even: truncating the last coordinate maps any BC to a BC because distinct neighbors have distinct zeroth coordinates. Thus absence of a target-length BC at k−1 implies absence at k.",
  "hypothesis": {
    "idea": "For q=4, some even k may admit no BC of length k+4. Test k=2,4,6,… in increasing order.",
    "why": "Absence at that single length suffices to refute the conjecture; the actual girth need not be determined. A meet-in-the-middle count gives an exact absence test rather than a random search for cycles.",
    "compute": "Use F4=F2[t]/(t²+t+1) and generate neighbors directly from (1), choosing their zeroth coordinate. Set m=(k+4)/2. From a left root enumerate all m-edge BWs and group them by endpoint. Two walks in one group form a 2m-edge BC exactly when their first neighbors differ and their penultimate vertices differ. Count all such pairs. A positive count rules out this absence hypothesis for that k. For a zero, certify it globally by proving left-vertex transitivity for (1) or repeating the count over representatives of all proven left-vertex orbits. Retain the exact counts and reproducible enumeration for the first global zero."
  }
}
