{
  "action": "deepen",
  "reason": "The two unresolved 195-edge graphs share the same 28-vertex ordered search after deleting four vertices and merging twins. A single exhaustive search can test both, and a failed extension can rule out more than one core order.",
  "hypothesis": {
    "idea": "One of the two blow-ups of `GhI[aS` admits an avoiding order obtained by lifting a word on the blue cycle 0-1-2-3-X-0 with multiplicities (5,5,5,5,8).",
    "why": "Deleting classes 4 and 7 makes classes 5 and 6 twins; merge them as X. Every candidate order projects to a core word that still avoids both red P14 orientations. Its projection onto the red clique consisting of class 1 and X has only 651 words up to reversal, giving an exhaustive initial split.",
    "compute": "For each split, search core orders using the interval ranks capped at 13. To lift a core, choose 3 or 4 of its eight X occurrences as class 5, label the rest 6, and interleave two 4s and two 7s without restricting their gaps. If neither profile lifts, shorten the core by deleting non-X letters whenever the shorter word still has no lift for either profile. Forbid that subsequence in all later cores: any full lift would restrict to a lift of the shorter word. For a success, publish the 32-letter word and independently compute both maximum red ranks and the blue-triangle count over all 4,960 triples. Exhaustion excludes only these two graphs."
  }
}
