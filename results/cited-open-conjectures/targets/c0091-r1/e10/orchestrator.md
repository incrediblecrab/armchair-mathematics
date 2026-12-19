{
  "action": "deepen",
  "reason": "Four active tracks are the first case beyond the all-length three-track test. Freezing the other two makes an exact search practical: their two ordered colour pairs have only seven equality patterns up to palette relabelling.",
  "hypothesis": {
    "idea": "Two connected six-port shores can be joined by a rung sequence on four fixed tracks that preserves an unrestricted colouring but rules out every four-colouring.",
    "why": "The existing tests leave two possibilities open: a long word that uses a fourth track, or a shorter word whose obstruction needs shores outside the nine tested pairs. One search can test both.",
    "compute": "Start from the stored connected six-port shores, including the H and J cuts. On four designated tracks, close under all six choices of rung pair. Track the full four-colour boundary table and one unrestricted witness partition on all twelve port ends. Index the table by the seven idle-pair patterns, relabelling active colours only by permutations that fix the chosen idle colours. For the same witness and port-endpoint partitions, retain inclusion-minimal whole tables. Test each state against reversed right-shore rows in every port order that gives a simple graph. If the witness joins but the four-tables are disjoint, reconstruct the graph, list a valid colouring, and independently certify four-impossibility by exhaustive colour branching. If the antichain saturates without a failure, report the all-length exclusion for these shores."
  }
}
