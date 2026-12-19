{
  "action": "deepen",
  "reason": "The two-port catalogue contains a concrete palette gap: mask 63 forbids four distinct boundary colours at four, while unrestricted mask 127 permits them. The direct three-port joins did not test what happens when two seams are independently decorated and the third is left open. This gives a targeted search for a context that exposes the gap.",
  "hypothesis": {
    "idea": "Join two catalogued three-port shores along two port pairs, using either a direct edge or an oriented two-port gadget on each seam. The two unused ports form a new two-port shore. Look for one whose only four-colour boundary type is 0123, then close it with a (63,127) gadget.",
    "why": "Type 0123 means all four boundary colours are distinct. It is unchanged by reversing the edge ends, so the proposed closure rejects four colours. Yet the shore’s 0123 witness matches the gadget’s unrestricted 0123 witness: relabel the shared colours and use fresh colours for the remaining interior classes.",
    "compute": "Enumerate port orders and both seam decorations using one representative per exact relation pair. Compute each resulting four-mask by joining on identical labelled colours. Test every available closing mask, not just 63; for four-failing closures, check unrestricted compatibility by equality partitions. Reconstruct any simple connected survivor from its representatives and certify it with an explicit vertex colouring and an exact four-colour refutation on the reconstructed graph."
  }
}
