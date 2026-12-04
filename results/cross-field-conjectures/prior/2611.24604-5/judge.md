{
  "verdict": "no hit settles it",
  "flags": [
    {
      "id": "10.48550/arxiv.2611.24604",
      "kind": "same or special case",
      "why": "This is the paper quoted as posing the conjecture, and its observation that some non-MUB pairs score higher does not exhibit a MUB pair that violates the equality."
    },
    {
      "id": "https://github.com/the-omega-institute/trureturing/blob/c1cac7f49be969eaf6df9a7c66d1fd69140e40bb/Library/Divergence/wu2026measurementorder.md",
      "kind": "related",
      "why": "The filename points to the 2026 measurement-order work, but no text shows whether the file discusses Eq. (8)."
    },
    {
      "id": "https://github.com/the-omega-institute/trureturing/blob/c1cac7f49be969eaf6df9a7c66d1fd69140e40bb/Problems/wu-2026-qubit-order-score-monotonicity.md",
      "kind": "related",
      "why": "The filename identifies a qubit order-score monotonicity question, not a claim that qubit MUBs attain the bound in Eq. (8)."
    },
    {
      "id": "https://github.com/the-omega-institute/trureturing/blob/c1cac7f49be969eaf6df9a7c66d1fd69140e40bb/Blueprint/D5/S3/Quantum/Measurement/OrderScores/QubitJensenShannon.md",
      "kind": "related",
      "why": "The path names the qubit Jensen–Shannon measurement-order score but gives no equality statement."
    },
    {
      "id": "https://github.com/the-omega-institute/trureturing/blob/c1cac7f49be969eaf6df9a7c66d1fd69140e40bb/Blueprint/D5/S3/Quantum/Measurement/OrderScores/QubitJensenShannonMonotonicity.md",
      "kind": "related",
      "why": "The blueprint names monotonicity of a qubit score without stating its value for mutually unbiased bases."
    },
    {
      "id": "https://github.com/the-omega-institute/trureturing/blob/c1cac7f49be969eaf6df9a7c66d1fd69140e40bb/D5/S3/Quantum/Measurement/OrderScores/QubitJensenShannon.lean",
      "kind": "related",
      "why": "The Lean filename identifies the qubit score, but no theorem statement is shown from which to infer even the qubit case of Eq. (8)."
    },
    {
      "id": "https://github.com/the-omega-institute/trureturing/blob/c1cac7f49be969eaf6df9a7c66d1fd69140e40bb/D5/S3/Quantum/Measurement/OrderScores/QubitJensenShannonMonotonicity.lean",
      "kind": "related",
      "why": "The Lean filename specifies monotonicity, but the hit gives no theorem connecting monotonicity to equality at a MUB pair."
    },
    {
      "id": "https://github.com/the-omega-institute/trureturing/blob/c1cac7f49be969eaf6df9a7c66d1fd69140e40bb/Blueprint/D5/S3/Quantum/Measurement/OrderScores/QubitJensenShannon.scribe.cs",
      "kind": "related",
      "why": "Only a file path for the qubit Jensen–Shannon score is shown, with no mathematical assertion about MUBs."
    },
    {
      "id": "https://github.com/the-omega-institute/trureturing/blob/c1cac7f49be969eaf6df9a7c66d1fd69140e40bb/Golden/Frozen/state/D5/S3/Quantum/Measurement/OrderScores/QubitJensenShannon.lean.json",
      "kind": "related",
      "why": "The path identifies a record for the qubit score module but does not say which propositions it records."
    },
    {
      "id": "10.48550/arxiv.1805.09609",
      "kind": "related",
      "why": "The tight MUB bounds in this abstract concern noise robustness, not the distance between opposite measurement-order records."
    },
    {
      "id": "arXiv:1805.09609",
      "kind": "related",
      "why": "This second record reports the same noise-robustness bounds and does not identify them with Eq. (8)."
    },
    {
      "id": "arXiv:1103.1025",
      "kind": "related",
      "why": "The distance said to attain unity for unbiased bases is a distance between the bases themselves, not between outcome distributions from opposite measurement orders."
    },
    {
      "id": "10.48550/arxiv.1407.4074",
      "kind": "related",
      "why": "MUB-balancedness equates single-measurement probability lists up to permutation for particular states, rather than equating a measurement-order score to its bound."
    },
    {
      "id": "arXiv:1407.4074",
      "kind": "related",
      "why": "This second record likewise concerns outcome lists for separate basis measurements, not joint outcomes from measuring in both orders."
    },
    {
      "id": "arXiv:2311.06539",
      "kind": "related",
      "why": "The reported operational difference between MUB triples is in estimation fidelity, so it is not a counterexample to the order-score equality."
    },
    {
      "id": "arXiv:2111.08890",
      "kind": "related",
      "why": "The nonoptimality result for Galois MUBs concerns random-access-code success probability, not saturation of Eq. (8)."
    },
    {
      "id": "https://github.com/the-omega-institute/trureturing/issues/19503",
      "kind": "related",
      "why": "The displayed equality compares SIC and MUB correlation trace norms for each state, not the two sides of the measurement-order bound."
    },
    {
      "id": "https://github.com/the-omega-institute/trureturing/blob/c1cac7f49be969eaf6df9a7c66d1fd69140e40bb/Problems/tavakoli-morelli-2024-conjecture-1-sic-mub-trace-norm-equality.md",
      "kind": "related",
      "why": "The filename identifies the Tavakoli–Morelli SIC–MUB trace-norm equality rather than the conjecture after Theorem 3."
    },
    {
      "id": "https://github.com/the-omega-institute/trureturing/issues/35013",
      "kind": "related",
      "why": "The proposed refutation targets a balanced-split formula for a MUB steering constant, not Eq. (8) of the quoted paper."
    },
    {
      "id": "10.48550/arxiv.1410.5688",
      "kind": "related",
      "why": "The abstract bounds disturbance and outcome probabilities for sequential projective measurements but does not compare the two orders for MUBs."
    }
  ],
  "note": "The supplied hits show neither a proof that every MUB pair attains the left-hand bound in Eq. (8) nor a MUB pair for which that inequality is strict."
}