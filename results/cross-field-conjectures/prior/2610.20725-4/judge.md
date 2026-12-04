{
  "verdict": "possibly settled",
  "flags": [
    {
      "id": "https://github.com/the-omega-institute/trureturing/issues/16770",
      "kind": "settles",
      "why": "The issue identifies the exact bound R_d ≤ 2/(d+1) for every odd prime d as Bakhshinezhad et al.’s Conjecture 1 and reports a complete, step-by-step checked proof using a Fourier bound for arbitrary joint measurements."
    },
    {
      "id": "https://github.com/the-omega-institute/trureturing/blob/ca27137ebef5f4e74d48b0d38b0a2e883c7da4e1/D5/S3/QuantumBounds/UnentangledOddPrimeCommunication.lean",
      "kind": "related",
      "why": "The filename matches the protocol class and dimension range, but the hit shows neither a Lean theorem statement nor a proof-check result."
    },
    {
      "id": "https://github.com/the-omega-institute/trureturing/blob/ca27137ebef5f4e74d48b0d38b0a2e883c7da4e1/Library/QuantumBounds/bakhshinezhad2024scalable.md",
      "kind": "related",
      "why": "The filename matches the lead author and year of the conjecture cited in issue 16770, but no text shows whether the file states or proves the bound."
    },
    {
      "id": "https://github.com/the-omega-institute/trureturing/issues/22788",
      "kind": "related",
      "why": "This issue cites the same review but asks about tightness of the almost-dimension guessing bound in Eq. (221), not the unentangled bound in Eq. (93)."
    },
    {
      "id": "10.48550/arxiv.2502.08293",
      "kind": "related",
      "why": "It studies separable bounds for three-party prepare-and-measure witnesses with four-dimensional messages, not the stated odd-prime inequality."
    },
    {
      "id": "arXiv:2512.02477",
      "kind": "related",
      "why": "It proves that an unassisted qudit cannot outperform a classical dit when Bob guesses Alice’s entire message, without identifying that guessing probability with R_d."
    },
    {
      "id": "arXiv:2607.27957",
      "kind": "related",
      "why": "Its lower bound without shared entanglement concerns the communication needed for high success in a Hidden Matching task, not the value of R_d."
    },
    {
      "id": "10.48550/arxiv.2607.27957",
      "kind": "related",
      "why": "This is the DataCite record for the same Hidden Matching communication-cost result."
    },
    {
      "id": "arXiv:2501.17736",
      "kind": "related",
      "why": "It reports a tight winning-probability bound for unentangled strategies in a coset monogamy game whose players do not communicate."
    },
    {
      "id": "10.48550/arxiv.2501.17736",
      "kind": "related",
      "why": "This is the DataCite record for the same coset monogamy game, not a second result about R_d."
    }
  ],
  "note": "Issue 16770 claims a proof beyond d = 3, 5, 7 for every odd prime, but the supplied excerpts show only its outline, not the derivation or a verified formal statement."
}