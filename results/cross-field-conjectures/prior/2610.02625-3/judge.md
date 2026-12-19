{
  "verdict": "no hit settles it",
  "flags": [
    {"id": "10.48550/arxiv.2610.02625", "kind": "same or special case", "why": "This is the source of the quoted lemma; it identifies a positive vector at the two-mode supremum but does not exhibit one for general N ≥ 4 in the supplied text."},
    {"id": "https://doi.org/10.5281/zenodo.23837732", "kind": "related", "why": "The title reports exact finite-copy Gaussian Fisher information for pure single-mode models, but it does not identify that result with (S33) even for those models."},
    {"id": "2611.39052", "kind": "related", "why": "It optimizes the minimum fraction of quantum Fisher information retained by a covariant Gaussian measurement, a different objective from the gain bounded by (S33)."},
    {"id": "https://doi.org/10.48550/arxiv.2611.39052", "kind": "related", "why": "This citation record points to the same Fisher-efficiency optimization as 2611.39052, not a separate result on (S33)."},
    {"id": "10.48550/arxiv.2611.39052", "kind": "related", "why": "This record of 2611.39052 reports a collective-versus-separable efficiency gap for squeezed thermal states, not the claimed bound under (S31)–(S32)."},
    {"id": "arXiv:2611.39052", "kind": "related", "why": "This is the arXiv record for the same covariant Gaussian measurement optimization, whose stated optimality criterion is worst-direction efficiency."},
    {"id": "arXiv:2512.20534", "kind": "related", "why": "It compares local and global Gaussian measurements on independent copies, but its locality result for covariance-only encoding does not establish (S33) for arbitrary admissible operators."},
    {"id": "10.48550/arxiv.2512.20534", "kind": "related", "why": "This is the DOI record for the same independent-copy result, whose superadditive example encodes the parameter in both displacement and covariance."},
    {"id": "arXiv:2610.38671", "kind": "related", "why": "It compares homodyne and heterodyne measurements by the fraction of quantum Fisher information they recover, rather than bounding the gain over separate readout in (S33)."},
    {"id": "10.48550/arxiv.2610.38671", "kind": "related", "why": "This DOI record describes the same homodyne–heterodyne comparison and gives no positive-vector result for the matrix in (S33)."},
    {"id": "arXiv:2512.15428", "kind": "related", "why": "It bounds the classical-to-quantum Fisher information ratio using a measurement frame operator, rather than the collective-to-separate Gaussian gain."},
    {"id": "10.48550/arxiv.2512.15428", "kind": "related", "why": "This DOI record gives the same frame-operator bounds for informationally complete measurements, with no stated implication for (S33)."},
    {"id": "arXiv:1209.4810", "kind": "related", "why": "It gives the covariance transformation for a beam splitter followed by two homodyne measurements, describing the Bell readout but not bounding its Fisher information gain."},
    {"id": "arXiv:quant-ph/0406077", "kind": "related", "why": "It describes how a balanced beam splitter and local homodyne measurements realize a two-mode Bell observable, not when that readout attains a Fisher information bound."},
    {"id": "10.48550/arxiv.quant-ph/0406077", "kind": "related", "why": "This DOI record describes the same implementation of a Bell observable without a claim about (S33)."},
    {"id": "arXiv:quant-ph/0612099", "kind": "related", "why": "It evaluates Fisher information from a continuous-variable Bell measurement for entanglement-assisted coding, not the gain for parameters encoded in mode widths."},
    {"id": "10.48550/arxiv.quant-ph/0612099", "kind": "related", "why": "This DOI record links Bell-measurement Fisher information to logarithmic negativity for selected states, not to the matrix inequality in (S33)."},
    {"id": "arXiv:1702.02271", "kind": "related", "why": "Its dual-homodyne optimality result concerns displacement estimation with a pure two-mode squeezed probe, not the width-parameter bound."},
    {"id": "arXiv:1510.04736", "kind": "related", "why": "It compares homodyne and heterodyne estimation errors in single-mode Gaussian tomography rather than collective and separate readout across modes."},
    {"id": "10.48550/arxiv.2610.22302", "kind": "related", "why": "Its positive diagonal scaling algorithm assumes the input is a symmetric M-matrix; it does not show that the hypotheses of (S33) give that property."},
    {"id": "10.4230/dagsemproc.09061.3", "kind": "related", "why": "It constructs a diagonal scaling to diagonal dominance for a matrix already known to be a symmetric M-matrix, so it does not supply the missing positivity proof."},
    {"id": "10.7282/t3-jzxp-0w88", "kind": "related", "why": "It characterizes when a positive semidefinite operator on a specified cone admits d > 0 with Qd > 0, but does not verify its criterion for the matrix in (S33)."},
    {"id": "10.48550/arxiv.2501.00894", "kind": "related", "why": "Its determinant criterion can test positive semidefiniteness, but the excerpt does not establish the required determinant signs from (S31)–(S32) and the operator sum."}
  ],
  "note": "No supplied hit proves (S33) for every N ≥ 4 under both (S31)–(S32) and ∑ᵢ Qᵢ = I, or gives a counterexample satisfying those hypotheses."
}