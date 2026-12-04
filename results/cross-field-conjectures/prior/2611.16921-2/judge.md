{
  "verdict": "settled",
  "flags": [
    {"id":"arXiv:2611.19367","kind":"settles","why":"The abstract explicitly proves that every three-qubit pure state can be locally rotated so that all eight coefficients in one fixed GHZ basis have equal modulus, which is exactly maximal coherence in that basis."},
    {"id":"2611.19367","kind":"settles","why":"The abstract also derives the encoding conclusion: after the local rotation, eight commuting product reflections generate a complete orthonormal basis."},
    {"id":"10.48550/arxiv.2611.19367","kind":"settles","why":"The DataCite abstract states the fixed-GHZ-basis theorem for arbitrary three-qubit pure states, with no restriction to real amplitudes or a particular entanglement class."},
    {"id":"https://doi.org/10.48550/arxiv.2611.19367","kind":"settles","why":"The title states the universal equal-modulus result, and the DOI identifies the same paper as the records supplying its abstract."},
    {"id":"10.48550/arxiv.2611.16921","kind":"same or special case","why":"This is the source paper, whose quoted Section VII proposes the specific group G and leaves its LU-universality conjectural."},
    {"id":"arXiv:2301.13285","kind":"same or special case","why":"It proves local encodability for real-valued three-qubit states and reports numerical evidence for arbitrary three-qubit states, not a proof of the fixed-G claim."},
    {"id":"10.48550/arxiv.2301.13285","kind":"same or special case","why":"This record of the same earlier work distinguishes the proven real-amplitude encoding result from the numerical evidence for general amplitudes."},
    {"id":"10.48550/arxiv.0808.3862","kind":"same or special case","why":"It proves the local-encodability conclusion for a class that includes three-qubit stabilizer states, without claiming that every three-qubit state is maximally coherent in G's eigenbasis up to local rotations."},
    {"id":"https://github.com/the-omega-institute/trureturing/issues/30951","kind":"related","why":"The issue preregisters Conjecture IV.4 about LU-universality for bipartite systems of noncoprime dimensions, not the Section VII three-qubit conjecture."},
    {"id":"10.5281/zenodo.24666324","kind":"related","why":"It proves universal local encoding for a five-level system paired with a three-level system, not for three separate qubits."},
    {"id":"10.5281/zenodo.24666323","kind":"related","why":"This second record likewise constructs 15 orthogonal messages for a bipartite 5-by-3 system rather than eight for a three-qubit system."},
    {"id":"10.48550/arxiv.2509.01851","kind":"related","why":"It constructs locally encodable bases as Pauli-subgroup orbits of selected states but does not claim that every three-qubit LU orbit contains such a state for G."},
    {"id":"10.5281/zenodo.24806566","kind":"related","why":"It uses equal-magnitude amplitudes to construct Pauli-orbit measurement bases, but its questions concern deformations for four qubits and odd counts of at least five."},
    {"id":"10.5281/zenodo.24806567","kind":"related","why":"This second deformation record likewise concerns selected Pauli-orbit bases rather than coverage of all three-qubit pure states."},
    {"id":"10.48550/arxiv.1611.09760","kind":"related","why":"It uses orthonormal measurement bases of locally equivalent entangled states for entanglement detection, without asserting that such a basis can be generated from every three-qubit input."},
    {"id":"10.48550/arxiv.quant-ph/0009107","kind":"related","why":"It gives canonical forms for arbitrary three-qubit pure states using product states from local bases, not equal-modulus coefficients in a fixed GHZ basis."},
    {"id":"10.48550/arxiv.1306.2570","kind":"related","why":"It gives another canonical form under three independent qubit unitaries, but the abstract does not identify it as an equal-modulus GHZ expansion."}
  ],
  "note":"The four settling hits identify one preprint: a Hadamard on each qubit sends G's generators to XXX, ZIZ and IZZ, whose joint eigenbasis is the GHZ basis, so the proved universality transfers to G's eigenbasis."
}