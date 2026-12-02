{
  "action": "deepen",
  "reason": "A rank-one interlacing argument reduces the ω=4 case to a complement stability bound, independently of the unverified flag certificate. Put H=J−A, retaining its diagonal ones. Since A=−H+J, all positive eigenvalues of A except the largest contribute at most s⁻(H) in total squared mass. Spectral Turán gives ρ(A)²≤3m/2, so the proposed bound below would imply (3).",
  "hypothesis": {
    "idea": "Every K₅-free graph with 2m>9n²/16 satisfies s⁻(J−A)≤(3/4)(3n²/4−2m), where s⁻ sums the squares of the negative eigenvalues.",
    "why": "This already holds for every 4-colorable graph. Fix a 4-coloring and write H=D+E, where D is block diagonal with all-ones color blocks and E records missing cross edges. Since D is positive semidefinite, s⁻(H)≤s⁻(E). The graph of E is 4-colorable, so Ando–Lin gives s⁻(E)≤(3/4)‖E‖²_F, and the number of ordered missing cross edges is at most 3n²/4−2m. The open step is therefore precise: does the same spectral cost bound survive without a 4-coloring?",
    "compute": "Search weighted blow-ups of the complement of C₉ and of KG(9,2), starting both near balanced 4-cliques and in the simplex interior. For core adjacency B and integer cell-size matrix W, use √W(J−B)√W for the complement test and √WB√W for the original test. If the proposed bound fails, isolate the positive roots of the latter matrix with multiplicities: only a certified sum above 9n²/16 refutes (3)."
  }
}
