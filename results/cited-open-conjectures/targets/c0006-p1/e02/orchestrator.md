{
  "action": "deepen",
  "reason": "At (9,5), the explicit 33-vertex witness is one vertex short of a refutation. It gives a starting assignment for testing all 34 insertion positions, then allowing old edges to change.",
  "hypothesis": {
    "idea": "An avoiding colouring on 34 vertices can be obtained by inserting one vertex into the witness and recolouring few old edges.",
    "why": "With old edges fixed, every new forbidden copy must use the inserted vertex, so each insertion test has only 33 unknown edge colours. If insertion alone fails, an UNSAT core of fixed-edge assumptions identifies a set containing at least one edge that must change.",
    "compute": "Test all 34 insertion positions with exact SAT constraints. If none works, relax old-edge assumptions using their UNSAT cores, continuing to unrestricted SAT if needed. For any model, publish the full red adjacency rows and independently verify both zero counts: sum_{i<j} A[i,j](A^8)[i,j] for the strictly upper-triangular red matrix A, and the number of a<b<c<d<e with ae, be, bd, cd all blue. Two zeros prove R_ord(MC_9,AP_5)≥35. A proof-checked unrestricted UNSAT result instead establishes equality at 34 using the existing witness."
  }
}
