{
  "action": "deepen",
  "reason": "At order 24 and degree six, enumerate core–mask pairs directly. A 17-vertex core with no legal attachment cannot occur, so this can close the branch without a census of all fold-free cores.",
  "hypothesis": {
    "idea": "A legal first attachment forces the core to decompose into small pieces, and a robber in one of those pieces must survive two different cop moves from the same vertex.",
    "why": "Let X=N(x)∩H. In each component C of H−X, choose i∈X touching C and put A=N(i)∩C. For each component Q of C−A, every a∈A touching Q is complete to Q: otherwise an edge bc of Q with a adjacent only to b gives the induced P₆ v,x,i,a,b,c. Thus |Q|≤5. Write B for the vertices of A touching Q. From cops at (v,x,i) and robber at r∈Q, moving i to any a∈B while holding v,x forces escape into B−N[a]. Moving x to i simultaneously instead forces escape to a neighbor of r in X−(N[i]∪N[a]). Both replies must exist for every a∈B at the same r; witnesses at different robber vertices do not suffice.",
    "compute": "Enumerate 1≤|X|≤5. Build each C from its chosen i, a set A of at most five vertices, and connected pieces Q of at most five vertices with nonempty complete-or-absent attachments to A. Fill the remaining edges to X within degree capacity and deduplicate rooted pairs (H,X). For a surviving pair, require one C such that every i touching C admits a Q and r passing both reply tests. Apply the exact confined two-cop game and the existing exit tests to survivors. Report counts by |X| and advance the order bound only after checking branch coverage."
  }
}
