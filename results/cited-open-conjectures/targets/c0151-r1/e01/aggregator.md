[
  {
    "idea": "Search joins of a balanced complete r-partite graph with a weighted C5. Start with reflection-symmetric cycle weights, then release the symmetry.",
    "why": "Two adjacent cycle cells of size b, together with the r ordinary parts of size b, attain equality before the other three cycle cells are restored. This is the cheapest surviving near-equality search: the symmetric case needs only a quartic and a quadratic.",
    "compute": "Let a=(a0,...,a4) be the positive cycle weights, N=sum(a), n=rb+N and omega=r+2. Set B_ij=a_j for cyclic neighbors and zero otherwise. Form Q=[[(r-1)b,a^T],[rb·1,B]]. All omitted eigenvalues are zero or -b. With P(M) the sum of squared positive eigenvalues counted with multiplicity, test D=(r+2)^2 P(Q)-(r+1)^2 n^2. For a=(p,p,q,t,q), reflection splits Q into blocks of orders four and two.",
    "progress_signal": "For fixed integer r, normalize b=1 and search rational weight ratios. Clear denominators and isolate the positive roots of the integer quotient. A rational lower bound D>0 certifies a counterexample; approaching D/n^2=0 does not. No violating tuple is established here."
  },
  {
    "idea": "Search repeated joins of one nonuniform C5 blow-up, using the large-copy coefficient before scanning copy counts.",
    "why": "Unlike adding ordinary independent parts, every extra pentagon copy contributes its own positive contrast modes. One five-weight sign test can identify a base for which a finite counterexample is guaranteed.",
    "compute": "Use the cycle quotient B above, U=1a^T, C=B-U, N=sum(a), and m=sum_i a_i a_(i+1). For r>=2 joined copies, n=rN, omega=2r, and the exact squared excess is D_r=P(C+rU)+(r-1)P(C)-N^2(r-1/2)^2. Compute L=P(C)+4m-N^2 from one quintic; D_r=rL+O(1) for fixed weights.",
    "progress_signal": "If L>0 exactly, double r until the two integer quintics certify D_r>0. There is also a finite-r rejection test: put K=1-1/(2r). If P(C)<=K(N^2/2-2m), discard that tuple. Indeed, rank-one interlacing bounds all positive energy beyond the leading root by rP(C), and the spectral Turán bound gives lambda_1^2<=2K|E(G)|. A nonpositive L alone does not exclude small r."
  },
  {
    "idea": "Search switched 4-by-4 rook blow-ups, treating the unjoined core and all balanced multipartite joins as one family.",
    "why": "Switching preserves the spectrum while reducing the core clique number from four to three. Three heavy off-diagonal cells in one row approach equality. Testing the core first costs less than introducing a join parameter.",
    "compute": "Give the four diagonal cells equal weight and the twelve off-diagonal cells arbitrary positive integer weights w. Let R be the unswitched rook adjacency, Q=R diag(w), h=sum(w), and p=h/3; scale all weights by three if necessary. Switch on the union of the diagonal cells. For r=0 use M=Q; for r>=1 join r independent parts of size p and use M=[[Q,rp·1],[w^T,(r-1)p]]. The clique number is r+3 and the exact excess is D_r=P(M)-(r+2)^2p^2.",
    "progress_signal": "First test 9P(Q)>4h^2. For joined cases, a positive exact value of P(Q-1w^T)+2[w^T Q1-h(h-p)] guarantees D_r>0 for sufficiently large r. Certify the finite integer r using its order-17 quotient; the limit is a search signal, not the requested witness."
  },
  {
    "idea": "Search genuinely nonuniform blow-ups of KG(7,2), starting with three weight classes around a fixed three-edge matching.",
    "why": "The unweighted Kneser graph is excluded, but its blow-ups retain fifteen positive eigenvalues while three equally heavy disjoint pairs approach the tripartite equality case. A low-cost first slice assigns separate weights to the three matching pairs, the twelve pairs between matched pairs, and the six pairs incident to the unmatched point.",
    "compute": "Let C be the 7-by-21 point-pair incidence matrix, B=J+I-C^T C, W=diag(w), and n=sum(w). Adjacency means disjointness of endpoint pairs, so omega=3. The quotient BW has exactly six negative roots theta_i, counted with multiplicity, by congruence with B. Thus s+=w^T B w-sum_i theta_i^2. Expand beyond the three weight classes if that slice yields no hit.",
    "progress_signal": "Rational lower endpoints l_i<=theta_i<0 certify a counterexample as soon as 9(w^T B w-sum_i l_i^2)>4n^2. The weighted complement of C7 is the boundary support consisting of the seven cyclic pairs, not a separate 21-parameter search."
  },
  {
    "idea": "Prune weight patterns by induced-subgraph interlacing before paying for root isolation.",
    "why": "This gives exact negative evidence even when s+ exceeds the edge count. It applies to the live searches as well as eliminating several proposed Mycielski and cycle searches.",
    "compute": "For induced F inside G, negative-eigenvalue interlacing gives s+(G)<=s+(F)+2(|E(G)|-|E(F)|). If F is k-colorable, use the Ando–Lin bound s+(F)<=2|E(F)|(1-1/k). For either proposed layer-weighted Mycielski construction on K_r, delete the apex cell. Writing h=r-1, y for the last indexed layer's cell size and z for the apex size, the squared slack is at least h^2 y^2-2(2r-1)yz/r+(hz/r)^2. This is nonnegative for r>=3 since h^3>=2r-1.",
    "progress_signal": "The r=2 bases are weighted C5 and C7. For C5, with positive roots u,v,w and two negative roots, tr(A)=tr(A^3)=0 gives m-s+=uvw/(u+v+w)>0. For C7 row subgraphs, including the nested column deletions, let t=min a_i and X=n-7t. Delete a shortest row to leave a bipartite graph. Applying Mantel to the residual weights a_i-t gives n^2/4-s+ >= tX/2+13t^2/4>0. Neither family needs a parameter scan."
  },
  {
    "idea": "Remove complete-graph tensor factors rather than searching their orders.",
    "why": "Such a factor cannot create the first violation when it preserves the base clique number. This collapses both tensor proposals to their bases.",
    "compute": "For a base H of order N and clique number omega>=2, write P=s+(H), M=s-(H), and B=N^2(1-1/omega)^2. Then s+(H × K_q)=(q-1)^2P+(q-1)M. With T=2|E(H)|, the all-ones Rayleigh quotient gives M<=T-(T/N)^2<=N^2/4<=B. Thus P<=B excludes every eligible q; if P>B, H itself is already the simpler witness.",
    "progress_signal": "The proposed Mycielski base on C7 is also excluded directly. For N=7a+7b+c, interlacing with the induced K_(7b,c) and with the weighted original cycle gives P<=min(7bc+14a^2+28ab, 8a^2+28ab+14bc). The first bound is at most N^2/4 when c>=b+a/2. Below that cutoff, four times the slack from the second bound is 17a^2-14ab+49b^2+14(a-3b)c+c^2: positive if a>=3b, and at least 24a^2-21ab+7b^2>0 otherwise."
  }
]
