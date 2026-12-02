[
  {
    "idea": "Test (a,b,c,d)=(3,3m,4,4m) at odd ranks where a partition in Zanello’s proof loses its last part of size 1.",
    "why": "In inequality (4), take 1≤i<m and j=(3m−3i)/2 integral. The partition then has i threes, j twos, and no ones. Its last drop is 2, not 1. Its actual KOH term is q^(6i+2j) times [2j+2 choose 2]_q, whose first differences vanish at odd ranks where (4) counts a contribution.",
    "compute": "Write G(r,s)=[r+s choose r]_q and H(k)=[q^k](1−q)(G(b,c)−G(a,d)). For 3≤m≤1000, expand G(4,3m) and G(3,4m) from the Gaussian product through degree 6m using integer arrays. Check odd k from 6i+2j through 6m for the indicated pairs; their intervals have a common right endpoint, so scan their union once.",
    "progress_signal": "For m=3, the exposed ranks 13, 15, 17 give H(k)=1, 1, 0 respectively: the proof overcount does not itself refute the claim. A negative H(k) in the full difference is decisive, since symmetry forces a matching rise after the midpoint."
  },
  {
    "idea": "For a=2, audit the nine exceptions to strict Gaussian unimodality for a plateau at an even rank.",
    "why": "Through rank d=bc/2, G(2,d) gains exactly one at each even rank and zero at each odd rank. Thus the parity of a plateau, not merely its existence, decides whether it produces a counterexample.",
    "compute": "Test (b,c)=(5,6),(5,10),(5,14),(6,6),(6,7),(6,9),(6,11),(6,13),(7,10). Compute G(b,c) by G(r,s)=G(r−1,s)+q^r G(r,s−1), with boundary values 1. List every even k from 2 through d at which adjacent coefficients agree.",
    "progress_signal": "One even plateau gives the tuple (2,b,c,bc/2) and the exact certificate H(k)=−1. An empty list verifies the entire finite exception check, not just a sample."
  },
  {
    "idea": "For a=3 and odd area, test interior ranks divisible by 6 before the first numerator factor of G(3,d) takes effect.",
    "why": "For k≤d, the first difference of G(3,d) counts solutions to 2x+3y=k. At k=6t this is t+1. Once k>c, numerator factors already reduce the wider rectangle’s count, and strict increase alone does not guarantee a gain of t+1.",
    "compute": "Enumerate odd 5≤b≤25 and odd b≤c≤401 with 3 dividing bc; set d=bc/3. At every k=6t with c<k≤d, extract S=[q^k] product(i=1..b)(1−q^(c+i))/product(i=2..b)(1−q^i) by truncated integer arithmetic. Compare S directly with t+1.",
    "progress_signal": "Any S≤t gives the explicit certificate H(6t)=S−t−1<0. Otherwise report the least margin and its tuple as bounded evidence. The cited results favor the statement; a=1 is already settled because subtracting G(1,bc) subtracts one from every coefficient of a unimodal sequence with endpoints one."
  }
]
