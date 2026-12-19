[
  {
    "idea": "Test two rank-four boundary profiles with exactly the same predicted product: A=(k-2,1,0,0,1) and B=(k-3,3,0,0,0), for k=3,4,5.",
    "why": "For both profiles the twelve theta exponents, before reduction modulo 2k+8, are 1,1,2,2,3,4,4,5,6,7,8,9. Yet A and B are not row reversals: A splits the boundary mass over several vertices where B concentrates it. The product predicts that the path counts cannot distinguish them at any weight.",
    "compute": "Enumerate parity-allowed frequency arrays through weight 20 for each profile. Test all paths at once by propagating h_c(i)=f_i^(c)+max(h_{c-1}(i-1),h_{c-1}(i+1)) from the first row, including the prescribed boundary. Columns -1 through 26 suffice: a seven-row path touching a nonzero entry can move at most six columns.",
    "progress_signal": "At the first weight where A and B differ, expand the common product to that weight. Report the specific failing profile, weight, path count and product coefficient. This refutes the explicit formula, not necessarily Primc's periodicity claim."
  },
  {
    "idea": "Look for a delayed failure of periodicity at n=2 with (k_0,k_1,k_2)=(1,k-3,2), for k=4,5,6.",
    "why": "Even perfect agreement over the first M=2k+4 Euler exponents cannot test whether those exponents repeat. Three rows permit an exact search many periods deep without enumerating partitions.",
    "compute": "Start with U_0=(k_0,k_2), and let U_t=(u,v) record the two frequencies at size 2t. A transition to U_{t+1}=(x,y) allows exactly the middle frequencies 0<=w<=k-max(u,x)-max(v,y), with weight q^((2t+1)w+(2t+2)(x+y)). Sum transitions through degree 10M, forcing zero frequencies beyond the cutoff. From the resulting series F recover e_r successively as the coefficient of q^r in F times the product of (1-q^j)^e_j over j<r.",
    "progress_signal": "Report the first e_r unequal to e_(r+M), with the tuple and exact coefficient prefix. Uniqueness of the Euler exponents rules out every modulus-M periodic Euler product, not just the displayed one. Agreement through 10M is finite evidence only."
  },
  {
    "idea": "Test whether overlapping path restrictions break the independent frequency cap predicted for (k_0,...,k_n)=(1,2,...,2,1), with n=3,4 and k=2n.",
    "why": "Here the modulus and every theta exponent are triple their zero-level values. Collecting residues reduces the displayed product to one factor 1+q^i+q^(2i) per allowed positive cell of size i. Thus it counts arrays with each frequency independently capped at two. The two sets already differ at weight six: three twos of colour 1 are path-admissible but exceed the cap; two twos of colour 1 together with two ones of colour 2 respect the cap but violate a path.",
    "compute": "Enumerate arrays through weight 20 and tally two columns by weight: admissible arrays exceeding the cap, and capped arrays violating a path. Use the full boundary in the path test and count each array once, regardless of how many paths it violates.",
    "progress_signal": "Unequal column totals at any weight give the exact signed coefficient discrepancy, since arrays in both sets cancel. Report n, the weight and both totals; a single array in either column is not a counterexample."
  }
]
