[
  {
    "idea": "Start with asymmetric divisors on the eight-element Vámos matroid. Take pairs P_i={i,i+4}, 0≤i<4; the nonbases are H_ij=P_i∪P_j except for ij=13. Search the three-edge path 1–0–2–3 first, then allow weights on the eight cycle edges {i,i+1 mod 8}.",
    "why": "This is the smallest proposed nonrealizable example. The path gives a big nef equality point outside the ambient nef cone, and eight variables per nef certificate are cheap enough that there is no need to impose symmetry.",
    "compute": "Use the following common rank-four test throughout. Write D=aα−Σ_L b_L x_L−Σ_H c_H x_H for lines L and hyperplanes H, k_L=#{H⊃L}, s_L=a−Σ_{H⊃L}c_H, and C_j(x)=binom(x,j) polynomially. The LLPP Chow transform gives P(t)=−χ_M([L_{−tD}])=C_3(ta−1)−Σ_H C_3(tc_H)−Σ_L[(t s_L−1)C_2(tb_L)+2(k_L−1)C_3(tb_L+1)]. Put V=6[t³]P(t). Set flat heights w=(0,0,b_L,c_H,a) by rank. On every strict flat interval A<B, require rational weights λ on B minus A totaling w(B)−w(A), with λ(G minus A)≥w(G)−w(A) for A<G<B. These witnesses concatenate along flags and give exactly Definition 1.1 by (1.1). For fixed proper-flat heights, project the interval tests onto a and isolate the roots of V and P(1) rather than imposing a cutoff on a.",
    "progress_signal": "At a=2 with c_10=c_02=c_23=1 and all other heights zero, (V,P(1))=(5,0). Search first where a<c_10+c_02+c_23−b_{P_0}−b_{P_2}, beyond the ambient path bound. No supplied seed is a counterexample: a hit needs integral heights, interval witnesses, V>0 and P(1)<0 together."
  },
  {
    "idea": "Search the two-hub Vámos extension with an isolated pair. Use two adjacent hubs, n≥2 leaves adjacent to both, and one isolated vertex o. Replace each vertex by a pair P_i and declare precisely the edge unions H_ij nonbases among four-sets.",
    "why": "This gives an equality seed for every n, not just one small matroid. Its additive heights have a cheaper nef test than general flat weights, so asymmetric perturbations remain practical.",
    "compute": "Set w(F)=Σ_{P_i⊆F}b_i+Σ_{H_ij⊆F}s_ij with nonnegative integral penalties. Nefness reduces to two tests: there exist rational z_i≥0 with Σz_i=a−Σb_i and z_i+z_j≥s_ij on edges; and b_i+Σ_{j adjacent to i}(b_j+s_ij)≤a for every i. Evaluate P(1)=C_3(a−1)−Σ_i[(a−b_i−1)C_2(b_i)+C_3(b_i)]−Σ_{ij edge}[C_3(s_ij)+(b_i+b_j)C_2(s_ij)+b_i b_j s_ij]. Scale all heights to recover V.",
    "progress_signal": "At a=n+1, b_o=n−1, all other b_i=0 and every s_ij=1, V=10n−5 and P(1)=0. Vary the isolated penalty and the incident edge penalties independently; both numerical tests take O(n) arithmetic operations."
  },
  {
    "idea": "Perturb three marked planes in a punctured PG(3,q), starting at q=2. For q a power of two, choose coordinate planes H1,H2,H3 with common point o and delete all of H1∩H3 except o.",
    "why": "The smallest search has only 13 points. Deletion preserves a Fano restriction but breaks an ambient supermodularity inequality. A big nef equality seed survives for every q.",
    "compute": "Give the three planes height u, the other planes v, and surviving lines height b_j according to the number j=0,1,2 of marked planes containing them. Prioritize 3u−2b_2>a. With K=q²+q+1 there are (q+1)(q²+1) planes and line counts n_2=2, n_1=3K−6, n_0=(q²+1)K−1−n_1−n_2. In the common polynomial use k_L=q+1 and s_L=a−ju−(q+1−j)v, then certify negative candidates by the interval tests.",
    "progress_signal": "At a=2, u=1 and all remaining heights zero, (V,P(1))=(5,0). With a≥1, a negative value requires some plane height at least 3 or some line height at least 2; this skips perturbations on which every correction still vanishes."
  },
  {
    "idea": "Merge the non-isolated paired Vámos extensions into one red–blue family: take R,B≥2 pairs of each respective color and declare P_i∪P_j a nonbasis exactly when at least one of the pairs is red.",
    "why": "B=2 gives the one-missing-edge extensions; R=2 gives the two-hub extensions; R=B gives the balanced family. These are size choices of the same construction. Full orbit heights retain the proposed independent cross-pair and triple perturbations.",
    "compute": "Use one integral height per line and hyperplane orbit under pair flips and within-color permutations. Lines are two-sets; hyperplanes are the declared four-sets and triples contained in none of them. Count each orbit by choosing whole pairs and singleton pairs of each color, with two endpoint choices per singleton pair. Count L⊂H inside one representative H and double-count to obtain k_L and s_L. Average interval witnesses over the stabilizer of their endpoints; the number of types stays bounded as R,B grow.",
    "progress_signal": "Start at R=B=3, a=3, height 1 on red–blue four-sets and zero elsewhere: (V,P(1))=(18,0). Test unequal red–red and red–blue heights before expanding the full orbit search. The R=B=2 matroid need not be enumerated again."
  },
  {
    "idea": "Perturb the diagonal flats of a projective-plane core with exterior elements. For P=PG(2,q), add one e_l per core line and use rank min(4,r_P(X∩P)+|X minus P|).",
    "why": "At q=2 this gives a second small equality search, with 14 elements and an obstruction different from Vámos: a global supporting representative tight on the core would have to cover every diagonal flat from outside the core.",
    "compute": "Mark {p,e_l} when p∈l and give it height c. A hyperplane containing j marked lines gets height b_j for j=0,1,2,q+1, with b_0=0. Put m=q²+q+1 and N=m(q+1). The nonzero-height hyperplane groups have multiplicities N(m−1), Nq/2, m respectively. Each of the N marked lines lies in m−1, q, 1 hyperplanes of those groups. These counts give the common polynomial directly; use rational flat-interval tests for nefness.",
    "progress_signal": "At q=2, a=3, b_{q+1}=1 and all other heights zero, (V,P(1))=(20,0). Turning on c tests the contribution of a line incident with several different hyperplane types without adding more divisor parameters."
  },
  {
    "idea": "Use one PG(3,q) line-spread search, then break its symmetry by a pencil or a transversal. The spread consists of the one-dimensional F_(q²)-subspaces of F_(q²)².",
    "why": "The four repeated spread proposals have the same polynomial and nef cone. The base search needs no LP; the pencil adds a parameter whose entire feasible range can be checked without scanning.",
    "compute": "Put h=q+1, k=q²+1. Give planes height b, spread lines u and other lines v. For nonnegative integral heights the exact nef bounds are b≥qv+max(u,v) and a≥max(k·max(u,v),hb−q·min(u,v)). There are hk planes, k spread lines and kqh other lines, with k_L=h and s_L=a−hb. Next add tF, F=α−x_L−Σ_{H⊃L}x_H for one spread line L. Since F²=0, V and P(1) are affine in t; intersect their sign inequalities with the projection of the interval tests. Alternatively mark a nonspread transversal T and split spread lines and planes by incidence with T, using the general interval tests rather than the base bounds.",
    "progress_signal": "The nonambient base tuple (q,a,b,u,v)=(2,10,4,2,1) gives (60,19), while α+tF gives (1+3t,0) for t≥0. For a perturbed pencil, an exact integer interval with V>0 and P(1)<0 is more informative than a long list of sampled t values."
  },
  {
    "idea": "Search two-color heights on the rank-four truncation of AG(m,2), m≥3, coloring points by their first coordinate.",
    "why": "This is a low-cost scalable search: even the singleton-flag feasibility problem has only two variables. The cross-color spanning tree gives a strict nonambient filter.",
    "compute": "Write N=2^(m−1), k=N−1. Give monochromatic and mixed pairs heights b_0<b_1, and monochromatic and mixed affine planes heights c_0,c_1. Pair counts are N(N−1),N²; plane counts are N(N−1)(N−2)/12,N²(N−1)/4. Through a pair the plane-height sums are W_0=(N/2−1)c_0+(N/2)c_1 and W_1=kc_1. Require nonnegative integral heights, a≥Nb_1, 2a≥N·max(c_0,c_1), c_0≥3b_0, c_1≥b_0+2b_1 and a≥W_i−(k−1)b_i. The remaining nef test is rational feasibility of u≥b_0, v≥b_1, 3u≥c_0, u+2v≥c_1, (N−1)u+Nv≤a. Use k_L=k in the common polynomial.",
    "progress_signal": "Restrict first to a<(2N−1)b_1. The control (m,a,b_0,b_1,c_0,c_1)=(3,6,0,1,2,2) passes and gives (V,P(1))=(40,10); increasing m does not increase the number of tests."
  },
  {
    "idea": "Use independent orbit heights on the principal truncation of PG(4,q) at a plane. Fix a three-dimensional vector subspace U and set r(X)=dim span(X)−1_{U⊆span(X)}.",
    "why": "The two principal-truncation proposals are the same family. Three distinct line incidences can be varied independently, although there is no supplied equality seed to prioritize.",
    "compute": "For g=q²+q+1, the hyperplane types (dim W,dim(W∩U))=(3,1),(4,3) have counts q⁴g,q+1. The line types (2,0),(2,1),(3,3) have counts q⁶,q²(q+1)g,1 and containing-hyperplane rows (g,0),(q²,1),(0,q+1). Choose two hyperplane heights and three line heights. A row sum gives k_L and its dot product with the hyperplane heights gives a−s_L. Start at q=2 with the explicit rank function; for larger q average interval witnesses under the stabilizer of U and the flag.",
    "progress_signal": "A sign change caused by splitting the three line heights is worth an exact flag certificate. An apparent negative obtained by treating the truncated plane U as a hyperplane rather than a line is not."
  },
  {
    "idea": "Test the affine geometry with a marked hyperoval at infinity, starting at q=4. Keep all affine points and the infinity points u=[0:1:0], v=[0:0:1], p_z=[1:z:z²]. Mark up_z for absolute trace zero and vp_z otherwise.",
    "why": "There is a certified nonambient nef region before any LP is run, but it starts at a larger field and has no supplied zero seed.",
    "compute": "Use heights B on the infinity plane, b on affine planes, t on affine lines and s on marked secants, zero otherwise. The sufficient nef region is s≥1, t≥0, qs/2≤B<qs, b≥max((q+1)t,qt+s), a≥max((q+1)b−qt,B+qb). For K=q²+q+1 there are qK affine planes, q²K affine lines and q marked secants. Both line groups have k_L=q+1; their containing-plane height sums are (q+1)b and B+qb respectively.",
    "progress_signal": "Evaluate the two sign tests on this sufficient region first. A numerical hit outside it should not be discarded or accepted on the bounds alone: run the exact interval tests there."
  },
  {
    "idea": "Test the trace-selected lines in one plane of PG(3,q), q=2^h≥8, after the smaller incidence searches.",
    "why": "Three selected directions obstruct an ambient lift by double counting, but the minimum field size and the flag feasibility cost make this less attractive than the spread or punctured-plane searches.",
    "compute": "In a plane P select x=d and y=d for Tr(d)=0 and x+y=d for Tr(d)=1. Write t=q/2, s=3t, K=q²+q+1. Give selected lines height b, other lines of P zero, and lines outside P height c. Give P height tb and other planes heights u,v according as their intersection with P is selected or not. Plane multiplicities are 1,qs,q(K−s). For the s selected lines the containing-plane height sum is tb+qu; for the q²K outside lines its mean is (q+1)(su+(K−s)v)/K. The mean is exact in P(t) because that sum enters linearly. Use k_L=q+1.",
    "progress_signal": "For fixed q,b,c,u,v, isolate all integer a giving the required strict signs before solving the interval LPs. Use the actual flat incidences, not the mean incidence, in those LPs."
  },
  {
    "idea": "Prune the two fractional reciprocal-pencil proposals analytically rather than devoting an integer search to them.",
    "why": "Their proposed mixed-degree formula gives nonnegativity on the specified pencils, including at zero α coefficient. This is evidence for the conjecture on these slices, not on all divisors of the same matroids.",
    "compute": "Write D=xα+yβ/q, d=r−1, c=y/q, and μ_j for the unsigned reduced characteristic coefficients. For x≥1 the stated sum Σ_j μ_j binom(x−1,d−j)binom(c+j−1,j) is termwise nonnegative. For x=0 it alternates, ending positively, with magnitudes T_j=μ_j binom(c+j−1,j). In the principal projection with support dimension h≥4, put p_i=q^(−i) for 1≤i<h. Its displayed characteristic polynomial gives μ_{d−1}/μ_d=e_2(p)/e_1(p)+Σ_{i=h}^{m−1}q^(−i)≤5/(8(q−1)). By log-concavity this bounds every μ_{j−1}/μ_j. For j≥2 it is smaller than (c+j−1)/j, since c≥1/q; also T_1≥T_0. Pairing adjacent terms therefore gives a nonnegative sum.",
    "progress_signal": "The ordinary rank-four truncations give the same conclusion: μ_1,μ_2,μ_3 are the first three elementary symmetric functions of q,q²,…,q^(n−1). For q≥3, μ_2/μ_3≤(q²+q+1)/q³<1/2; adjoining another variable only decreases the ratio by log-concavity. For q=2,n≥5 it is at most 280/960. These bounds again make T_j increasing. The remaining q=2,n=4,x=0 case has y=1 and P(1)=5. No negative certificate can come from these pencils."
  }
]
