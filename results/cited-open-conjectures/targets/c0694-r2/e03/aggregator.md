[
  {
    "idea": "n=16: choose one projective-group orbit in each of 205 seven-tuple fibers.",
    "why": "This has the fewest decision variables. With H=AGL(4,2) on the right, the images of U=(9,…,15) have 175 full-span H-orbits and 30 hyperplane H-orbits. Choosing the left group separately in each fiber avoids imposing the excluded single 5-cycle.",
    "compute": "For each image-orbit representative V, enumerate distinct options MeH with Ue=V, e even, M either PΓL(2,8) on 0,…,8 or its (0 1)-conjugate, and eH_Ve⁻¹ contained in M, where H_V fixes V pointwise. Screen each option by rejecting it if pe belongs to MeH for any 3-cycle or double transposition p. One center suffices for this internal test because M and H act transitively on the option and preserve the forbidden difference types.",
    "progress_signal": "An empty fiber rejects the construction. A positive certificate is 205 choices: their union has exactly 1,512 centers per image of U, so it suffices to verify that the 120 neighbors of each selected right H-coset give 32,432,400 distinct odd coset IDs. No passing list is reported."
  },
  {
    "idea": "n=16: search order-21 left orbits, first choosing one phase per A₇ packet and then, if necessary, dropping that restriction.",
    "why": "The seven-tuple test eliminates every proposal retaining a single left 5-cycle, including the marked-pair and C₅-phase variants. The transposition sum is invertible on ordered seven-tuples: every constituent has first row at least nine and content sum at least eight. Thus each tuple-image count must be 9!/240=1,512, impossible for a free C₅ action fixing the input tuple. In contrast, 21 divides 1,512, and the order-21 columns pass the internal collision test.",
    "compute": "Keep H=AGL(4,2) on the right. On seven left labels take B=C₇⋊C₃ inside P=GL(3,2) inside J=A₇. In each of 12,870 even packets JcH choose BqcH. For odd packet representative g write tgH=a_t c_tH with a_t in J. First require each projected coset Pq_t a_t⁻¹ eight times; then require all 120 cosets Bq_t a_t⁻¹ to be distinct. If this restricted search fails, allow arbitrary BcH columns. For a B-fixed seven-tuple, use quotas of nine selected columns per hyperplane image orbit and 72 per full-span image orbit.",
    "progress_signal": "A lifted phase table is an exact certificate; the projected counts alone are not. In the unrestricted order-21 search, certify 12,870 selected columns by an integer coverage count of one on each of 1,544,400 odd rows."
  },
  {
    "idea": "n=16: test the order-55 square-slope group on eleven left labels.",
    "why": "With H=AGL(4,2) on the right, K={x↦ax+b on F₁₁ : a is a nonzero square} gives only 589,680 double cosets per parity without a one-phase-per-packet restriction. Its order-five elements are double 5-cycles, not the excluded single 5-cycles.",
    "compute": "Tabulate the cycle types in H. For k of each nonidentity K-type, an 11-cycle or a double 5-cycle, compare them with type(stk) for all transpositions s,t, including s=t. Disjoint type lists certify that every column is internally safe; if the lists intersect, use actual column incidences to decide which columns survive. Solve the binary cover with M[g,D]=#{t:tg∈D}.",
    "progress_signal": "The type comparison is cheap and precedes quotient enumeration. A counterexample requires 4,914 explicit even columns with integer sum one on every odd row."
  },
  {
    "idea": "n=25: select full-permutation moment triples by a binary exact cover.",
    "why": "Only 15,625 bits are needed. For M_j(g)=Σ_x xʲg(x), j=1,2,3 over F₂₅, a swap of a,b changes the triple by d(1,a+b,a²+ab+b²), with d≠0. The ratios recover a+b and ab, so all 300 neighbors in every row have distinct triples.",
    "compute": "Use F₂₅=F₅[z]/(z²−2). Require Σ_t X[M(tg)]=1 for odd g, starting with g(x)=zx. Generate further rows by searching for an odd g whose count is zero or at least two. It suffices to take g(0)=0: output translations are even and preserve all three moments.",
    "progress_signal": "An inconsistent finite set of rows rejects every selector of this form. A positive certificate is an explicit bit table and a checkable proof that no bad row exists; unlike a deletion code, this selector must check undercoverage as well as collisions."
  },
  {
    "idea": "n=16: assign deletion slots on M₁₂ message orbits, using XOR directions as a first-stage filter.",
    "why": "The two Mathieu proposals describe the same 917,280-variable search. Each message and its 91 single-swap neighbors need 92 distinct slots, not merely 91: the original message reaches the common odd target by swapping the two markers. Minimum support eight puts the 92 messages in distinct orbits.",
    "compute": "Let M₁₂ relabel symbols 1,…,12. Assign each orbit of messages on 1,…,14 an unordered pair of four-bit positions for 15,16, inserting them in the unique even order. First assign nonzero XOR directions, with at most eight occurrences per direction in each 92-message neighborhood; then assign actual pairs without repetition. Require each ordered placement of 13,14,15,16 in exactly 21 selected center orbits, by four-tuple uniformity.",
    "progress_signal": "Verify a slot table by enumerating the 120 transposition neighbors of one center per message orbit. Exactly 110,073,600 distinct odd right-M₁₂ coset IDs certify coverage, including swaps involving either marker."
  },
  {
    "idea": "n=25: compress three deleted-message moments to an unordered marker slot.",
    "why": "Unlike the binary moment selector, this construction guarantees the required 23! centers before testing. With U=F₂₅∖{0,1}, index the deleted word by U in field-index order. The moments S_j=Σ_{x∈U}xʲm(x), j=1,2,3, distinguish the original message and its 253 ordinary-swap neighbors by the same sum-and-product recovery.",
    "compute": "Assign each of the 15,625 triples one of 300 position pairs. Require distinct slot assignments on each sampled 254-triple neighborhood. For a proposed table, search exactly for odd g and distinct s,t such that both sg and tg have markers 0,1 in the slots assigned to their own deleted messages. Each witness forbids the two implicated assignments jointly.",
    "progress_signal": "A clique of 301 mutually incompatible triples would reject the entire compression scheme. An explicit table and a checkable proof of no collision would certify tiling; raw moment separation alone does not."
  },
  {
    "idea": "n=25: use an affine-normalized F₂₃ message and a 21-by-21 additive slot table.",
    "why": "This uses only 441 residues and has a cheap necessary test before any global verification. Affine relabeling identifies no messages differing by one or two swaps, since a nonidentity affine relabeling moves at least 22 ordinary symbols.",
    "compute": "Set u_i=(m_i−m₁)/(m₂−m₁) and use lexicographic slot rank Σ_{i=3}^{23} W[i,u_i] modulo 300. Require 254 distinct ranks on the increasing message and its single-swap neighbors. For a surviving table, search normalized messages m₁=0,m₂=1 and forbidden differences p of type 3 or 2². Delete the markers from pe(m) to get m′ and reject if e(m′)=pe(m). Odd affine relabelings are paired with a marker swap, making the normalized search exhaustive.",
    "progress_signal": "A collision rejects a specified table exactly. Only an explicit table with certified absence of all such collisions yields a counterexample."
  },
  {
    "idea": "n=36: build a free inversion-digit color table backward from the increasing-message swaps, then assign physical slots.",
    "why": "This merges the free-digit proposals. It excludes the known collision before search and offers an exact balance test costing only a cyclic polynomial product, rather than a scan of 34! messages.",
    "compute": "Choose 561 distinct nonzero residues p[b,r] modulo 630 for 1≤r<b≤34. Set A_b(0)=0 and A_b(r)=p[b,r]−Σ_{j=b−r+1}^{b−1}p[j,1]. Then swapping b−r and b in the increasing word gives color p[b,r] under c(m)=Σ_b A_b(d_b), where d_b counts smaller symbols to the right. Require every coefficient of ∏_b Σ_{r=0}^{b−1} z^{A_b(r)} modulo z⁶³⁰−1 to equal 34!/630: the transposition matrix on slot pairs has diagonal 562 and off-diagonal row sum 68, so coverage forces uniform slot counts.",
    "progress_signal": "For a balanced table, seek a bijection from colors to slot pairs. Certify the table and bijection by ruling out an odd target with two selected neighbors. Passing the 562-color identity neighborhood and the balance test is not sufficient."
  },
  {
    "idea": "n=25: search digit weights for a square-slope affine transversal, testing slopes before translations.",
    "why": "This retains the useful 300-element affine group without reusing any of the six failed selectors. A weight table is much smaller than an independent phase variable for every affine coset.",
    "compute": "For Q the square-slope affine group, normalize each even xQ to r_C whose last two images are (0,1) or (0,ν) for fixed nonsquare ν. Rotate the first 23 entries to put their least entry first for digit computation only. Select r_C b_C, where b_C is the ordered product of Q-valued weights indexed by digit position and value. For odd g write tg=r_C a_t. Require each slope among a_t⁻¹b_C exactly 25 times, then require distinct translations within each slope.",
    "progress_signal": "A failed slope count rejects weights without solving for translations. Explicit weights and a checkable exclusion of two equal offsets in any odd row certify the transversal."
  },
  {
    "idea": "n=25: as a high-cost fallback, use independent affine phases with left AGL(4,2) symmetry.",
    "why": "This removes the digit-weight restriction but imposes a different left symmetry. With K=AGL(4,2) on sixteen labels and Q the square-slope group on F₂₅, support separation makes the K–Q double cosets free. The cost is 23!/322,560 phase variables per parity.",
    "compute": "For each even KeQ choose h_e∈Q and include Keh_e. For odd representative g write tg=k_t e_t a_t uniquely. Using N for all translations and M for translations by F₅, first require the offsets a_t⁻¹h_{e_t} to occupy each of the twelve N-cosets 25 times, then each of the sixty M-cosets five times, then each point of Q once.",
    "progress_signal": "Only the final all-distinct check on every odd row certifies coverage. For any passing even set E above, E∪E(1 2) gives the full complement. None is presently supplied, so the evidence remains consistent with the conjecture."
  }
]
