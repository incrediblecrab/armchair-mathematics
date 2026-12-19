[
  {
    "idea": "Search dense patterns B whose small complement D has several translates covering the same pair.",
    "why": "There is a sharp nonprincipal seed: in Z/7, take D={0,1,3} and B its complement. Every pair lies in a translate of D because D−D=Z/7. Thus all eight sets missing at most one point form a valid family, exactly tying 2^(7−|B|)=8. Repeated pair coverage might allow larger collections of missing sets.",
    "compute": "For n in {13,14,15,21} and |D| in {4,5}, enumerate D up to affine equivalence. Write members as complements of holes X. Anchor a two-point hole e={0,a}; every compatible X is a subset of some D+t containing e, giving at most |D|·2^|D| candidates. Join X,Y when X∪Y lies in any translate of D. Search for a clique of size 2^|D|+1. The anchor loses no possible winner: holes can be closed downward, and a family of only empty or singleton holes has size at most |D|(|D|−1)+2, by the difference bound.",
    "progress_signal": "Return D, the hole masks, and a covering shift for every pairwise union, including self-pairs. A clique of size 2^|D| is only a tie; one additional mask refutes the general density conjecture, not the interval theorem or the historical attribution."
  },
  {
    "idea": "Look for a profitable exchange between two families defined by fixed translates, using an exact matching test.",
    "why": "All outsiders containing a second translate T are mutually compatible. Adding them beats the family of sets containing B precisely when fewer old members must be removed than new members are added. Hall deficiency detects that trade without guessing which sets to exchange.",
    "compute": "For n in {13,15,17,19}, take non-interval-equivalent B of size 4 or 5 and T=B+t distinct from B. Use support U=B∪T; also try adjoining the missing points of any third translate that adds at most two points. On U, let L be the traces containing B but not T, and R those containing T but not B. Join opposite traces when their intersection contains no translate of B. The sides have equal size. Compute a maximum matching; if it is not perfect, extract H⊆R with |N(H)|<|H|.",
    "progress_signal": "Output B,T,U,H,N(H). Keep all traces containing B except N(H), add H, and leave coordinates outside U free. The exact gain over 2^(n−|B|) is (|H|−|N(H)|)·2^(n−|U|). A perfect matching rules out every exchange on that support using those two translates."
  },
  {
    "idea": "Use the seven lines of the Fano plane to prescribe which translate each pair of generators shares.",
    "why": "This mechanism needs no globally shared translate. On seven distinct shift labels A, let M_L be the union of B+a over the three labels a on line L. Any two generators share a translate because their lines meet. The template can tie the bound: in Z/14 take B to be all even residues plus 1, and A the even shifts. All even residues are then forced, and exactly 64 of the 128 odd-coordinate traces contain a Fano line, giving 64=2^(14−8) members.",
    "compute": "For n in {14,17,19}, enumerate affine representatives of noninterval B with 4≤|B|≤7. Form A from 0 and six of the eight nonzero shifts with largest |B∩(B+a)|, breaking ties by residue. Try all 30 distinct Fano line systems on each A. Discard a system if the sum of its seven generator-filter sizes is already at most 2^(n−|B|); otherwise count their union by exact inclusion–exclusion over the 127 nonempty line subsets.",
    "progress_signal": "Record B, the seven labelled lines, and the integer union count. Line intersections certify compatibility independently of the count. Only a count strictly above 2^(n−|B|) is a counterexample; configurations surviving the preliminary sum but tying after inclusion–exclusion are not."
  }
]
