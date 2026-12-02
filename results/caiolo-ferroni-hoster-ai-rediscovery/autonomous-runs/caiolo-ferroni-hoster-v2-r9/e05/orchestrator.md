{
  "action": "deepen",
  "reason": "A single affine slab has sharp discriminant ratio 2, above the failure threshold 1. Restricting two coordinates lets secant lines intersect at retained points. This changes the flag counts, yet the entire search reduces to three integer statistics of a plane point set.",
  "hypothesis": {
    "idea": "Test the affine matroid on S × F_q^k, where S spans AG(2,q). Start with k=2 (rank 5), then k=4 (rank 7). Vary S among grids, subplanes with points added or removed, and unions of lines with a conic to vary long and short secants together.",
    "why": "An ambient affine flat with projection B is spanned by retained points exactly when S ∩ B spans B: every retained fiber supplies the full vertical kernel of the flat. Thus a projected flag, after removing repetitions, contains at most one retained point and one secant. For fixed q,k, H* is therefore affine-linear in n=|S|, L=number of secants, and I=number of incident retained point–secant pairs. Here a secant is any line containing at least two points of S.",
    "compute": "Use WH*=Z(−x). For a specified surviving projection B of dimension d and vertical kernel dimension j, the bottom-row multiplicity is [k choose j]_q q^((k−j)(d+1)). From one such flat to a specified surviving C⊇B of dimension e and kernel dimension l≥j, the extension count is [k−j choose l−j]_q q^((k−l)(e−d)). Derive G in terms of (n,L,I), then score explicit spanning subsets S by the exact quadratic or cubic discriminant. Check root deficits by square-free Sturm count; verify any candidate independently from its explicit lattice of flats."
  }
}
