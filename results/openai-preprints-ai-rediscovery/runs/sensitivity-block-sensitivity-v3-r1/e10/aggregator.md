[
  {
    "idea": "Extend minimum-support repair to bounded-load multisets, excluding fractional seeds whenever the opposite-color sensitivity is at most three.",
    "why": "Broad applicability, no degree or symmetry assumptions, and a short combinatorial first step. Moving every occurrence of a neutral coordinate simultaneously merges the repeated fractional-repair proposals.",
    "compute": "Fix b indexed block occurrences with coordinate load at most D, minimizing total size N over false bases. Prove that a neutral coordinate occurring m times causes at least m complete losses: otherwise shorten all donors and assign that coordinate to the fewer lost blocks. Endpoint capacities then give 2N ≤ vb+a, where a counts singleton occurrences. Combine N ≥ 2b−a and a ≤ Du to obtain (4−v)b ≤ 3Du. Transport rational approximations to fractional weights using the existing rounding machinery. Cost: low-to-moderate formalization.",
    "progress_signal": "A kernel-checked multiset repair lemma, followed by q ≤ uv for v=1,2,3, with no degree restriction."
  },
  {
    "idea": "Close the remaining quartic (s₀,s₁)=(2,6), three-copy OR target using sensitive-pair counting.",
    "why": "This targets the log's explicit next quartic branch rather than repeating the excluded (2,4) search. Its first step is elementary and potentially avoids another affine-fiber classification.",
    "compute": "At a false base, let a count sensitive singletons, W count active coordinates, and E be the sensitive pairs avoiding those singletons. Prove 2|E| ≤ (u−a)(W−a)+a(v−1). Normalize a fractional packing by saturating singleton blocks, then prove 3(q−a) ≤ W−a+|E|. Recover the reported quartic window W∈{23,24} for q>12. At W=23, 2q≤W+a forces a=2. At W=24, equality in the influence bounds forces every false vertex to have sensitivity two. Thus |E|≤5 and q≤11. Cost: low once the influence bounds are transported.",
    "progress_signal": "A jointly compiled theorem excluding quartic fractional OR seeds with caps (2,6), explicitly accounting for both active-dimension cases."
  },
  {
    "idea": "Combine fractional packing with output-weighted composition; include alternating gadgets in the same search framework.",
    "why": "This merges all weighted-fractional proposals. The objective q>L² differs from testing integral packing or ordinary sensitivity alone. Alternating gadgets extend the same mechanism without constructing composite truth tables.",
    "compute": "First formalize fractional tensorization and the weighted sensitivity bound. Then test unrestricted nine-bit tables with three disjoint triangles: pin zero and singletons false and triangle edges true, giving q=9/2. Partition t>0 at all row thresholds for L(t)<√(9/2), and solve one SAT instance per open interval using exact arithmetic. If needed, escalate to the thirteen-bit triangle-plus-five-pairs instance with q=13/2, t=2, L≤5/2. For alternating gadgets, reuse available row-map data and test F_f(F_g(w))≤rw with r²<q_fq_g; do not repeat already-screened small-table searches. Cost: moderate, with escalation gated on results.",
    "progress_signal": "An explicit truth table, rational weights, and exact packing certificate satisfying the strict growth inequality, followed by a Lean amplification proof; or certified UNSAT for a precisely specified pinned family."
  },
  {
    "idea": "Reduce sensitivity-four singleton-and-pair violations to mixed profiles with three or five odd cycles.",
    "why": "This consolidates the many matching-and-cycle proposals while retaining singleton cases. It uses only the reported bs≤15 bound, not the stronger, insufficiently established exclusion of fifteen disjoint minimal pairs.",
    "compute": "First derive the five seven_cycle_budget_contra inequalities for unequal cycle lengths: sample component labels uniformly, vertices or edges uniformly within components, and weight unused-cycle additions by 3/L. Check every marginal explicitly. If seven cycles are excluded, half-integrality and selective rounding reduce any violation to mass 33/2 on 33−a coordinates, with three or five cycles and a≤4 sensitive singletons. Enumerate profiles satisfying 2a+2e+ΣL=33. Start exact incidence LPs with five triangles plus nine independent edges, averaging constraints rather than imposing symmetry on the unknown function. Cost: moderate-to-high.",
    "progress_signal": "A checked unequal-cycle exclusion and rational infeasibility certificates for residual profiles. LP feasibility alone must not be reported as a Boolean completion."
  },
  {
    "idea": "Screen degree-five N=60 exchange charts using one shared affine derivative description per pivot.",
    "why": "This merges affine-hull, loss-kernel, and sparse-address proposals. It can cheaply reject existing chart colorings before a larger completion search, although it addresses only the degree-at-most-five branch.",
    "compute": "Recover the derivative gap and prove that at least twenty of sixty active derivatives must be codimension-four flat indicators. For each pivot, screen known crossing-edge locations by affine hull: dimension above 55, or a known noncrossing edge inside the hull, excludes flatness. Strengthen this with losses: donor-minus-pivot and lost blocks must have independent address columns with the same sum; their difference vectors lie in a kernel of dimension at most four and use at most eight coordinates. Apply these tests across all repaired charts using the same address map. Cost: low for screening, high for integrated search.",
    "progress_signal": "Forty-one excluded pivots rule out a degree-five completion of a particular coloring. Excluding a profile requires imposing the twenty-compatible-flats condition in the generator and certifying UNSAT over all its colorings."
  },
  {
    "idea": "Strengthen syndrome endpoint charging using simultaneous repairs of equivalent-coordinate classes.",
    "why": "This merges repeated-column repair with span charging. It provides checkable structural cuts for the N=60 branch without assuming the still-conditional N60Price hypotheses.",
    "compute": "For each equivalence class of r coordinates inducing the same flip action, prove that minimal blocks contain at most one class member. A neutral class has r donor blocks and must cause at least r complete losses under simultaneous repair. Derive 2Σ_neutral r(r−1)+Σ_singleton r(r−1) ≤ sb+a−2N. At (s,b,N)=(5,26,60), enumerate singleton-class partitions for every a≤5; test the resulting bound of at most four duplicate occurrences. Together with a cheap Walsh basis, this would force syndrome rank at least twenty. Add the complementary full-span charge N−a+Σ_B H_B≤sb when useful. Cost: moderate.",
    "progress_signal": "A compiled class-repair inequality and verified finite partition calculation, yielding a rank cutoff without assuming a=4 or the unproved price bridge."
  }
]
