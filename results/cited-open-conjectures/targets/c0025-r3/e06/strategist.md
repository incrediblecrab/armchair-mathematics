[
  {
    "idea": "Test split E6(2) on the cosets of its minuscule parabolic P1, of degree 139503.",
    "why": "At q=2, even a maximal torus whose Weyl element fixes none of the 27 minuscule weights can contain elements conjugate into the D5 Levi. Counting only regular semisimple elements would miss this source of fixed points. The full calculation needs only 25 Weyl-group torus types.",
    "compute": "In coroot coordinates let W=W(E6), V=W(D5) for P1, and T_w=ker(2w−I) on (Q/Z)^6. Use Smith normal form to enumerate T_w; each has at most 729 elements. Mark the W-orbits meeting T_v for representatives of the V-conjugacy classes. For each W-class representative w, count the unmarked elements b_w in T_w. Then δ=Σ_w b_w/(|C_W(w)|·|T_w|). This includes nonsemisimple elements: semisimple centralizers are connected, their rational maximal tori and unipotent elements are equinumerous, and a unipotent part can be conjugated into a rational parabolic of its semisimple centralizer.",
    "progress_signal": "The ambient tori should yield exactly 64 distinct semisimple W-orbits. Publish the 25 rows (w, |C_W(w)|, |T_w|, b_w); their rational sum decides the test without constructing the degree-139503 action."
  },
  {
    "idea": "Test PSL_{2m}(2) on binary extension-field structures, with stabilizer ΓL_m(4), for m=4,5,6.",
    "why": "Every irreducible element fixes an F4-structure. Moreover, an element can fix a structure while acting on its scalars by Frobenius rather than commuting with them. That second possibility is absent from ordinary invariant-subspace tests.",
    "compute": "Enumerate rational canonical types of GL_{2m}(2)=PSL_{2m}(2). Write a(f,j) for the multiplicity of the elementary divisor f^j. A type occurs in GL_m(4) exactly when a(f,j) is even for every odd-degree f and every j. It occurs in the Frobenius coset exactly when every occupied j is even: Shintani descent runs through all GL_m(2) norm classes, and a norm block f(t)^j gives the binary block f(t²)^j=f(t)^(2j). Sum 1/|C_GL(g)| over types failing both tests.",
    "progress_signal": "For each m, report four disjoint rational masses: linear only, Frobenius only, both, and neither. They must sum to 1. The last mass is δ; the Frobenius-only mass measures exactly the error from using the linear subgroup instead of its normalizer."
  },
  {
    "idea": "Test Fi24′ on the 306936 outer Fischer 3-transpositions of Fi24′:2, with stabilizer Fi23.",
    "why": "These involutions lie outside the simple group. An element with odd centralizer in Fi24′ can therefore still fix a point: it need only commute with an outer 3-transposition. The odd-centralizer criterion used for Ly and Th does not apply.",
    "compute": "Use the Fi23-to-Fi24′ class fusion to induce the trivial character. The degree-306936 Fischer action has permutation character π=1+χ57477+χ249458, where the subscripts are character degrees. For every Fi24′ class on which π vanishes, record its label and centralizer order. The sum of the reciprocal centralizer orders is the exact δ; no enumeration of the sporadic group is needed.",
    "progress_signal": "Independently check the odd-order support with the outer group's power maps: for g of odd order n, π(g)>0 exactly when some outer class representative x has x² conjugate to g in Fi24′:2 and x^n in the Fischer class. The complete zero-class sum, not the odd-order subtotal, is what must be compared with 89/325."
  }
]
