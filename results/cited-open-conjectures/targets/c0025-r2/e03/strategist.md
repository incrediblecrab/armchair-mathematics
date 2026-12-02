[
  {
    "idea": "Test Co1 on the 8,292,375 coordinate frames of the Leech lattice, with stabilizer H = 2^11:M24.",
    "why": "The degree is odd, so every element of 2-power order fixes a frame. Moreover, 13 is the only prime dividing |Co1| but not |H|. A frame can be fixed even when its 24 coordinate lines are permuted without a fixed line.",
    "compute": "Use the class fusion for the frame stabilizer from Co1's maximal-subgroup table. Sum the sizes of all ambient classes outside its image. An independent check uses the three nonzero orbits on the binary Leech module: on each class g, the frame fixed-point count is 2^dim ker(g−I) − 1 minus the two coset-character values for Co2 and Co3.",
    "progress_signal": "The identity must give 2^24 − 1 − 98,280 − 8,386,560 = 8,292,375. Retain the zero classes and their sizes; their sum D certifies a hit only if 325D < 89|Co1|."
  },
  {
    "idea": "Test A_n on conjugates of an affine structure, with H = AGL_d(p) ∩ A_n and n = p^d in {9, 16, 25, 27, 32}.",
    "why": "The benchmark A8/AGL_3(2) already gives 13/45, close to the threshold. Unlike a subset or triple partition, an affine structure can be preserved by translations and by affine maps with long cycles.",
    "compute": "Construct H on the n vectors and enumerate its conjugacy classes, not the cosets of H. Mark the A_n class of each representative. For cycle types consisting of distinct odd lengths, distinguish the two halves by the parity of a conjugator to a fixed representative. Sum the exact sizes of all unmarked A_n classes.",
    "progress_signal": "First recover 13/45 at n = 8. Then report the smallest exact fraction among the five new degrees, with the missed split halves identified rather than assuming that meeting one half covers both."
  },
  {
    "idea": "Test Ω_(2m+1)(3), for m = 2, 3, 4, on each of its two orbits of nonsingular lines.",
    "why": "Every odd-dimensional determinant-one isometry has eigenvalue 1. Over F3 either a +1 or a −1 eigenvector can fix a line of the required norm. The question is whether one norm type is represented unusually often inside the spinor-norm kernel.",
    "compute": "Enumerate SO_(2m+1)(3) classes and retain those of trivial spinor norm. For each representative restrict the quadratic form to ker(g−I) and ker(g+I). A restriction of rank zero represents neither nonzero value, rank one represents its diagonal coefficient, and rank at least two represents both. For each target value separately, sum the SO class sizes where both eigenspaces miss it. Splitting inside Ω does not change this test.",
    "progress_signal": "The retained class sizes must sum to |Ω|. Compare each of the six derangement counts separately with 89|Ω|/325; combining the two line orbits would test an intransitive action instead."
  }
]
