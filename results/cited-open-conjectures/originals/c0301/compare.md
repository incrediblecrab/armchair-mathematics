{
  "found": true,
  "label": "Conjecture 2.1",
  "original_statement": "Conjecture 2.1. Let ℓ ≥ 2 and k0 , k1 , . . . , kℓ ∈ N0 , k = k0 + · · ·+ kℓ > 0. Then the\ngenerating function for (k0 , k1 , . . . , kℓ−1 , kℓ )odd -admissible colored partitions can be\nexpresed as an infinite periodic product with modulus 2ℓ + 2k.",
  "hypotheses": [
    "We write a partition of positive integer n in terms of frequencies fj —the number of occurrences of the part j in the partition",
    "Let N1 , . . . , Nr , r ≥ 2, be non-empty subsets of the set of positive integers N and let N be the multiset\n(1.4)                               N = N1 ∪ · · · ∪ Nr .",
    "If a positive integer a appears in several subsets Ni , then a appears in the multiset N several times. To see these elements in N as different, for each positive integer a we may “color” a ∈ Nj with a “color” j by writting aj = (a, j) ∈ Nj × {j}, and then write (1.4) in terms of sets as\n\n(1.5)              N = (N1 × {1}) ∪ · · · ∪ (Nr × {r}) ⊂ N × {1, . . . , r}.",
    "We say that elements in the multiset N appear in r colors. In this note a colored partition of positive integer n on the multiset N is\n                                        X\n(1.6)                              n=       fa · a.\n                                                a∈N\n\nIt is clear that fa = 0 for all but finitely many a ∈ N and that the partition (1.6) is determined by its “sequence” of frequencies (fa | a ∈ N ).",
    "with odd number of rows w such that the first and the last row consist of even positive integers.",
    "Let N = N5odd be the colored array of natural numbers with 5 rows\n                            21         41          61          81\n                      11          31         51          71\n(2.1)                       22         42          62          82    ... .\n                      12          32         52          72\n                            23         43          63          83\nN is a multiset composed of 2 copies of N and an additional copy of 2N, but its elements are arranged in such a way that in the first row are even numbers and that numbers increase by one going to the right on any diagonal.",
    "We consider colored partitions\n                                     X\n(2.2)                             n=      fa · a,\n                                             a∈N\n\nwhere fa is the frequency of the part a ∈ N in the colored partition (2.2) of n. It is clear that fa = 0 for all but finitely many a ∈ N and that the colored partition (2.2) is determined by its array F of frequencies\n                            f21             f41          f61          f81\n                      f11          f31             f51         f71\n(2.3)          F=           f22             f42          f62          f82    ... .\n                      f12          f32             f52         f72\n                            f23             f43          f63         f83",
    "We say that two elements in the array F are adjacent if they are simultaneously on two adjacent rows and two adjacent diagonals.",
    "We say that the set1 {a1 , a2 , a3 , . . . } is a downward path Z in the array F if ai is in the i-th row and if (ai , ai+1 ) is a pair of two adjacent elements for all i.",
    "1or the sequence",
    "Let k be a positive integer. We say that the frequency array F satisfies level k difference conditions if\n                     X\n(2.4)                    m ≤ k for all downward paths Z in F .\n                     m∈Z",
    "Let k0 , k1 , k2 , k3 ∈ N0 , k = k0 + k1 + k2 + k3 > 0. We say that an array of frequencies F is (k0 , k1 , k2 , k3 )odd -admissible if the extended array of frequencies\n(2.5)\n                                  k3         f21          f41       f61         f81\n                             k2         f11         f31         f51       f71\n    F (k0 ,k1 ,k2 ,k3 )odd =       0         f22          f42       f62         f82 . . .\n                             k1         f12         f32         f52       f72\n                                  k0         f23          f43       f63         f83",
    "satisfies the level k difference conditions, that is\n              X\n(2.6)              m ≤ k for all downward paths Z in F (k0 ,k1 ,k2 ,k3 )odd .\n               m∈Z",
    "We say that colored partitions (2.2) with (k0 , k1 , k2 , k3 )odd -admissible arrays of frequencies (2.3) are (k0 , k1 , k2 , k3 )odd -admissible colored partitions.",
    "Up till now we discussed the colored array of natural numbes N = N5odd with 5 rows, but all the notions can be extended to arrays Nwodd with w = 2ℓ − 1 rows for ℓ = 2, 3, 4, . . . with initial “imaginary frequences” being (from the bottom row to the top row):\n• (k0 , k1 , k2 )odd = [k0 , k1 , k2 ] for ℓ = 2, w = 3,\n• (k0 , k1 , k2 , k3 )odd = [k0 , k1 , 0, k2 , k3 ] for ℓ = 3, w = 5,\n• (k0 , k1 , k2 , k3 , k4 )odd = [k0 , k1 , 0, k2 , 0, k3 , k4 ] for ℓ = 4, w = 7,\n• ...\n• (k0 , k1 , . . . , kℓ−1 , kℓ )odd = [k0 , k1 , 0, k2 , 0, k3 , 0, . . . , 0, kℓ−1 , kℓ ] for ℓ ≥ 5.",
    "We say that colored partitions (2.2) on N = N2ℓ−1 with (k0 , k1 , . . . , kℓ−1 , kℓ )odd -admissible arrays of frequencies (2.3) are (k0 , k1 , . . . , kℓ−1 , kℓ )odd -admissible colored partitions.",
    "Let ℓ ≥ 2 and k0 , k1 , . . . , kℓ ∈ N0 , k = k0 + · · ·+ kℓ > 0.",
    "the number an of (k0 , k1 , . . . , kℓ−1 , kℓ )odd -admissible colored partitions of n",
    "Note that the generating function for colored partitions (1.6) is the infinite periodic product with modulus 10:\n                                     Y\n(1.7)                                            (1 − q j )−1 .\n                               j≡1,2,2,4,5,6,8,8,9   mod 10",
    "“[1, 0, 0] product: [2, 3, 4] mod 6” means that the conjectured generating function for (1, 0, 0)odd-admissible colored partitions is\n                                              Y           1\n                                                       (1 − q j )\n                                       j≡2,3,4    mod 6",
    "“[0, 1, 0] product: [1,2,-3,4,5] mod 6” means that the conjectured generating function for (0, 1, 0)odd-admissible colored partitions is\n                                Q\n                                              (1 − q j )\n                              Q j≡3 mod 6                j\n                                                           .\n                                j≡1,2,4,5 mod 6 (1 − q )"
  ],
  "differences": [
    {
      "what": "(A) specifies a particular theta product, using the tail sums λ_i = k_i + ⋯ + k_n. (B) conjectures only the existence of a periodic product of the stated modulus; it gives candidate exponents for examples, not a formula for all tuples.",
      "matters": true,
      "why": "Even for n ≥ 2 and k > 0, a coefficient could disagree with the proposed right-hand side while the generating function has different exponents periodic modulo 2k+2n. To refute (B) on that tuple one must rule out every product of that modulus, not just this one."
    },
    {
      "what": "(A) allows n = 1 and assigns its single boundary vertex k_0+k_1. (B) starts at ℓ = 2, with three rows.",
      "matters": true,
      "why": "A failure confined to the one-row extension would be outside the original domain."
    },
    {
      "what": "(A) allows k = 0. (B) requires k > 0.",
      "matters": true,
      "why": "A failure at the all-zero tuple, the only tuple of level zero, would be outside the original domain. Individual zero entries at positive level are allowed by both."
    },
    {
      "what": "(A)'s rank n is (B)'s ℓ; (B)'s partitioned integer n is (A)'s N = |λ|. (A) fixes k and asks that the tuple sum to k, whereas (B) defines k as that sum.",
      "matters": false,
      "why": "On the common range these quantify over the same tuples and count partitions by the same weight in one variable q. The empty partition gives the constant term 1 implicit in (B)'s products."
    },
    {
      "what": "(A) labels colours by rows, omits forbidden parity cells, and indexes boundary cells by sizes 0 and −1. (B) uses coloured copies of integers, staggered rows, and bottom-to-top imaginary frequencies.",
      "matters": false,
      "why": "Numbering (B)'s rows from the bottom gives exactly (A)'s allowed size-colour pairs and boundary labels. Reversing a downward path gives one entry per row with successive size indices differing by one, preserving the sum, including at the boundary. In particular, the five-row boundary [0,0,1,0,0] discussed in Remark 2.2 is not of the required form [k_0,k_1,0,k_2,k_3]; it is not an exception to Conjecture 2.1."
    },
    {
      "what": "(A)'s sentence naming the set 𝒟 says “(b)” rather than “(b’)”.",
      "matters": false,
      "why": "The supplied parity, boundary and admissibility definitions specify (b’), which is (B)'s class on the common range. No separate type (b) is defined in (A); computing with some other class would not test the stated identity for these arrays."
    },
    {
      "what": "(A) writes products in Pochhammer and theta notation; (B) uses Euler factors indexed by residue classes.",
      "matters": false,
      "why": "The notation itself changes neither the modulus nor the normalization. With M = 2k+2n even, (A)'s factors expand with exponents periodic modulo M. (B)'s repeated residues encode multiplicities and its negative entries encode numerator factors. It is the choice of exponents, not their notation, that strengthens (A)."
    }
  ],
  "corrected_statement": "Let n ≥ 2 and let k_0,…,k_n be nonnegative integers with k := k_0+⋯+k_n > 0. Put M := 2k+2n. For the admissible type (b′) partitions there exist integers e_1,…,e_M, depending on the tuple, such that \\(\\displaystyle \\sum_{\\lambda\\in\\mathcal D_{k_0,\\ldots,k_n}}q^{|\\lambda|}=\\prod_{r=1}^{M}(q^r;q^M)_\\infty^{-e_r}.\\)"
}
