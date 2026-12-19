REPORT:

**The dyadic lift hypothesis is ruled out.** Every proposed length-35 sequence has \(N_{20}\ge720\), regardless of the upper bits or which residue is doubled. This excludes the family, not the parameter triple \((4,5,5)\) or Conjecture 1.1.

| Affine dimension | Frame-normalized supports | Double placements tested | Minimum usable octets | Minimum six-subsets per required XOR | Guaranteed indexed \(N_{20}\) |
|---|---:|---:|---:|---:|---:|
| 5 | 7,183 | 86,196 | 15 | 8 | \(\ge720\) |
| 4 | 25 | 300 | 13 | 24 | \(\ge1,872\) |

These dimensions exhaust the possibilities: an affine 3-space contains only eight residues. The enumeration fixed an affine frame, chose all but the last residue, and forced the last by total XOR zero. Affine normalization preserves 20-term zero sums because the binary basis change lifts to an automorphism modulo 4 and \(20\) is divisible by 4.

The certificate uses **eight single copies and six pairs**. A usable octet has residue XOR zero, so its lifted sum is \(2w\). In dimension 4, usability also requires the fifth coordinate of \(2w\) to vanish; all \(2^{12}\) fifth-coordinate upper-bit patterns were checked. For every usable octet and every possible \(w\), the enumeration counted six-subsets avoiding the double whose residue XOR is \(w\). Taking two copies at each of those six indices cancels \(2w\). Distinct octet/six-subset choices give distinct multiplicity vectors: the odd counts recover the octet, and the counts of at least two recover the six-subset. Each vector has at least six indexed realizations, giving the bounds in the table.

As an independent check, encode each five-bit vector by its binary integer and take \(g_i=a_i+2b_i\) coordinatewise, with
\(a=(0,1,2,4,8,16,3,5,9,18,28,30)\) and
\(b=(0,0,0,0,0,0,3,9,29,31,15,13)\).
With index \(0\) doubled and all others tripled, a direct indexed subsequence DP gives **\(N_{20}=3,257,022\)**.
