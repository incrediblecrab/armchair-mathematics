REPORT:

**Both quoted questions have negative answers.** Form \(T=S(15,12,2,1)\) by attaching four disjoint paths of those edge lengths to a common hub. It has 31 vertices. The hub is the unique degree-four vertex, and only the length-one arm gives it a leaf neighbor. The exact computation gives \([e_{(3,2^{14})}]X_T=\mathbf{7}\).

**CPET certificate.** In a partition without singletons, no leaf edge can be cut. The two-vertex arm therefore either stays with the hub or detaches as one block of size 2. Reading from the tip of the 12-arm to the tip of the 15-arm, the remaining tree is a path of connected bundles with weights \(1^{12},h,1^{15}\), where \(h=4\) if the arm stays and \(h=2\) if it detaches.

Let \(D\) be the prefix sums of these weights, including zero. Initialize \(C_0(\varnothing)=1\), with all other counts zero. For each \(j\in D\) in increasing order and each \(i\in D\) with \(i\le j-2\), update
\[
C_j(\mu\uplus\{j-i\})\mathrel{+}=C_i(\mu).
\]
The last block runs from boundary \(i\) to boundary \(j\), so this counts each cut partition exactly once. Combining the two terminal tables, appending a part 2 in the detached case, realizes **all 1,238 of the 1,238** integer partitions of 31 without singletons; exactly five require detachment. For a type with singletons and a larger part, absorb the singletons into that part, realize the enlarged type, then peel one leaf at a time from the enlarged block. Its remainder stays connected. The all-singleton type is automatic.

**Coefficient certificate.** By Theorem 4.1 with \(k=14\), a cut partition contributes zero unless it has one odd block of size \(d\ge3\) and \(r\) even blocks, in which case it contributes \(d(-2)^r\). Summing those weights with the table multiplicities gives \(-11\) for the attached case and \(-9\) for the detached remainder *before* restoring its separate size-2 block. That block supplies one more factor of \(-2\), giving
\[
[e_{(3,2^{14})}]X_T=-11+(-2)(-9)=7>0.
\]
