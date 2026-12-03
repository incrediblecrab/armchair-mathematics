REPORT:

**No strict counterexample.** The maximum of \((2^b-1)|I|-|N(I)|\) is **exactly zero** for every \(B\) at \(n\le 27\), and for every cyclic order when \(c=n-|B|\le 9\). The fixed-translate star attains zero. These results support the conjectured density \(2^{-b}\) in those ranges, not in general.

**The two-fiber lift has an exact limitation.** Let \(\alpha(B)\) be the largest size of a \(B\)-translate-intersecting family in the *original* group. Then
\[
\max_{I\ne\varnothing}\bigl((2^b-1)|I|-|N(I)|\bigr)=2^b\alpha(B)-2^n.
\]
To see why, put \(R=2^G\setminus(I\cup N(I))\). Partition \(R\) by restriction to \(B\), and adjoin its largest cell to \(I\). Every pair in the resulting family agrees on some translate of \(B\): pairs in the cell agree on \(B\), and pairs involving \(I\) share a translate. Coordinate up-compression preserves this agreement property. In the resulting upset, compare \(A\) with \(D\cup(G\setminus A)\): their agreement set is exactly \(A\cap D\). Thus \(\alpha(B)\ge |I|+|R|/2^b\). Conversely, a maximum translate-intersecting \(I\) has \(R=\varnothing\), giving equality. **A positive lift therefore requires a counterexample already in the base group.**

The finite scan at orders 23–27 covered **661,004 affine classes with \(b\ge4,\ c\ge8\)**. Of these, 84 survived the initial bounds; 45 independently rank-verified binary codes closed all 84, since a code also certifies the complementary orientation. For the all-orders \(c=9\) result, the prime-order search closed all 1,397 surviving template/signature cases. In the odd-composite search, all 323 remaining affine classes above order 27 were ruled out by counting the distinct holes compatible with a compulsory largest hole. Even orders reduce to the half-order quotient by taking parities on antipodal pairs.

**One reproducible certificate:** at \(n=25\), take \(B=\{0,1,5,10,15,20\}\). Assign positions \(0,\ldots,24\) the following six-bit columns, written as integers:
```text
22 12 60 50 56 39 14 61 53 61 45 16 44 9 51 25 38 22 55 15 42 31 20 38 8
```
The six columns on each of the 25 translates have binary rank six. Hence distinct subsets in one row-code coset disagree somewhere on **every** translate of \(B\). Each coset meeting \(I\) therefore contributes 63 distinct members to \(N(I)\). The star gives \(|I|=524{,}288\) and \(|N(I)|=33{,}030{,}144=63|I|\): an exact tie, not a win.

The hypothesis is ruled out on the tested ranges. If a counterexample exists, one of **least cyclic order** must have odd \(n\ge29\) and \(n-|B|\ge10\).
