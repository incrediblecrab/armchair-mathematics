REPORT:

**The degree-4,060 Rudvalis action is not a counterexample.** For \(G=\mathrm{Ru}\) acting on the cosets of the full \(H={}^2F_4(2)\), the exact count is
\[
D=83,594,796,480,\qquad |G|=145,926,144,000,\qquad
\delta=\frac{2,232,767}{3,897,600}.
\]
Thus \(325D-89|G|=\mathbf{14,180,882,040,000}>0\). In fact, the derangements of orders \(10,15,20,24\) alone have proportion \(1/20+1/15+2/20+2/24=3/10>89/325\).

The permutation computation found the following **17 zero-fixed-point classes**. Each size is for one class, not the whole row.

| Ru class or classes | \(\lvert C_G(g)\rvert\) | Size of each class |
|---|---:|---:|
| 2B | 116,480 | 1,252,800 |
| 5B | 300 | 486,420,480 |
| 7A | 28 | 5,211,648,000 |
| 10B | 20 | 7,296,307,200 |
| 14A, 14B, 14C | 28 | 5,211,648,000 |
| 15A | 15 | 9,728,409,600 |
| Both order-20 classes with \(\lvert C_G(g^5)\rvert=3,840\) | 20 | 7,296,307,200 |
| 24A, 24B | 24 | 6,080,256,000 |
| 26A, 26B, 26C | 52 | 2,806,272,000 |
| 29A, 29B | 29 | 5,031,936,000 |

The fifth-power test distinguishes the order-20 classes without guessing their ATLAS suffixes. All three have centralizer 20, but their fifth powers fix either 20 points (centralizer 3,840) or 32 points (centralizer 7,680). Since \(\mathrm{fix}(g)\equiv\mathrm{fix}(g^5)\pmod5\), the two derangement classes have the former fifth power; the remaining class fixes two points.

**Completeness was checked independently of class sampling.** The full point stabilizer has suborbits \(1+1755+2304\). Write \(F(h)=\mathrm{fix}(h)\), and let \(K_1,K_2\) stabilize representatives of the two nontrivial suborbits. Double-counting fixed points gives
\[
\delta=\mathbb E_H[(F-1)/F]
      =\mathbb E_{K_1}[1/F]+\mathbb E_{K_2}[1/F].
\]
Exact enumeration of these stabilizers, of orders 20,480 and 15,600, gave the same \(D\) as the class sum. The graph eigenspaces give \(\pi=1+\chi_{783}+\chi_{3276}\). The final rank assertion in the run failed because its identity row recorded **one** fixed point instead of **4,060**; correcting that entry gives \(\sum_C |C|\pi(C)^2=437,778,432,000=3|G|\), without changing any zero class.

For reproduction from the **stored fusion** rather than the permutation construction, this GAP/CTblLib calculation prints the literal library labels and sizes. It selects \(H\) by index so it cannot silently use the derived subgroup. GAP was unavailable in the run above.

```gap
g := CharacterTable("Ru");;
h := First(List(Maxes(g), CharacterTable),
           t -> t <> fail and 4060 * Size(t) = Size(g));;
f := GetFusionMap(h,g);;
s := SizesConjugacyClasses(g);; b := SizesConjugacyClasses(h);;
pi := ClassFunction(g, List([1..Length(s)], i ->
    4060 * Sum(Filtered([1..Length(f)], j -> f[j]=i), j -> b[j]) / s[i]));;
irr := Filtered(Irr(g), x -> ScalarProduct(g,x,pi) <> 0);;
Assert(0, SortedList(List(irr,x->x[1]))=[1,783,3276] and Sum(irr)=pi);
z := Filtered([1..Length(s)], i -> pi[i]=0);;
Print(List(z,i->[ClassNames(g)[i],s[i]]), "\n");
Assert(0, Sum(s{z})=83594796480);
```

This rules out the proposed Rudvalis action, not a counterexample elsewhere in Question 2.24.
