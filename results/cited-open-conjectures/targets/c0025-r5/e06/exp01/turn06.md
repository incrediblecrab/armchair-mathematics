REPORT:

**The sporadic Suzuki group on 1,782 vertices is not a counterexample.** Its 17 derangement classes contain exactly \(D=218{,}963{,}130{,}880\) elements, giving
\[
\delta=\frac{218{,}963{,}130{,}880}{448{,}345{,}497{,}600}
=\frac{6{,}579{,}421}{13{,}471{,}920}\approx 0.48838,
\qquad 325D-89|G|=31{,}260{,}268{,}249{,}600>0.
\]
Even the elements of orders \(11,18,20,24\) alone give a derangement proportion of \(1/11+2/18+1/20+1/24=1163/3960>89/325\). This rules out the proposed action, not counterexamples in other groups.

**Class certificate.** The table labels classes by element order and centralizer order \(c\), rather than unverified ATLAS letters. Every class with the same pair has the same fixed count, so this identifies the zero classes without ambiguity. Sizes are **per class**; brackets indicate multiplicity. For the positive classes, the size is \(|G|/c\).

| Order | Zero classes: \(c\to\) class size | Positive classes: \(c\to\) fixed vertices |
|---:|---|---|
| 1 | — | \(448345497600\to1782\) |
| 2 | — | \(3317760\to54,\ 161280\to42\) |
| 3 | \(34992\to12{,}812{,}800\) | \(9797760\to162,\ 3240\to18\) |
| 4 | \(288\to1{,}556{,}755{,}200\) | \(46080\to30,\ 3072\to6,\ 1536\to2\) |
| 5 | — | \(1800\to12,\ 300\to2\) |
| 6 | \(1296\to345{,}945{,}600\ [\times2],\ 432\to1{,}037{,}836{,}800\) | \(3456\to18,\ 72\to6\) |
| 7 | — | \(84\to4\) |
| 8 | \(32\to14{,}010{,}796{,}800\) | \(192\to6,\ 64\to2\) |
| 9 | \(54\to8{,}302{,}694{,}400\ [\times2]\) | — |
| 10 | — | \(40\to4,\ 20\to2\) |
| 11 | \(11\to40{,}758{,}681{,}600\) | — |
| 12 | \(72\to6{,}227{,}020{,}800,\ 36\to12{,}454{,}041{,}600,\ 24\to18{,}681{,}062{,}400\) | \(288\to6,\ 48\to2\) |
| 13 | — | \(13\to1\ [\times2]\) |
| 14 | \(28\to16{,}012{,}339{,}200\) | — |
| 15 | — | \(45\to3\ [\times2],\ 15\to2\) |
| 18 | \(18\to24{,}908{,}083{,}200\ [\times2]\) | — |
| 20 | \(20\to22{,}417{,}274{,}880\) | — |
| 21 | — | \(21\to1\ [\times2]\) |
| 24 | \(24\to18{,}681{,}062{,}400\) | — |

**Exactness checks.** I used a reconstructed Suzuki graph, since the ATLAS files were unavailable offline. Two conjugate \(G_2(4)\) vertex stabilizers generated the transitive group. Schreier sifting certified the base-orbit lengths \(1782,416,315,80,8,3\), whose product is \(|\mathrm{Suz}|\), not \(|\mathrm{Suz}{:}2|\). Sampling supplied representatives only: conjugacy and centralizers were tested exactly, and the 43 class sizes sum to \(|G|\). Direct fixed-vertex counts gave
\[
\sum_C |C|f_C=448{,}345{,}497{,}600=|G|,
\qquad
\sum_C |C|f_C^2=1{,}345{,}036{,}492{,}800=3|G|.
\]
Independently, weighting each element \(h\) of the stabilizer by \(1/f(h)\) gave the same answer: counting each nonderangement once across its fixed vertices gives \(1-\delta=|H|^{-1}\sum_{h\in H}1/f(h)\).

For reproduction with the **ATLAS degree-1782 permutations**, this GAP code prints the literal zero-class labels and sizes and checks the fixed counts against \(1+\chi_{780}+\chi_{1001}\). This separate ATLAS lookup was not run offline.

```gap
LoadPackage("atlasrep");; LoadPackage("ctbllib");;
g := AtlasGroup("Suz", NrMovedPoints, 1782);;
r := List(ConjugacyClasses(g), C -> [Order(Representative(C)), Size(C),
                                    1782 - NrMovedPoints(Representative(C))]);;
t := CharacterTable("Suz");;
s := SizesConjugacyClasses(t);; o := OrdersClassRepresentatives(t);;
ix := [1..Length(s)];;
v := List(ix, i -> Set(Filtered(r, x -> x[1]=o[i] and x[2]=s[i]), x -> x[3]));;
if not ForAll(v, x -> Length(x)=1) then Error("ambiguous class match"); fi;
f := List(v, x -> x[1]);;
if not ForAny(Filtered(Irr(t), a -> a[1]=780), a ->
       ForAny(Filtered(Irr(t), b -> b[1]=1001), b ->
         ForAll(ix, i -> f[i]=1+a[i]+b[i]))) then Error("character mismatch"); fi;
List(Filtered(ix, i -> f[i]=0), i -> [ClassNames(t)[i], s[i]]);
```
