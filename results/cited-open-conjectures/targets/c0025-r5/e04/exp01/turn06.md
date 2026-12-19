REPORT:

**None of the three \(\mathrm{Co}_1\) actions is a counterexample.** The smallest derangement proportion is attained on the type-2 residues, with stabilizer \(\mathrm{Co}_2\); even there it exceeds \(1/2\). For \(N=|\mathrm{Co}_1|=4,157,776,806,543,360,000\), the exact results are:

| Residue type | Stabilizer | Degree | Derangements \(D\) | \(\delta=D/N\) | \(325D-89N\) |
|---|---|---:|---:|---:|---:|
| 2 | \(\mathrm{Co}_2\) | 98,280 | 2,144,998,530,389,826,240 | \(97146672572003/188305108992000\) | +327,082,386,594,334,488,000 |
| 3 | \(\mathrm{Co}_3\) | 8,386,560 | 2,393,330,035,327,851,840 | \(9853960949143/17118646272000\) | +407,790,125,699,192,808,000 |
| 4 | \(2^{11}\!:\mathrm M_{24}\) | 8,292,375 | 2,340,281,638,782,500,864 | \(4410803344/7836294375\) | +390,549,396,821,953,740,800 |

**Exact certificate.** Write \(f_t(g)\) for the number of fixed residues of type \(t\), and call a type-4 residue a frame. For any conjugacy-invariant condition \(A\), double counting fixed frames gives
\[
\Pr_G(A,\ f_4>0)=\frac1{|H|}\sum_{\substack{h\in H\\A(h)}}\frac1{f_4(h)},
\qquad H=2^{11}\!:\mathrm M_{24}.
\]
Enumerating the Golay-code signs over the \(\mathrm M_{24}\) cycle types gave the frame-fixing proportion \(m=3425491031/7836294375\), hence \(\delta_4=1-m\). The same enumeration gave the following contributions for the other two actions:

| \(t\) | \(u_t=\Pr(f_t=0,\ f_4>0)\) | \(e_t=\mathbb E[(f_t-1)_+\,\mathbf1_{f_4>0}]\) |
|---|---:|---:|
| 2 | \(4015914581/28466380800\) | \(1016721002364877/2824576634880000\) |
| 3 | \(514988609/2587852800\) | \(100575383745497/256779694080000\) |

Outside the frame-fixing elements, the following distinct classes account for **every** element fixing a type-2 or type-3 residue. Each pair is (element order, centralizer order \(c\) in \(\mathrm{Co}_1\)); its class has proportion \(1/c\).

| \((f_2,f_3)\) | \((\mathrm{order},c)\) |
|---|---|
| \((0,3)\) | \((9,486),(18,54)\) |
| \((1,2)\) | \((20,20),(24,24)\) |
| \((2,1)\) | \((15,30),(30,30)\) |
| \((3,0)\) | \((12,288),(12,2592),(18,54)\) |
| \((3,12)\) | \((6,15552)\) |
| \((5,10)\) | \((5,15000),(10,600)\) |
| \((7,8)\) | \((12,288)\) |
| \((9,6)\) | \((9,486)\) |
| \((27,36)\) | \((3,12597120),(6,155520)\) |

Completeness does **not** rely on the search finding every class. For each \(t=2,3\), the exact first moment accounted for is
\[
(m-u_t)+e_t+\sum_{\text{listed classes}}\frac{f_t}{c}=1.
\]
Transitivity gives \(\mathbb E[f_t]=1\), so no uncounted class can fix a residue of that type. Thus \(\delta_t=1-m+u_t-\sum_{f_t>0}1/c\), with the sum over the displayed classes.

**ATLAS labels:** The offline computation used lattice representatives, not CTblLib, so I did not verify literal label lists. The following GAP code reproduces each \(Z\) in ATLAS notation from the subgroup fusions and checks its class-size sum against the independently computed \(D\).

```gap
LoadPackage("ctbllib");;
t := CharacterTable("Co1");;
sizes := SizesConjugacyClasses(t);;
maxes := List(Maxes(t), CharacterTable);;
for row in [[98280,2144998530389826240],
            [8386560,2393330035327851840],
            [8292375,2340281638782500864]] do
  h := First(maxes, x -> x <> fail and Size(x)*row[1] = Size(t));
  f := GetFusionMap(h,t);
  if f = fail then fs := PossibleClassFusions(h,t); else fs := [f]; fi;
  zs := Set(List(fs, x -> Difference([1..Length(sizes)], Set(x))));
  zs := Filtered(zs, z -> Sum(sizes{z}) = row[2]);
  if Length(zs) <> 1 then Error("label set not uniquely verified"); fi;
  Print(Identifier(h), ": ", List(ClassNames(t){zs[1]}, UppercaseString), "\n");
od;
```

All three integer margins are strictly positive. This excludes the proposed Leech-residue actions, not a counterexample elsewhere in Question 2.24.
