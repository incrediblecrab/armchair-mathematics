REPORT:

**None of the seven sporadic coset actions violates the bound.** The closest is \(M_{24}/M_{23}\), with \(\delta=1699/4608\). Even there, \(325\cdot1699-89\cdot4608=142063>0\). This rules out the proposed seven candidates, not a counterexample elsewhere.

| \(G/H\) | Degree | \(\lvert G\rvert\) | Derangements \(D\) | \(\delta=D/\lvert G\rvert\) | \(325D-89\lvert G\rvert\) |
|---|---:|---:|---:|---:|---:|
| \(M_{12}/M_{11}\) | 12 | 95,040 | 35,310 | \(107/288\) | 3,017,190 |
| \(M_{12}/\mathrm{PSL}_2(11)\) | 144 | 95,040 | 57,299 | \(5209/8640\) | 10,163,615 |
| \(M_{24}/M_{23}\) | 24 | 244,823,040 | 90,267,870 | \(1699/4608\) | 7,547,807,190 |
| \(\mathrm{HS}/M_{22}\) | 100 | 44,352,000 | 22,562,694 | \(16279/32000\) | 3,385,547,550 |
| \(\mathrm{McL}/M_{22}\) | 2,025 | 898,128,000 | 423,087,104 | \(300488/637875\) | 57,569,916,800 |
| \(\mathrm{Co}_2/M_{23}\) | 4,147,200 | 42,305,421,312,000 | 28,781,154,307,829 | \(16251357599/23887872000\) | 5,588,692,653,276,425 |
| \(\mathrm{Co}_3/M_{23}\) | 48,600 | 495,766,656,000 | 307,539,416,954 | \(86826487/139968000\) | 55,827,078,126,050 |

**Class certificate.** A right coset \(Hx\) is fixed by \(g\) exactly when \(xgx^{-1}\in H\). Thus \(D\) is the sum of the sizes of the ambient classes that miss the *actual* stabilizer. For the Mathieu actions, the omitted classes and their sizes were:

| Action | Omitted class: size |
|---|---|
| \(M_{12}/M_{11}\) | 2A: 396; 3B: 2,640; 4A: 2,970; 6A: 7,920; 8A: 11,880; 10A: 9,504 |
| \(M_{12}/\mathrm{PSL}_2(11)\) | 2B: 495; 3A: 1,760; 4A, 4B: 2,970 each; 6B: 15,840; 8A, 8B: 11,880 each; 10A: 9,504 |
| \(M_{24}/M_{23}\) | 2B: 31,878; 3B: 485,760; 4A: 637,560; 4C: 2,550,240; 6B: 10,200,960; 10A: 12,241,152; 12A, 12B: 20,401,920 each; 21A, 21B: 11,658,240 each |

The degree-144 row uses the **maximal** \(\mathrm{PSL}_2(11)\), not a copy inside a point stabilizer \(M_{11}\). The maximal copy is transitive on the 12 letters and acts there on its projective line. Its elements of orders \(2,3,6\) therefore meet **2A, 3B, 6A**, respectively: they fix no projective point but do fix a coset in the degree-144 action.

For the other four actions, GAP was unavailable. I computed with the **actual Leech-lattice frame stabilizers**, not with possible table fusions. The frame orbit sizes were exactly the four degrees above. I counted fixed frames for representatives in \(H\), then independently computed ambient conjugacy-class sizes for elements fixing no frame. The two counts agreed in every case: if \(F(h)\) is the number of fixed frames, double-counting fixed pairs with weight \(1/F(h)\) gives
\[
1-\delta=\frac1{|H|}\sum_{h\in H}\frac1{F(h)}.
\]

Here is the complete omitted-class size record for those actions. Each entry `order: c` denotes a class of size **\(\lvert G\rvert/c\)**; `×k` means \(k\) distinct classes. No ATLAS letter is inferred from size alone.

```text
HS/M22
  2: 2880;  4: 3840;  5: 500,300;  6: 36;  8: 16×2;
  10: 20×2;  12: 12;  15: 15;  20: 20×2

McL/M22
  3: 29160;  5: 750;  6: 360;  9: 27×2;  10: 30;
  12: 12;  14: 14×2;  15: 30×2;  30: 30×2

Co2/M23
  2: 743178240,1474560;  3: 466560;
  4: 3096576,122880,73728,49152,6144,1280;  5: 3000;
  6: 5760,5184,4320,3456,288;  8: 768×2,512×2,256;  9: 54;
  10: 120,60,40;  12: 864,288×3,96×2,48×2;  14: 56;  15: 30×2;
  16: 32×2;  18: 18;  20: 20×2;  24: 24×2;  28: 28;  30: 30×3

Co3/M23
  2: 190080;  3: 349920,4536;  4: 23040;  5: 1500;
  6: 4320,1296,108,72;  8: 192×2;  9: 162,81;  10: 60,20;
  12: 144,48,36;  15: 30;  18: 18;  20: 20×2;  21: 21;
  22: 22×2;  24: 24×2;  30: 30
```

For the four rows without locally verified letter labels, this GAP reproduction prints the labels and sizes from the **stored** fusion and checks their sum against the independently computed \(D\). It does not call `PossibleClassFusions`.

```gap
LoadPackage("ctbllib");;
for row in [["HS","M22",22562694], ["McL","M22",423087104],
            ["Co2","M23",28781154307829], ["Co3","M23",307539416954]] do
  g := CharacterTable(row[1]);; h := CharacterTable(row[2]);;
  f := GetFusionMap(h,g);;
  if f = fail then Error("no stored fusion for ",row); fi;
  sizes := SizesConjugacyClasses(g);; names := ClassNames(g);;
  omit := Difference([1..Length(sizes)],Set(f));;
  if Sum(sizes{omit}) <> row[3] then Error("class sum mismatch for ",row); fi;
  Print(row[1],"/",row[2],": ",List(omit,i->[names[i],sizes[i]]),"\n");
od;
```
