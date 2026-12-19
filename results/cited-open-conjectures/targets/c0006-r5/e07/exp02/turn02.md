REPORT:
**No 28-vertex reweighting works, for either direction or any cut.** The exact maximum avoiding size in this family is 27.

The certificate is a list of 11 blue cliques in the logged seed. Every type from 1 through 27 occurs exactly twice:
```
{1,2,3,4,5}       {1,4,5,25,26}     {6,7,8,9,10}
{11,12,13,14,15}  {16,17,18,19,20}  {21,22,23,24,27}
{2,3,6,7,8}       {9,10,11,12,13}   {14,15,16,17,18}
{19,20,21,22,23}  {24,25,26,27}
```
The computation verified every clique edge and every type’s multiplicity. After reweighting, all copies of the types in each listed clique still form a blue clique, even if the cut splits one type. Any six vertices of a blue clique, sorted as \(a<b<c<d<e<f\), give the blue path \(a,f,b,e,c,d\). Thus avoidance limits each clique to five vertices. Summing over the list counts every vertex twice, so \(2N\le 11\cdot5=55\), excluding \(N=28\) in all 54 direction/cut cases.

The original seed attains 27: exhaustive checking of all 296,010 sextuples found **zero red \(\mathrm{MC}_6\)** and **zero blue \(\mathrm{AP}_6\)**. This proves \(R_{\mathrm{ord}}(\mathrm{MC}_6,\mathrm{AP}_6)\ge28\). The reweighting hypothesis is ruled out; the conjectured equality remains unresolved.
