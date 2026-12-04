```python
from itertools import combinations
from collections import Counter

# For an even block kernel V avoiding weights 4 mod 8, write e_j for
# the elementary symmetric Boolean polynomial. (1+e_2)e_4 vanishes on V.
# Its degree-six exterior symbol is e_6 = gamma_3(e_2), since a six-set
# has 15 perfect matchings. Thus the polar form of e_2 on V has rank <=4.
# A quadratic form of polar rank <=4 has a totally singular subspace of
# codimension <=3 (include the singular radical, then use Witt pairs).
# Consequently dim V >=8 forces a triply-even subcode of dimension 5.
#
# At length <=18 that subcode has at most one weight-16 word: two would
# differ in at most four places. Its nonzero weights are otherwise 8.
# Five-dimensional constant weight 8 is impossible (support 31*8/16).
# With one weight-16 word, Fourier inversion of the 31 weights forces
# one column of each type in an affine hyperplane of F_2^5 not through
# zero, and all remaining columns zero: RM(1,4) padded to block length.
# Exhaust extensions of this forced seed, without identifying equivalent
# extensions; counts are for one fixed indexed seed.
seed=[sum(((a&x).bit_count()%2 ^ b)<<x for x in range(16))
      for b in range(2) for a in range(16)]
assert Counter(x.bit_count() for x in seed)=={0:1,8:30,16:1}
info=(0,1,2,4,8)
assert len({tuple((x>>j)&1 for j in info) for x in seed})==32

for n in (16,18):
    free=[j for j in range(n) if j not in info]
    reps=[0]
    for j in free: reps += [x | 1<<j for x in reps]
    good={i for i,x in enumerate(reps) if not x.bit_count()%2 and
          all((x^s).bit_count()%8!=4 for s in seed)}
    by_pivot=[[i for i in sorted(good) if i.bit_length()==j+1]
              for j in range(len(free))]
    counts=Counter()
    spectra=Counter()
    first={}
    def extend(basis,space,piv):
        depth=len(basis)
        counts[depth]+=1
        if depth==3:
            pair_count=sum((reps[i]^s).bit_count()==2 for i in space for s in seed)
            proj=len({reps[i]>>16 for i in space})
            spectra[pair_count,proj]+=1
            first.setdefault((pair_count,proj),tuple(hex(reps[i]) for i in basis))
            return
        start=piv.bit_length()
        for j in range(start,len(free)-(2-depth)):
            for v in by_pivot[j]:
                if v&piv: continue
                new=[v^i for i in space]
                if all(i in good for i in new):
                    extend(basis+[v],space+new,piv | 1<<j)
    extend([], [0], 0)
    print("length",n,"nonidentity admissible quotient cosets",len(good)-1,
          "dimension-8 extensions",counts[3],flush=True)
    print("counts by (#weight-two words, projection size on padding):",dict(spectra),
          "sample extra generators (coordinate 0 is LSB):",first,flush=True)
```
