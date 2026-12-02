```python
from itertools import product
from functools import lru_cache
from collections import Counter
from math import comb
import numpy as np

# Test whether any strict construction, even one longer than L, can give
# an L-term fiber on <=3n+4 distinct sites. Work after translating that
# fiber into G. A "block of j units" is a zero sum of length j*n in G,
# equivalently a zero sum in P=C_n^(r+1) after tagging every term by 1.
for n in (3, 4, 5):
    m, r = 2*n-1, 2*n+1
    M, L, S = n*m, 2*n*m-1, 3*n+4
    DP = (r+1)*(n-1)+1
    assert DP == M+n-1

    # q disjoint blocks of one unit are reserved. As long as at least
    # D(P) unused terms remain, extract a further block of 1..m units
    # by applying Davenport to exactly D(P) terms. Enumerate adversarial
    # block lengths, checking EVERY subset sum of disjoint blocks.
    def escape(q, first=()):
        @lru_cache(None)
        def rec(used, sums):
            if (sums >> m) & 1:
                return False
            if L-n*used < DP:
                return True
            return any(rec(used+j, (sums | (sums << j)) & ((2 << m)-1))
                       for j in range(1, m+1))
        sums = (1 << (q+1))-1
        for j in first:
            sums |= sums << j
        return rec(q+sum(first), sums & ((2 << m)-1))

    assert not escape(n-1)
    # Strip all blocks of n identical terms. The site bound forces at
    # least n-2 such blocks; n-1 already wins. Thus q=n-2 exactly.
    q = n-2
    assert L-(q-1)*n > S*(n-1)
    residue = L-q*n
    defect = S*(n-1)-residue
    assert residue == 3*n*n-1 and defect == n-3 < n-1
    small = {j for j in range(1,m+1) if escape(q,(j,))}
    possible = set(small)
    for j in range(m+1, residue//n+1):
        # A prescribed large zero sum itself contains a block of <=m
        # units, and its complement inside it is another zero sum.
        if any(j-i in possible for i in small):
            possible.add(j)
    assert possible == {n,2*n}
    print("n",n,"site cap",S,"residual length",residue,
          "only possible nonempty residual zero lengths",sorted(n*j for j in possible))

    # At most 'defect' sites have fewer than n-1 residual terms. On
    # every other site ALL digit multiplicities 0..n-1 are usable.
    # Their matrix of lifted sites has r+1 rows. Smith form gives a
    # free relation submodule of rank >= h-r-1 on h such sites.
    # Every nonzero relation word must have integer digit sum n^2 or 2n^2.
    if n == 4:
        h = S-1
        k = h-r-1
        # Double the free submodule, divide entries by 2: binary code
        # of dimension k, and each nonzero word must have weight 8
        # (weight 16 cannot fit). Each active coordinate is 1 on 2^(k-1)
        # words, giving an exact, impossible divisibility condition.
        total = (2**k-1)*8
        assert h < 16 and total % 2**(k-1)
        print("binary subcode: dimension",k,"length",h,"weight incidence",
              total,"not divisible by",2**(k-1))
    elif n == 5:
        for dirty in (1,2):
            h, k = S-dirty, S-dirty-r-1
            # On the code C, (W-25)(W-50)/1250 is the delta function
            # at 0, for W the integer digit sum. All its translates
            # belong to the space of sums of functions of <=2 sites:
            # translating a digit changes only that site's function.
            # A one-site function has 4 nonconstant basis functions.
            dim = 1+4*h+16*comb(h,2)
            assert n**k > dim
            print("healthy sites",h,"independent translated deltas >=",n**k,
                  "two-site function space dimension <=",dim)
    else:
        # A ternary rank-5 subcode on 13 sites would have the following
        # (#ones,#twos), since both it and its negative obey the rule.
        shapes = [(a,b) for a in range(S+1) for b in range(S+1-a)
                  if a+2*b in (9,18) and 2*a+b in (9,18)]
        print("ternary nonzero word shapes",shapes)
        assert set(shapes)=={(3,3),(9,0),(0,9),(6,6)}
        # If all words are balanced, the columns pair as v,-v: the
        # signed digit functions 1[v.c=1]-1[v.c=2] for nonproportional
        # directions are orthogonal under uniform c. On <=6 pairs one
        # obtains a rank-5 code of distance >=3, violating Singleton.
        assert 3**5 > 3**(S//2-2)

        # Otherwise normalize an asymmetric word to (1^9,0^4).
        # Adding it changes W by 9-3*(#twos on the nine sites).
        # Thus each symbol count on those nine sites is divisible by 3
        # (apply all three shifts). The final four sites consequently
        # have weight divisible by 3 for every word. Their projection
        # is self-orthogonal by polarization, hence of dimension <=2.
        # The kernel on the nine sites therefore has rank >=3 and
        # contains 1. Choose further basis words f,g. All nonconstant
        # af+bg are balanced (the only allowed nine-site shapes other
        # than constants are (3,3)). Check the joint column table.
        f = np.repeat(np.arange(3,dtype=np.int16),3)
        Y = np.array(list(product(range(3),repeat=9)),dtype=np.int16)
        keep = np.ones(len(Y),dtype=bool)
        for a,b in product(range(3),repeat=2):
            if a or b:
                Z = (a*f+b*Y)%3
                for v in range(3):
                    keep &= (Z==v).sum(axis=1)==3
        tables = {tuple(np.bincount(3*f+g,minlength=9)) for g in Y[keep]}
        assert tables == {(1,)*9}
        # In this normalization the kernel contains every affine
        # function on F_3^2. A whole-code word must have the SAME
        # digit-sum residue mod 9 after addition of each such function,
        # since the final four digits remain fixed. Exhaust all 3^9
        # restrictions, with no assumptions about an extension.
        x,y = np.indices((3,3)).reshape(2,9)
        affine = np.array([(a*x+b*y+c)%3 for a,b,c in product(range(3),repeat=3)])
        residues = Y.sum(axis=1)%9
        keep[:] = True
        for row in affine:
            keep &= (((Y+row)%3).sum(axis=1)%9)==residues
        hist = Counter(map(int,residues[keep]))
        print("joint tables",tables,"nine-site extensions by common residue",dict(hist))
        assert set(map(tuple,Y[keep]))==set(map(tuple,affine)) and hist=={0:27}
        # The last four digits must sum to 0 mod 9, but sum to at most
        # eight. They vanish. Only the rank-3 affine code remains.

    # Sharp below threshold: (0,1)^(M-1) and (e_i,1)^(n-1) in H.
    # Each short-axis count is forced to zero, leaving too few fillers.
    assert M-1+r*(n-1)==L-1 and r+1<=S
    print("exact maximal zero-free fiber size with <=",S,"types:",L-1,
          "indexed N_M there: 0; any counterexample needs at least",S+1,"types",flush=True)
```
