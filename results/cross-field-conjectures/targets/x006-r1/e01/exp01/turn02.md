```python
from itertools import combinations_with_replacement, product
from collections import Counter
import numpy as np

def sign_tables(m):
    # Positive entries are bits set in p; bits set in h are owned.
    # B = weight of adverse entries, C = weight of favorable entries,
    # where outside items weigh 1 and owned items weigh 2.
    # For all magnitudes in [1,3], D <= kR iff 3*(B-k) <= C:
    # D-kR <= (B-k)*R-C, and if B>k the worst case is attained
    # by setting every adverse magnitude to 3 and every favorable one to 1.
    N = 1 << m
    p = np.arange(N)[:,None]
    h = np.arange(N)[None,:]
    b = np.zeros((N,N), np.int16)
    c = b.copy()
    fair = np.ones((N,N), bool)
    for j in range(m):
        pos, own = (p >> j) & 1, (h >> j) & 1
        adverse = pos != own
        b += adverse*(1+own)
        c += (~adverse)*(1+own)
        fair &= 3*(b-3) <= c
    tight = fair & (3*(b-2) <= c)

    # Independently check the two robust predicates by exhaustive row
    # magnitude enumeration for representative small ownership/sign pairs.
    if m == 7:
        mags = np.asarray(list(product((1,2,3), repeat=m)), np.int16)
        for pp in (0,17,39,85,111,127):
            v = mags * np.array([1 if (pp>>j)&1 else -1 for j in range(m)])
            for hh in range(0,N,7):
                own = (hh >> np.arange(m)) & 1
                d = np.cumsum(v*(1-3*own), axis=1)
                r = np.maximum.accumulate(np.maximum(0,v*(1-2*own)),axis=1)
                assert fair[pp,hh] == np.all(d <= 3*r)
                assert tight[pp,hh] == (fair[pp,hh] and np.all(d[:,-1] <= 2*r[:,-1]))

    ids = np.arange(3**m)
    tabs = []
    for i in range(3):
        hm = sum((((ids//3**j)%3)==i).astype(np.int32) << j for j in range(m))
        tabs.append(tuple(tuple(int.from_bytes(x.tobytes(),'little')
                                for x in np.packbits(arr[:,hm],axis=1,bitorder='little'))
                          for arr in (fair,tight)))
    return tabs

for m in (7,8,9):
    (f0,t0),(f1,t1),(f2,t2) = sign_tables(m)
    N = 1 << m
    summary = Counter()
    unresolved_by_types = Counter()
    examples = []
    # Rows may be sorted because the test is invariant under relabeling agents.
    # A contested good here has exactly two positive entries. All eight sign
    # columns are allowed at other positions. No item-order symmetry is used.
    for a in range(N):
        for b in range(a,N):
            if (N-1 ^ (a|b)).bit_count() < 2:
                continue
            both, one = a & b, a ^ b
            pair = t0[a] & t1[b]
            either = (f0[a]&t1[b]) | (t0[a]&f1[b])
            for c in range(b,N):
                chores = (N-1 ^ (a|b|c)).bit_count()
                if chores < 2:
                    continue
                contested = ((both & ~c) | (one & c)).bit_count()
                if contested < 2:
                    continue
                wt = 1 if a==c else 3 if a==b or b==c else 6
                summary['canonical'] += 1
                summary['labeled'] += wt
                # One map must be prefix-fair for every magnitude assignment,
                # with two fixed agents that can never demand the final good.
                if (pair & f2[c]) or (either & t2[c]):
                    summary['covered'] += 1
                    summary['covered_labeled'] += wt
                else:
                    unresolved_by_types[chores,contested] += 1
                    if len(examples) < 6:
                        examples.append((a,b,c))
    # Independent labeled sign-matrix count: four remaining sign types
    # besides the unanimous chore and the three contested-good types.
    from math import comb
    expected = sum(comb(m,j)*comb(m-j,k)*3**k*4**(m-j-k)
                   for j in range(2,m-1) for k in range(2,m-j+1))
    assert summary['labeled'] == expected
    print("m",m,"sign counts",dict(summary),"labeled utility matrices covered",
          summary['covered_labeled'] * 3**(3*m),
          "unresolved canonical by (#chores,#contested)",sorted(unresolved_by_types.items()),
          "first unresolved positive-bit rows",examples,flush=True)
```
