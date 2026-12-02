```python
from math import comb
from collections import Counter

M = 512
stats = Counter()
misses = []
tight = None

def splits(lo, hi):
    return hi*hi//4 - (lo-1)**2//4 if lo <= hi else 0

def rotate(x, t, n, mask):
    t %= n
    return ((x << t) & mask) | (x >> (n-t))

for n in range(3, M+1):
    mask = (1 << n)-1
    # Positive-coefficient shortcut for the cyclic trace: prescribe the
    # entire colored word. Consecutive 12 doublets rule out a colored
    # center of 0^a c 0^b; only the all-zero forbidden word remains.
    words = {}
    for j in range(1, n//2+1):
        p = [i*n//j for i in range(j)]
        gaps = [y-x for x,y in zip(p,p[1:]+[n])]
        assert min(gaps) >= 2
        # Color 1 at p, color 2 at p+1. Same gaps for either color.
        words[j] = (min(gaps), max(gaps)-2)

    # r=1 is independent of d. For the two omissions x,y, a translate
    # survives iff both lie in a translate of C = complement of B.
    # Thus [u v] of the bad-word trace is n*(n-|C-C|).
    first1 = max(2, n+1-n.bit_length())  # N=n+1
    for k in range(first1, min(n-1, words[1][1]-1)+1):
        for a in range(1, k//2+1):
            C = mask ^ ((1 << (k+1))-1) | (1 << a)
            diff = 0
            bits = C
            while bits:
                bit = bits & -bits
                diff |= rotate(C, 1-bit.bit_length(), n, mask)
                bits -= bit
            bad = n*(n-diff.bit_count())
            stats['singleton difference tests, including all d'] += n
            if not bad:
                stats['certified winners'] += n
                if len(misses)<8:
                    misses.append(('winner',n,a,k-a,'r=1',n+1,1<<(n-k)))
            else:
                delta = ((mask ^ diff) & -(mask ^ diff)).bit_length()-1
                item = (bad//n,n,a,k-a,delta,bad,n+1,1<<(n-k))
                if tight is None or item < tight:
                    tight = item

    for d in range(1, n+1):
        N = 1
        for r in range(1, n//d+1):
            numerator = n*comb(n-d*r+r-1,r-1)
            assert numerator % r == 0
            N += numerator//r
            first = max(2,n+1-(N-1).bit_length())
            stats['strict size passes'] += splits(first,n-1)
            j = min(r,n//2)
            spacing, longest_zero = words[j]
            assert spacing >= d
            stats['rejected by doublet trace term'] += splits(max(first,longest_zero),n-1)
            if r>=2 and first<longest_zero:
                stats['unresolved r>=2'] += splits(first,longest_zero-1)
                if len(misses)<8:
                    misses.append(('unresolved',n,d,r,first,longest_zero,N))

assert stats['strict size passes'] == (stats['rejected by doublet trace term']
    + stats['singleton difference tests, including all d'] + stats['unresolved r>=2'])
print("separated omissions: 3<=n<=",M,"; 1<=d<=n; all effective caps; 1<=a<=b, a+b<n")
print(dict(stats))
print("exceptions:",misses)
print("tight singleton test (allowed bad offsets,n,a,b,first bad offset,[u v],N,benchmark):",tight)
```
