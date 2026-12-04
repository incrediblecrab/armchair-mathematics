```python
from itertools import combinations, combinations_with_replacement
from math import comb

def lower_certificate(drops, s, q):
    # At pt=pm=s, the conjugate skew shape consists of disjoint
    # height-s rectangles. g lists their widths before stretching by q.
    cuts = (5,) + tuple(reversed(drops)) + (0,)
    g = [a-b for a,b in zip(cuts,cuts[1:])]
    k = len(drops)
    assert k == 2 or (k == 3 and s == 1)
    alphabet = 2*s
    base = []
    for j in (range(s+1) if k == 2 else range(1,4)):
        rows = []
        for b,w in enumerate(g):
            for h in range(1,s+1):
                last = h
                if k == 2 and b == 1 and h > s-j:
                    last = h+j
                if k == 2 and b == 2:
                    last = s-j+h if h <= j else s+h
                if k == 3 and b == j:
                    last = 2
                row = [0]*alphabet
                row[h-1] += w-1
                row[last-1] += 1
                rows.append(row)
        base.append(rows)

    projections = set()
    for js in combinations_with_replacement(range(len(base)), q):
        rows = [[sum(base[j][i][v] for j in js) for v in range(alphabet)]
                for i in range(len(g)*s)]
        used = [0]*alphabet
        for i,row in enumerate(rows):
            assert sum(row) == q*g[i//s]
            # Each j+1 is read before the j's of this row.
            assert all(used[v]+row[v] <= used[v-1] for v in range(1,alphabet))
            if i%s:
                # The rows overlap precisely within each rectangle.
                assert all(sum(row[:v+1]) <= sum(rows[i-1][:v])
                           for v in range(alphabet))
            used = [a+b for a,b in zip(used,row)]
        assert used == [4*q]*s + [q]*s
        z = (tuple(rows[s+h][h] for h in range(s)) if k == 2 else
             tuple(rows[h][1] for h in range(1,4)))
        assert z not in projections
        projections.add(z)

    # In the stable Cauchy expansion there are k parallel kernels.
    # For k=2 the determinant needs a pair of complementary partitions.
    # For k=3,s=1 it needs three columns having total height q.
    if k == 2:
        upper = 0
        for a in combinations_with_replacement(range(s+1),q):
            complement = tuple(s-x for x in reversed(a))
            assert all(x<=y for x,y in zip(complement, complement[1:]))
            upper += 1
    else:
        upper = sum(1 for a in range(q+1) for b in range(q-a+1))
    assert len(projections) == upper
    return upper

for k,s,qs in [(3,1,(4,8,16)), (2,2,(4,8,16))]:
    for d in combinations(range(1,5),k):
        print("drops",d,"s",s,"(q, matching lower/upper)",
              [(q,lower_certificate(d,s,q)) for q in qs],flush=True)

for s in (1,3,4,5,6):
    vals = [lower_certificate((2,4),s,q) for q in (2,3,4,5,6)]
    assert vals == [comb(s+q,s) for q in (2,3,4,5,6)]
    print("paired s",s,"q=2..6",vals,flush=True)
```
