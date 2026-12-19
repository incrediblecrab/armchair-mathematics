```python
from itertools import combinations
from collections import Counter

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def paths(A,k):
    def go(p,free):
        if len(p)==k:
            if p[0]<p[-1]:
                yield p
            return
        v=p[-1]
        for j in bits(free & A[v]):
            yield from go(p+(j,),free & ~A[v])
    F=(1<<len(A))-1
    for v in range(len(A)):
        yield from go((v,),F^(1<<v))

for t in range(5,9):
    pairs=list(combinations(range(t),2))
    n=len(pairs)
    K=[sum(1<<j for j,s in enumerate(pairs) if set(s).isdisjoint(r)) for r in pairs]
    for same in (False,True):
        for edge in (False,True):
            A=K[:]+[0]*3
            def join(i,j):
                A[i]|=1<<j
                A[j]|=1<<i
            for z,c in enumerate((0,0 if same else 1)):
                join(n+z,n+2)
                for j,q in enumerate(pairs):
                    if c in q:
                        join(n+z,j)
            if edge:
                join(n,n+1)
            hist=Counter()
            sample=None
            for p in paths(A,6):
                hist[p.count(n)+p.count(n+1),n+2 in p]+=1
                if sample is None:
                    labels=pairs+["w0","w1","root"]
                    sample=[labels[i] for i in p]
            print("t,same,joined:",t,same,edge,"P6 by (#boundary,root):",dict(hist),
                  "sample:",sample)
    # A single common star as the only interface can be sealed by
    # parking any boundary w that sees it. One cop on (0,1) leaves
    # only a pairwise nonadjacent set in K outside both neighborhoods.
    T=[i for i,q in enumerate(pairs) if 0 not in q]
    rem=[i for i in T if not K[pairs.index((0,1))]>>i&1]
    assert all(not (K[i]>>j&1) for i,j in combinations(rem,2))
    print("single-star sealed residual:",len(rem),"vertices, 0 edges")
```
