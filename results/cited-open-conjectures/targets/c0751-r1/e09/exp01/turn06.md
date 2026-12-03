```python
from collections import defaultdict, Counter
from itertools import combinations
from random import Random

def mul(a,b):
    v = 0
    while b:
        j = b & -b
        v ^= a << (j.bit_length()-1)
        b ^= j
    return v

def rev(a,d):
    return int(f"{a:0{d+1}b}"[::-1],2)

def test(k):
    n,q = 2*k+1,6*k+5
    a,b = 7,27
    c,e = rev(b,4),rev(a,4)
    t0 = (1 << (n-10))-1
    t1 = rev(mul(t0,5),n-8)
    def pts(u,v):
        cols = [mul(mul(j,j),t) for j in (u,v) for t in (t0,t1)]
        return {(-5+3*i,-3*k-2+3*r) for i,col in enumerate(cols)
                for r in range(n+1) if col>>r&1}
    A,B = pts(a,b),pts(c,e)
    mid = [(x,z) for x in range(-11,12,2) if x!=1
                 for z in range(-q,q+1,2) if z!=1]
    idx = {p:i for i,p in enumerate(mid)}
    H = defaultdict(int)
    for i,(x,z) in enumerate(mid):
        for v,h in A:
            H[v+x,h+z] ^= 1<<i
        for v,h in B:
            H[v-x,h-z] ^= 1<<i
    def apex(s,w):
        i = idx.get((-1-2*s,-1-2*w))
        return 0 if i is None else 1<<i
    piv = {}
    def reduce_row(v):
        while v and (p:=v.bit_length()-1) in piv:
            v ^= piv[p]
        return v
    def add(v):
        v = reduce_row(v)
        if v:
            piv[v.bit_length()-1] = v
    for (s,w),v in H.items():
        if s < -6 or s > 5:
            add(v)
    for s in (-6,5):
        for w in range(-2*q,2*q+1):
            add(H[s,w]^apex(s,w))
    masks = [[sum(1<<i for i,p in enumerate(mid) if p[j]==h)
              for h in sorted({p[j] for p in mid})] for j in (0,1)]
    print("k",k,"two boundaries: unreachable x,z shadow coordinates",
          [[mid[(g&-g).bit_length()-1][j] for g in gs
            if not any(reduce_row(1<<i) for i in range(len(mid)) if g>>i&1)]
           for j,gs in enumerate(masks)])
    # Produce a control with full shadows if one is readily available.
    free = ((1<<len(mid))-1)^sum(1<<p for p in piv)
    ordered = sorted(piv.items())
    rng = Random(5)
    for trial in range(4000):
        m = rng.getrandbits(len(mid)) & free
        for p,row in ordered:
            m |= ((row&m).bit_count()%2)<<p
        if not (1+len(A)+len(B)+m.bit_count())%2 and all(m&g for gs in masks for g in gs):
            break
    else:
        print("no two-boundary full-shadow control found in 4000 trials")
        m = None
    if m is not None:
        S = ({(-x,-1,-z) for x,z in A} | {(x,1,z) for x,z in B} |
             {(-1,2,-1)} | {(x,0,z) for i,(x,z) in enumerate(mid) if m>>i&1})
        assert all((v&m).bit_count()%2==0 for v in piv.values())
        for s in (-3,2):
            bad = [w for w in range(-2*q,2*q+1) if ((H[s,w]^apex(s,w))&m).bit_count()%2]
            if bad:
                w = bad[0]
                h = 16*q+1
                u = (h,-s*h-w,1)
                vals = {sum(a*b for a,b in zip(p,u)) for p in S}
                assert len(vals)%2
                print("full-shadow two-boundary control", "N",len(S),
                      "middle mask",hex(m),"failed (s,w)",(s,w),"u",u,"m_S",len(vals))
                break
    for s in (-3,2):
        for w in range(-2*q,2*q+1):
            add(H[s,w]^apex(s,w))
    print("four boundaries: rank",len(piv),"extreme bits surviving",
          [sum(bool(reduce_row(1<<i)) for i,(x,z) in enumerate(mid) if x==v)
           for v in (-11,11)])

for k in (10,11):
    test(k)
```
