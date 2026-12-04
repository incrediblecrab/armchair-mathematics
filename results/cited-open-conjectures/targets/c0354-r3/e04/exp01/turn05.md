```python
from math import comb

def block(t, i):
    return sum(comb(t + 2*i, j) for j in range(i+1))

for H in (8, 10):
    s = H//2
    profiles = []
    for u in range(1 << H):
        c = [(u & ((1 << j)-1)).bit_count() for j in range(H+1)]
        for a in range(s+1):
            h = [2*x-j-2*a for j,x in enumerate(c)]
            for b in range(s-a+1):
                r = c[-1]+b-a-s
                if max(h) >= max(0,2*r):
                    profiles.append((a,b,u,c,h,r))
    boundary = [v for v in profiles if v[0]+v[1]==s]
    assert len(boundary)==s+1
    for a,b,u,c,h,r in boundary:
        j = 2*a
        assert u == (1 << j)-1
        for A,B,U,C,K,R in profiles:
            compatible = max(x+y for x,y in zip(h,K)) >= 2*max(0,r+R)
            in_split = C[j]-A >= a and H-j-(C[-1]-C[j])-B >= b
            assert compatible == in_split
    print("H, boundary profiles, exact boundary-neighbor comparisons:",
          H,len(boundary),len(boundary)*len(profiles))

    # For p=1 the upward closure occupies at most half the cube.
    # The downward closure is q-union, and Harris bounds the intersection
    # by the product of the two measures. Here n-q is odd, so Katona
    # gives |downward closure| <= 2*block(q,s).
    for q in ([1] if H==8 else [1,2]):
        p,n = 1,1+q+H
        F = [x for x in range(1<<n) if (x & 1) and (x>>1).bit_count() <= s]
        assert all((1-(x&1)) + (x>>(1+H)).bit_count() < s for x in F)
        full = (1<<n)-1
        mi = mz = n
        for i,x in enumerate(F):
            for j in range(i+1):
                y = F[j]
                mi = min(mi,(x&y).bit_count())
                mz = min(mz,(full^(x|y)).bit_count())
        P = max(block(1,i)*block(q,s-i) for i in range(s+1))
        cap = (1<<(n-1))*(2*block(q,s))//(1<<n)
        assert len(F)==cap==P and (mi,mz)==(1,q)
        print("remaining case H,p,q: cardinality, exact upper, P, pair minima:",
              H,p,q,len(F),cap,P,mi,mz)

    for p,q in ([(34,51),(2,2)] if H==8 else [(7,7),(2,2)]):
        sizes = [block(p,i)*block(q,s-i) for i in range(s+1)]
        deleted = [x-comb(p,i)*comb(q,s-i) for i,x in enumerate(sizes)]
        print("H,p,q, pairs (full product, boundary-deleted product) in split order:",
              H,p,q,list(zip(sizes,deleted)))
```
