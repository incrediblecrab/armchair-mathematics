```python
from math import comb
from random import Random

# Compress the heavy-mark search to one coordinate. H is the smallest
# core cap; z is an odd difference coefficient unless the narrow
# coordinate has even coefficient. Test every entry of the resulting table.
def make_table(q):
    T = {}
    for H in range(3, q):
        for z in range(q):
            if H >= q//2:
                if z % 2:
                    T[H,z] = next(s for s in range(1, q-H+1)
                                  if q-H <= s*z % q <= H)
            elif z % 2:
                # Both s and q-s fit the heavy cap. At least one choice
                # of orientation will meet the length congruence modulo 2q.
                T[H,z] = next(s for s in range(H, q//2)
                              if min(s*z % q, -s*z % q) <= H)
            else:
                T[H,z] = q//2
    return T

def verify(q, m, p, a, T):
    r, H = len(m), min(m)
    z = [0] + [-v % q for v in p]
    z[0] = (2*a-1-sum(z)) % q
    odd = next(i for i,v in enumerate(z) if v % 2)
    h = m.index(H) if H < q//2 else odd
    s = T[H,z[h]]
    d = [(s*v+q//2) % q-q//2 for v in z]
    target = lambda s: r*q+s*(2*a-1)
    if (target(s)-sum(d)) % (2*q):
        if H < q//2 and z[h] % 2:
            s = q-s
            d = [-v for v in d]
        else:
            d[odd] += q if d[odd] < 0 else -q
    assert 1 <= s <= q-H and (target(s)-sum(d)) % (2*q) == 0
    l, u = [max(v,0) for v in d], [max(-v,0) for v in d]
    left, rem = divmod(r*q-s-sum(l)-sum(u),2)
    assert rem == 0 and left >= 0
    for i,cap in enumerate(m):
        add = min(left, cap-max(l[i],u[i]))
        assert add >= 0
        l[i] += add
        u[i] += add
        left -= add
    assert left == 0 and all(0 <= x <= cap and 0 <= y <= cap
                              for cap,x,y in zip(m,l,u))
    assert s+sum(l)+sum(u) == r*q and (s*a+sum(u)) % q == 0
    assert all((s*v+x-y) % q == 0 for v,x,y in zip(p,l[1:],u[1:]))
    return s

rng = Random(230511)
for q in (8,16,32,64,128,256):
    T = make_table(q)
    count = 0
    for r in range(5,q,2):
        Dmax = q-(r+3)//2
        # A nearest lift in each coordinate and at most one switch cost
        # at most K. Check the worst possible length budget on either side.
        K = (r-1)*(q//2)+q-1
        assert K <= min(r*q-(q-1), r*q-2*r-2*Dmax+1)
        for rep in range(16):
            D = Dmax if rep % 2 else rng.randrange(Dmax+1)
            h = rng.randrange(r)
            m = [q-1]*r
            concentrated = D if rep % 3 == 0 else rng.randrange(D+1)
            m[h] -= concentrated
            for _ in range(D-concentrated):
                m[rng.randrange(r)] -= 1
            p = [rng.randrange(q) for _ in range(r-1)]
            verify(q,m,p,rng.randrange(q),T)
            count += 1
    print(dict(q=q,one_coordinate_cases=len(T),uncovered=0,
               full_witnesses_checked=count),flush=True)

# Exact indexed count for a near miss with distinct marks, neither in
# the core: q=16, r=k=5, caps (3,15,15,15,15); marks (0,6)^15 and
# (0,11)^14. Every axis must contribute equally to its two layers.
# P[J] counts the indexed axis choices taking J terms in each layer.
P = [1]
for _ in range(4):
    R = [0]*(len(P)+15)
    for i,v in enumerate(P):
        for j in range(16):
            R[i+j] += v*comb(15,j)**2
    P = R
N = [0]*30
for s in range(16):
    for t in range(15):
        for l in range(4):
            for u in range(4):
                J,rem = divmod(80-s-t-l-u,2)
                if rem or not 0 <= J < len(P) or (6*s+11*t+u+J) % 16:
                    continue
                N[s+t] += comb(15,s)*comb(14,t)*comb(3,l)*comb(3,u)*P[J]
print(dict(length=2*(3+4*15)+15+14,target=80,
           fewest_marks=next(i for i,v in enumerate(N) if v),
           indexed_counts_through_seven=N[:8],total_indexed_N80=sum(N)))
```
