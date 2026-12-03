```python
from collections import Counter

def points(cols, k):
    return {(-5 + 3*i, -3*k - 2 + 3*j)
            for i, col in enumerate(cols)
            for j in range(col.bit_length()) if col >> j & 1}

def autocorr(P):
    return {p for p, n in Counter((a-c, b-d) for a,b in P for c,d in P).items() if n % 2}

def square_test(A, B):
    return all(not ((s | w) & 1) for (s,w), n in
               Counter((a+c,b+d) for a,b in A for c,d in B).items() if n % 2)

def test(k, A, B):
    q = 6*k+5
    mid = [(x,z) for x in range(-11,12,2) if x != 1
                 for z in range(-q,q+1,2) if z != 1]
    idx = {p:i for i,p in enumerate(mid)}
    H = {}
    for i,(x,z) in enumerate(mid):
        bit = 1 << i
        for a,b in A:
            p = a+x,b+z
            H[p] = H.get(p,0) ^ bit
        for a,b in B:
            p = a-x,b-z
            H[p] = H.get(p,0) ^ bit
    def apex(s,w):
        j = idx.get((-1-2*s,-1-2*w))
        return 0 if j is None else 1 << j
    piv = {}
    def reduce_row(v):
        while v and (p := v.bit_length()-1) in piv:
            v ^= piv[p]
        return v
    def add(v):
        v = reduce_row(v)
        if v:
            piv[v.bit_length()-1] = v
    def snapshot(tag):
        alive = {x:sum(bool(reduce_row(1 << i)) for i,(a,b) in enumerate(mid) if a==x)
                 for x in (-11,11)}
        print(tag, "rank", len(piv), "possible extreme bits", alive)
    for (s,w),row in H.items():
        if s < -6 or s > 5:
            add(row)
    snapshot("x tails")
    W = range(-2*q,2*q+1)
    for s in (-6,5):
        for w in W:
            add(H.get((s,w),0) ^ apex(s,w))
    snapshot("x tails + both boundary identities")
    for s in (-4,-3,2,3):
        for w in W:
            add(H.get((s,w),0) ^ apex(s,w))
    snapshot("also next apex-only columns")
    for (s,w),row in H.items():
        if w < -(q+1)//2 or w > (q-1)//2:
            add(row)
    snapshot("also z tails")
    for w in (-(q+1)//2,(q-1)//2):
        for s in range(-16,16):
            add(H.get((s,w),0) ^ apex(s,w))
    snapshot("also z boundary identities")

A = points((0x67f3,0x3f07e,0x618c3,0x3cf79e),10)
B = points((0x618c3,0x3cf79e,0x67f30,0x3f07e0),10)
print("k=10 recorded pair:", "AA*=BB*", autocorr(A)==autocorr(B),
      "AB square", square_test(A,B))
test(10,A,B)
```
