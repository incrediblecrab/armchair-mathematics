```python
from itertools import product
from math import comb, prod
import numpy as np

def experiment(q):
    A, B = 3, 2
    e = [(1,0,0,0), (0,1,0,0), (0,0,1,0)]
    f = (0,0,0,1)
    v = (q//2,0,q//2,0)
    def add(*vs):
        return tuple(map(sum, zip(*vs)))
    t = [tuple(q//4*j for j in row[:3]) + (row[3],)
         for row in [(1,2,3,1), (3,1,2,1), (2,3,1,0)]]
    b = [add((1,A,B,0),t[0]), add(e[1],t[1]), add(e[2],t[2])]
    marks = [f, add(f,*e), add(f,v), add(f,v,*b)]
    inv = pow(A+B, -1, q)

    def counts(X,Y):
        ans = [0]*4
        for mask in range(16):
            m = mask.bit_count()
            h = add((0,0,0,0), *(g for i,g in enumerate(marks) if mask >> i & 1))
            for p in product(range(4), repeat=3):
                d = add(h, *(tuple(r*a for a in g) for r,g in zip(p,t)))
                if d[3] % 2:
                    continue
                y = ((m-sum(d[:3]))*inv) % q
                x = (-d[0]-y) % q
                if y%4 != p[0] or y>Y[0] or x>X[0]:
                    continue
                def options(j, shear):
                    for z in range((-d[j]-shear*y)%q, X[j]+Y[j]+1, q):
                        w = sum(comb(Y[j],u)*comb(X[j],z-u)
                                for u in range(p[j],min(Y[j],z)+1,4)
                                if z-u <= X[j])
                        if w:
                            yield z,w
                for (s,w),(h3,u) in product(options(1,A), options(2,B)):
                    length = m+x+y+s+h3
                    assert length % q == 0
                    if 0 < length <= 3*q:
                        ans[length//q] += prod([w,u,comb(X[0],x),comb(Y[0],y)])
        return ans[1:]

    full = [q-1]*3
    # Reserve two disjoint q-term blocks: (q-4)e_j and 4b_j, for j=2,3.
    X, Y = [q-1,3,3], [q-1,q-5,q-5]
    for j in (1,2):
        assert all(((q-4)*a+4*c) % n == 0 for a,c,n in zip(e[j],b[j],(q,q,q,2)))
    S, R = counts(full,full), counts(X,Y)

    if q == 8:
        # Independent indexed-subsequence DP; even the total 2^46 fits in int64.
        for xc,yc,expected in [(full,full,S),(X,Y,R)]:
            dp = np.zeros((3*q+1,q,q,q,2), dtype=np.int64)
            dp[0,0,0,0,0] = 1
            for g,c in zip(e+b+marks,xc+yc+[1]*4):
                for _ in range(c):
                    dp[1:] += np.roll(dp[:-1],g,axis=(1,2,3,4))
            assert list(dp[q::q,0,0,0,0]) == expected
    assert sum(R)%2 == 1 and S[2] >= sum(R)
    print(f"q={q}: N_3q(S)={S[2]}; (N_q,N_2q,N_3q)(remainder)={tuple(R)}")

for q in (8,16,32):
    experiment(q)
```
