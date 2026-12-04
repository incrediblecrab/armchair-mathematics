```python
from math import comb
from itertools import accumulate

ps = [*range(1, 17), 24, 32, 48, 64]
aa = [*range(13), 16, 24, 32, 48, 64]
bb = [*range(2, 17), 20, 24, 32, 48, 64]
M = max(ps) + 2*max(max(aa), max(bb)) + 4
rows = [tuple(accumulate(comb(m, i) for i in range(m+1))) for m in range(M+1)]
def L(m, r):
    return 0 if r < 0 else rows[m][min(m, r)]

def h(i, j, d):
    def ex(i, j):
        return (i == 2 and j > 0) or (i > 0 and j == d)
    return 2 if ex(i, j) else 0 if ex(2-i, d-j) else 1

# Smallest possible common trace for every pair of occupancy types, including self-pairs.
for d in range(2, 130):
    types = [(i,j,h(i,j,d)) for i in range(3) for j in range(d+1)]
    assert all(max(0,i+k-2)+max(0,j+l-d) >= s+t-2
               for i,j,s in types for k,l,t in types)
print("Pairwise trace compensation certified for every d from 2 through 129.")

tested = identities = 0
for q in ps:
    for b in bb:
        t, m = b-1, q+2*b-4
        R, k, z = L(m,t-1), comb(m,t), comb(m,t-1)
        assert k >= z > 0
        data = [(comb(t-1,s), comb(m,s), L(m-s,t-1-s), L(m-s,t-2-s),
                 L(m-s,t), L(m-s,t-1)) for s in range(b-1)]
        for p in ps:
            for a in aa:
                x = p+2*a
                u,v,w = (L(x,a+i) for i in (-1,0,1))
                A1,A2 = L(x+2,a+1),L(x+4,a+2)
                T2,T4 = A1*L(m+2,t), A2*R
                num,den = (a+2)*(x-a+1), (x+1)*(x+2)
                assert 0 < 3*num <= 2*den
                assert num*(A2-4*A1) == den*(w+u-2*v)
                # F_2 by the five trace sizes 0,1,2,3,4 on C union D.
                F2 = u*L(m,t)+(4*u+6*v+4*w)*R+w*L(m,t-2)
                slack = (den*(w+2*v)-num*A1)*(k-z) + den*(w-u)*z
                assert slack == num*(T4-T2)-den*(F2-T2) and slack > 0
                identities += 1
                for an,ad,g1,g0,h1,h0 in data:
                    gain = (2*w+v)*g1-(u+2*v)*g0
                    loss = (w+2*v)*h1-(v+2*u)*h0
                    delta = gain-loss
                    assert ad*delta <= an*(F2-T2)
                    assert den*ad*delta <= an*(num*(T4-T2)-slack)
                    assert T2+delta < max(T2,T4)
                    tested += 1
print("Exact d=2 slack identities:", identities)
print("Strict convex-combination certificates, all d:", tested)
```
