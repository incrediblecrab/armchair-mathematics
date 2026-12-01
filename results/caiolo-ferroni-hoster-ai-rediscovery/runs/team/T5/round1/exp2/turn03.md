```python
from fractions import Fraction as F
from math import comb
from itertools import permutations

def weights(r, k, u):
    ell = r-k
    a = [u**j for j in range(ell)]
    for h in range(ell, r):
        b = [F(0)]*(len(a)+1)
        for j,c in enumerate(a):
            p = u**(h-j)
            b[j] += (1-p)*c
            b[j+1] += p*c
        a = b
    v = [c/u**j for j,c in enumerate(a)]
    assert min(v) > 0 and v[-1] == 1
    return v

def refined(R,u):
    D = (R-1)//2
    zero = [F(0)]*(D+1)
    one = zero.copy()
    one[0] = 1
    P, A = [one,zero], [one,zero]
    table = {2:P}
    for r in range(3,R+1):
        nextP, nextA = [], []
        for i in range(r):
            tail = [u**i*sum(p[h] for p in P[i:]) for h in range(D+1)]
            prefix = [u**i*sum(a[h] for a in A[:i]) for h in range(D+1)]
            assert prefix[-1] == 0
            nextA.append(tail)
            nextP.append([x+y for x,y in zip(tail,[0]+prefix[:-1])])
        P,A = nextP,nextA
        table[r] = P
    return table

def geom_gamma(R,q):
    C = [[1]]
    for n in range(1,R+1):
        C.append([1]+[C[n-1][j-1]+q**j*C[n-1][j] for j in range(1,n)]+[1])
    U = [[(-1)**i*comb(j-i,i) for i in range(j//2+1)] for j in range(R+1)]
    G = {}
    for r in range(1,R+1):
        for k in range(r):
            g = [(-1)**(r+1)*v for v in U[r-1]]
            for j in range(1,r):
                f = (-1)**(j+1)*(C[r][j]-(C[k][j] if j<=k else 0))
                for i,a in enumerate(G[r-j,0]):
                    for h,b in enumerate(U[j]):
                        g[i+h] += f*a*b
            G[r,k] = g
    return G

R = 14
tested = 0
for q in (2,3,4,5,8,16,64):
    u = F(1,q)
    T = refined(R,u)
    G = geom_gamma(R,q)
    for r in range(2,R+1):
        for k in range(1,r):
            v = weights(r,k,u)
            g = [q**comb(r,2)*sum(c*p[h] for c,p in zip(v,T[r]))
                 for h in range((r-1)//2+1)]
            assert g == G[r,k]
            tested += 1
            if (r,k,q)==(5,4,2):
                print("affine r=5,q=2: first-letter weights", list(map(str,v)))
                print("refined polynomials, ascending",
                      [[str(a) for a in p[:3]] for p in T[r]])
                print("reconstructed gamma", list(map(int,g)))
    if q==2:
        for r in range(2,8):
            direct = [[F(0)]*len(T[r][0]) for _ in range(r)]
            for p in permutations(range(r)):
                S = {i for i in range(r-1) if p[i]>p[i+1]}
                if r-2 in S or any(i+1 in S for i in S):
                    continue
                inv = sum(a>b for i,a in enumerate(p) for b in p[i+1:])
                direct[p[0]][len(S)] += u**inv
            assert direct == T[r]
print("Exact positive-mixture identities verified:",tested)
print("Refined recurrence also matches direct weighted permutations in ranks 2 through 7.")
```
