```python
from fractions import Fraction as Q
from math import factorial as fac, comb
from itertools import product
from random import Random
import sympy as sp

def beta(a,b):
    return Q(fac(a-1)*fac(b-1), fac(a+b-1))

def at0(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def cap_linear(S,E,r):
    h = len(S)
    M = E[0]
    W = M-h+1
    assert S[-1] == h and E[-1] >= h+r
    ends = E + [h+r]
    # At t=0 the ordinary path columns vanish on and above their diagonal.
    Z = [[at0(e-s,e-s+1+k-i) for k,s in enumerate(S[:-1],1)]
         for i,e in enumerate(ends,1)]
    main = sum((beta(W,h+l) for l in range(1,r)),Q(0))+2*beta(W,h+r)
    total = main
    for j in range(2,h+1):
        T = int(sp.Matrix([row for i,row in enumerate(Z,1) if i not in (1,j)]).det())
        a,b = M-j, E[j-1]-1
        upper = 1
        for i in range(j+1,h+2):
            upper *= max(0,ends[i-1]-S[i-3])
        assert 0 <= T <= upper
        total -= T*(b-a)*Q(fac(a)*fac(b),fac(a+b+2))
    return total

def direct(S,E,r):
    h = len(S)
    S = S+[h+1]
    E = E+[h+r]
    states = [()]
    for i,(l,v) in enumerate(zip(S,E)):
        states = [s+(q,) for s in states for q in range(1+(
            v-l+1 if not i else min(v-l+1,max(0,S[i-1]+s[-1]-l))))]
    index = {s:j for j,s in enumerate(states)}
    edges = [[(j,index[t]) for j,s in enumerate(states) if s[i]
              and (t:=s[:i]+(s[i]-1,)+s[i+1:]) in index] for i in range(len(S))]
    f = [1]+[0]*(len(states)-1)
    v = Q(0)
    for k in range(1,sum(e-s+1 for s,e in zip(S,E))+1):
        g = f.copy()
        for es in edges:
            for j,i in es:
                g[j] += g[i]
        f = [b-a for a,b in zip(f,g)]
        v += Q((-1)**(k-1)*f[-1],k)
    return v

rng = Random(538)
for n in range(120):
    h = rng.randint(1,5)
    r = rng.randint(1,2)
    E = sorted([rng.randint(h+r,h+r+5) for _ in range(h)],reverse=True)
    S = [h]
    for i in range(h-2,-1,-1):
        S.append(rng.randint(S[-1],E[i+1]))
    S.reverse()
    assert direct(S,E,r) == cap_linear(S,E,r), (S,E,r)
print("120 direct strict-chain/cofactor cross-checks passed",flush=True)

for w in (3,4,5,6,7,8,15,50,100):
    actual = cap_linear([9,7,5,5,5],[w+8,w+7,w+6,w+5,w+4],2)
    assert actual == Q(fac(5)*fac(w+3)*(w+22),fac(w+10))
    print("two-cell w",w,"linear",actual)

# For negative corrections, s=M-E_j lies in 0..j-2. Divide their
# upper bounds by B(x+1,h+1), where x=M-h. This lower bounds the main term.
def bound(h,r,x):
    M = h+x
    total = Q(0)
    for j in range(2,h+1):
        opts = [Q(0)]
        for s in range(min(j-2,x-r)+1):
            opts.append(r*(x-s)**(h-j)*(j-1-s)
                        *Q(fac(M-j)*fac(M-s-1),fac(2*M-s-j+1)))
        total += max(opts)
    return total/beta(x+1,h+1)

X = 12
y = sp.Symbol("y")
for h in range(1,6):
    for j in range(2,h+1):
        for s in range(j-1):
            x = X+y
            M = h+x
            den = (x-s)**(h-j)*(2*M-s-j+2)*(2*M-s-j+3)*(x+1)
            num = (x+1-s)**(h-j)*(M+1-j)*(M-s)*(M+2)
            assert all(v>0 for v in sp.Poly(den-num,y).all_coeffs()),(h,j,s)
    for r in (1,2):
        peak,x = max((bound(h,r,x),x) for x in range(r,X+1))
        print("h,r",h,r,"global bound on negative correction / B(W,h+1)",peak,
              "at x",x,"tail at 12",bound(h,r,X),flush=True)
```
