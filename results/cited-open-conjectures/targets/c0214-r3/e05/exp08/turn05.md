```python
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import comb, factorial
from random import Random

@cache
def B(i,j):
    return Q(factorial(i-1)*factorial(j-1), factorial(i+j-1))

def stopped_walks(S,E,r):
    h = len(S)
    accept, reject = Counter(), Counter()
    cols = Counter()
    for m in range(r):
        if h == 1 or h+m < S[-2]:
            reject[m,0] += 1
        else:
            cols[h+m] += 1
    for i in range(h,1,-1):
        above = Counter()
        for c in range(h,E[i-1]+1):
            v = cols[c]
            if not v:
                continue
            if c == E[i-1]:
                accept[c-h,h-i] += v
            else:
                cols[c+1] += v
                if i > 2 and c >= S[i-3]:
                    above[c] += v
                else:
                    reject[c-h,h-i+1] += v
        cols = above
    return accept,reject

def positive_certificate(S,E,r):
    h = len(S)
    x = E[0]-h
    A,R = stopped_walks(S,E,r)
    # A+R = 1+u+...+u^(r-1), checked as a polynomial identity by
    # homogenizing every u^a(1-u)^b to the same total degree.
    d = max([r-1]+[a+b for a,b in A.keys()|R.keys()])
    def homogenize(C):
        v = [0]*(d+1)
        for (a,b),m in C.items():
            n = d-a-b
            for k in range(n+1):
                v[a+k] += m*comb(n,k)
        return v
    assert homogenize(A+R) == homogenize(Counter({(i,0):1 for i in range(r)}))
    # Positive form of the linear coefficient: beta integrals of
    # u^r + u R(u) + (1-u) A(u), with density u^(h-1)(1-u)^x.
    base = B(h+r,x+1)
    rejects = sum((v*B(h+a+1,x+b+1) for (a,b),v in R.items()),Q(0))
    accepts = sum((v*B(h+a,x+b+2) for (a,b),v in A.items()),Q(0))
    return base,rejects,accepts

def strict_chains(S,E,r):
    h = len(S)
    S = list(S)+[h+1]
    E = list(E)+[h+r]
    states = [()]
    for i,(l,v) in enumerate(zip(S,E)):
        states = [s+(q,) for s in states for q in range(1+(
            v-l+1 if not i else min(v-l+1,max(0,S[i-1]+s[-1]-l))))]
    index = {s:j for j,s in enumerate(states)}
    sweeps = [[(j,index[t]) for j,s in enumerate(states) if s[i]
               and (t:=s[:i]+(s[i]-1,)+s[i+1:]) in index] for i in range(h+1)]
    f = [1]+[0]*(len(states)-1)
    C = []
    for k in range(1,sum(e-s+1 for s,e in zip(S,E))+1):
        g = f.copy()
        for edges in sweeps:
            for j,i in edges:
                g[j] += g[i]
        f = [b-a for a,b in zip(f,g)]
        C.append(f[-1])
    return sum(Q((-1)**k*v,k+1) for k,v in enumerate(C))

rng = Random(231)
for k in range(180):
    h = rng.randrange(1,7)
    r = rng.randrange(1,3)
    E = sorted([rng.randint(h+r,h+r+5) for _ in range(h)],reverse=True)
    S = [h]
    for i in range(h-2,-1,-1):
        S.append(rng.randint(S[-1],E[i+1]))
    S.reverse()
    assert sum(positive_certificate(S,E,r)) == strict_chains(S,E,r), (S,E,r)
print("Positive beta certificate = direct strict-chain linear coefficient on 180 bands.",flush=True)

for w in (3,4,5,6,7,8,15,50,100):
    parts = positive_certificate([9,7,5,5,5],[w+8,w+7,w+6,w+5,w+4],2)
    assert sum(parts) == Q(factorial(5)*factorial(w+3)*(w+22),factorial(w+10))
    print("two-cell w",w,"base/rejected/accepted",*parts,"sum",sum(parts),flush=True)

n = 0
for h in (5,6,7):
    for w in (4,5):
        for g in product(range(1,w-1),repeat=h-1):
            if 1 not in g or w-2 not in g:
                continue
            S = [h]
            for a in reversed(g):
                S.append(S[-1]+a)
            S.reverse()
            E = [s+w-1 for s in S]
            parts = positive_certificate(S,E,1)
            assert parts == (B(h+1,E[0]-h+1),B(h+1,E[0]-h+1),0)
            n += 1
print("One-cell closed formula checked on",n,"bands.",flush=True)
for h,x in ((10,2),(25,2),(100,2),(25,25)):
    S,E = [h]*h,[h+x]*h
    parts = positive_certificate(S,E,2)
    print("rectangle band h,x",h,x,"positive linear",sum(parts),flush=True)
```
