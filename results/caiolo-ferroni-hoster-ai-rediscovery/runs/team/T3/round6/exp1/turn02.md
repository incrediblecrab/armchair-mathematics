```python
from functools import cache
from math import comb, factorial
from itertools import product
from collections import Counter

def pmul(f,g):
    out = [0]*(len(f)+len(g)-1)
    for i,x in enumerate(f):
        for j,y in enumerate(g):
            out[i+j] += x*y
    return out

def gamma(f):
    h = list(f)
    for i in [1,2,4,8,16]:
        for m in range(32):
            if m&i:
                h[m] -= h[m^i]
    return [sum(h[31^s] for s in range(16)
                if not s&(s<<1) and s.bit_count()==i) for i in range(3)]

# Split every rank increment into its core and free parts. Group by the
# final free size h, so all j-dependence is contained in binom(j,h).
@cache
def allocations(mask):
    rr = [0]+[r for r in range(1,6) if mask&(1<<(r-1))]
    jumps = [b-a for a,b in zip(rr,rr[1:])]
    out = []
    for core in product(*(range(v+1) for v in jumps)):
        free = [v-c for v,c in zip(jumps,core)]
        h = sum(free)
        ways = factorial(h)
        for f in free:
            ways //= factorial(f)
        out.append((core,h,ways))
    return out

def values(q):
    @cache
    def gauss(d,h):
        if h<0 or h>d: return 0
        if h==0 or h==d: return 1
        return gauss(d-1,h-1)+q**h*gauss(d-1,h)

    @cache
    def coreflag(d,core,punct):
        rank = 0
        cnt = 1
        touches_one = False
        for jump in core:
            cnt *= gauss(d-rank,jump)
            rank += jump
            touches_one |= rank==1
        if punct and touches_one:
            assert cnt%gauss(d,1)==0
            cnt -= cnt//gauss(d,1)
        return cnt

    @cache
    def flagbasis(d,m,punct=False):
        f = [0]*6
        for core,h,w in allocations(m):
            if sum(core)<=d:
                f[h] += coreflag(d,core,punct)*w
        return f

    def unpunct(d,e,m):
        return sum(comb(e,h)*v for h,v in enumerate(flagbasis(d,m)))

    basis = [gamma([flagbasis(6,m,True)[h] for m in range(32)])
             for h in range(6)]
    delta = gamma([0 if m<16 else unpunct(3,3,m^16)
                   -(q*q+q+1)*unpunct(2,3,m^16)-3*unpunct(3,2,m^16)
                   for m in range(32)])
    assert delta[0]==-q**3

    # j=(3+q^3*s)/(1+s) maps s>=0 and its limit onto [3,q^3].
    # Each W[h] is 120*(1+s)^5*binom(j,h).
    W = []
    for h in range(6):
        w = [120//factorial(h)]
        for t in range(h):
            w = pmul(w,[3-t,q**3-t])
        for _ in range(5-h):
            w = pmul(w,[1,1])
        W.append(w)
    v0 = [[sum(basis[h][i]*W[h][d] for h in range(6))
           for d in range(6)] for i in range(3)]
    v1 = [[v0[i][d]+delta[i]*q**6*W[3][d] for d in range(6)]
          for i in range(3)]
    def polar(v,w):
        return [bb-2*(ac+ca) for bb,ac,ca in zip(
            pmul(v[1],w[1]),pmul(v[0],w[2]),pmul(v[2],w[0]))]
    coeff = {}
    for e,v in enumerate((v0,v1)):
        for i,col in enumerate(v):
            coeff[f'v{e}_{i}'] = col
    for name,v,w in [('D0',v0,v0),('P',v0,v1),('D1',v1,v1)]:
        coeff[name] = polar(v,w)
    return delta,coeff

# Base flag coefficients have q-degree <= binom(6,2)=15.
# Substitution for j adds at most 15, and q^6*binom(j,3)*delta
# has degree at most 18. Pairings thus have q-degree at most 60.
rows = []
for q in range(2,64):
    dl,cs = values(q)
    if q<=5:
        print("delta",q,dl)
    rows.append(cs)

for name in rows[0]:
    lo = None
    nonzeros = neg = 0
    worst = None
    sample_neg = []
    for d in range(len(rows[0][name])):
        col = [R[name][d] for R in rows]
        for u in range(len(rows)):
            x = col[0]
            if u==0:
                lo = x if lo is None else min(lo,x)
            if x:
                nonzeros += 1
            if x<0:
                neg += 1
                if len(sample_neg)<8: sample_neg.append((d,u,x))
            if worst is None or x<worst[0]: worst=(x,d,u)
            if u>60: assert x==0
            col = [b-a for a,b in zip(col,col[1:])]
    print(name,"min at q=2:",lo,"nonzeros:",nonzeros,"negative:",neg,
          "negative samples:",sample_neg)
```
