```python
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations
from math import factorial, isqrt, prod

# Verify that repairing the class-statistic LP does not lose the old
# Young-subgroup inequalities. Use only the square and first orbit for bounds.
Q, n = 4032, 64
a, c = F(101,112), F(53,6048)
sq = (8,)*8
first = (13,11,8,6,6,5,4,3,3,2,1,1,1)
fac = [factorial(i) for i in range(100)]
def beta(p):
    return tuple(x+len(p)-1-i for i,x in enumerate(p))
@cache
def dim(b):
    h = sum(b)-len(b)*(len(b)-1)//2
    v,r = divmod(fac[h]*prod(x-y for x,y in combinations(b,2)),prod(fac[x] for x in b))
    assert not r
    return v
D, D1 = dim(beta(sq)), dim(beta(first))

@cache
def strips(p,h):
    if not h:
        return (p,)
    if not p or h>p[0]:
        return ()
    out = []
    def walk(i,left,res):
        if not left:
            out.append(res+p[i:])
            return
        if i==len(p) or left>p[i]:
            return
        low = p[i+1] if i+1<len(p) else 0
        for d in range(min(left,p[i]-low)+1):
            walk(i+1,left-d,res+(p[i]-d,))
    walk(0,h,())
    return tuple(out)

# Among weights of length l and largest entry <=m, the most dominant is
# (m^t, 1+r, 1,...), with 64-l=t*(m-1)+r. Kostka numbers can only increase
# when the weight becomes less dominant. Compute the lower bounds exactly.
K = {}
for m in range(2,8):
    H = {sq:1}
    for t in range(n//m+1):
        for r in range(m-1):
            l = n-t*(m-1)-r
            if l<t+bool(r):
                continue
            if r:
                v = sum(k*sum(dim(beta(z)) for z in strips(p,r+1)) for p,k in H.items())
            else:
                v = sum(k*dim(beta(p)) for p,k in H.items())
            K[m,l] = v
        B = Counter()
        for p,k in H.items():
            for z in strips(p,m):
                B[z]+=k
        H=B

def partitions(s,cap):
    if not s:
        yield ()
        return
    for d in range(min(s,cap),0,-1):
        for p in partitions(s-d,d):
            yield (d,)+p

direct=0
remaining=[]
for p in partitions(n,7):
    b = prod(fac[d] for d in p)
    r = b%Q
    if not r or b<=Q:
        continue
    rhs = r*(Q-r)
    if Q*b*b*c.numerator*K[p[0],len(p)] >= rhs*c.denominator*D:
        direct+=1
    else:
        remaining.append((tuple(d for d in p if d>1),b,rhs))
print("nontrivial Young rows",direct+len(remaining),"dominance square bound",direct,
      "remaining",len(remaining),"max remaining subgroup order",
      max((b for _,b,_ in remaining),default=0),flush=True)

# For the remaining small groups, count exactly their permutations at each
# type of support <=14. Column orthogonality bounds each remaining character.
S=14
@cache
def chi(b,p):
    if not p:
        return dim(b)
    v=0
    for i,x in enumerate(b):
        y=x-p[0]
        if y>=0 and y not in b:
            bb=tuple(sorted(b[:i]+b[i+1:]+(y,),reverse=True))
            v+=(-1)**sum(y<z<x for z in b)*chi(bb,p[1:])
    return v
M=[1]+[0]*n
for d in range(2,n+1):
    N=M.copy()
    for j in range(n+1):
        for u in range(1,(n-j)//d+1):
            N[j+d*u]=max(N[j+d*u],M[j]*d**u*fac[u])
    M=N
tail=isqrt(max(fac[n-j]*M[j] for j in range(S+1,n+1)))
print("single-character absolute tail bound",tail,flush=True)
small={}
for m in range(2,8):
    small[m]=[(tuple(d for d in p if d>1),fac[m]//prod(d**u*fac[u] for d,u in Counter(p).items()))
              for p in partitions(m,m)]
    assert sum(k for p,k in small[m])==fac[m]
@cache
def merge(p,h):
    if sum(p)+sum(h)>S:
        return None
    return tuple(sorted(p+h,reverse=True))
@cache
def hist(blocks):
    if not blocks:
        return {():1}
    A=Counter()
    for p,k in hist(blocks[1:]).items():
        for h,j in small[blocks[0]]:
            z=merge(p,h)
            if z is not None:
                A[z]+=k*j
    return A

cert=0
left=[]
worst=None
for blocks,b,rhs in remaining:
    if b>500_000_000:
        left.append((blocks,b))
        continue
    h=hist(blocks)
    ev=[(p,k) for p,k in h.items() if not (sum(p)-len(p))%2]
    unseen=b//2-sum(k for p,k in ev)
    assert unseen>=0
    lower=sum(k*chi(beta(first),p) for p,k in ev)-unseen*tail
    ratio=F(Q*b*a.numerator*lower,rhs*a.denominator*D1)
    if ratio>=1:
        cert+=1
        worst=ratio if worst is None else min(worst,ratio)
    else:
        left.append((blocks,b))
print("first orbit certified",cert,"minimum certified ratio",worst,
      "still undecided",len(left),"examples",left[:6],flush=True)
```
