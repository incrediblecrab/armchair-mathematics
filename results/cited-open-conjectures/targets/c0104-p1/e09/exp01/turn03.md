```python
from functools import cache
from itertools import combinations, combinations_with_replacement, product
from collections import Counter, defaultdict
from math import comb, prod
from sympy import ZZ
from sympy.polys.rings import ring

R,x = ring("x", ZZ)
O,U = R.zero,R.one

@cache
def H(j,l,k):
    # l counts double steps AND marked single steps; k counts only doubles.
    # H(j,l,k) = [b^(l-k)] f(j,k) in the normalized Wronskian.
    if not 0 <= k <= l <= j: return O
    if not j: return U
    return ((x+j-1+k)*H(j-1,l,k)
            - k*H(j-1,l-1,k)
            + (j+k-2)*H(j-1,l-1,k-1))

@cache
def P(n):
    v=(x if n else U,O,O,O)
    for h in range(1,n):
        v=tuple((x+h)*v[p]+((n-h)*v[p-1] if p else O) for p in range(4))
    return v

def mul(A,B):
    return tuple(sum((A[i]*B[k-i] for i in range(k+1)),O) for k in range(4))

@cache
def direct(J):
    if not J: return (U,O,O,O)
    i=len(J)-1
    a=[O]*4
    for v,j in enumerate(J):
        t=mul(P(i+j),direct(J[:v]+J[v+1:]))
        for p in range(4): a[p]+=(-1)**(i+v)*t[p]
    return tuple(a)

@cache
def shifts(r,s):
    A=[]
    for T in combinations_with_replacement(range(r),s):
        v=[0]*r
        for t in T: v[t]+=1
        A.append(tuple(v))
    return tuple(A)

def delta(E):
    return prod(b-a for a,b in combinations(E,2))

def weight(J,k,h):
    D=comb(len(J),2)
    a=[comb(D,i) for i in range(h+1)]
    for s,t in combinations(range(len(J)),2):
        A=J[t]-J[s]+k[t]-k[s]
        B=k[s]-k[t]
        a=[A*v+(B*a[i-1] if i else 0) for i,v in enumerate(a)]
    return a[h]

def cubic(J):
    r=len(J)
    groups=defaultdict(lambda: O)
    extra=O
    for L in range(4):
        for l in shifts(r,L):
            E=tuple(sorted(j+t for j,t in zip(J,l)))
            for k in product(*(range(v+1) for v in l)):
                w=weight(J,k,3-L)
                if w:
                    groups[L,E]+=w*prod((H(j,u,v) for j,u,v in zip(J,l,k)),start=U)
            if L==1:
                extra+=(delta(tuple(j+2*t for j,t in zip(J,l)))
                        -delta(tuple(j+t for j,t in zip(J,l))))*prod(
                             (H(j,t,t) for j,t in zip(J,l)),start=U)
    return groups,extra

def sg(p):
    return "-" if any(c<0 for c in p.values()) else "+" if p else "0"

tests=[J for r in range(1,6) for J in combinations(range(8),r)]
tests+= [(0,1,3,6,7,9),(3,4,5,6,7,8),(2,3,5,8,9,10,12),
         (0,1,3,6,7,9,12,13),(2,3,4,5,6,7,8,9),(1,2,5,7,10,12,13,16)]
stats,totals=Counter(),Counter()
bad={}
for J in tests:
    G,X=cubic(J)
    by=[sum((p for (d,E),p in G.items() if d==L),O) for L in range(4)]
    full=direct(J)[3]
    assert sum(by,X)==full,J
    if sg(full)=="-":
        print("DIRECT NEGATIVE",J,[(e,int(c)) for e,c in full.items() if c<0])
        break
    for (L,E),p in G.items():
        collision=len(set(E))<len(E)
        stats[L,collision,sg(p)]+=1
        if sg(p)=="-" and (L,collision) not in bad:
            bad[L,collision]=(J,E,p)
    for L,p in enumerate(by+[X,by[1]+X,by[1]+by[2]+X]):
        totals[L,sg(p)]+=1
    if J==(1,2,3):
        print("J=(1,2,3) cubic totals by marked-event count, then extra:",by,X)
        print("L=3 endpoint groups:",[(E,p) for (L,E),p in G.items() if L==3 and p])
print("Counts (event count,virtual endpoints collide,sign):",sorted(stats.items()))
print("Signs of sums (0..3=event counts,4=extra,5=1+extra,6=1+2+extra):",
      sorted(totals.items()))
print("First signed groups, exact:",sorted(bad.items()))
```
