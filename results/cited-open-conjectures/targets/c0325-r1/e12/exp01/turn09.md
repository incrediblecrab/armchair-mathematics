```python
from itertools import combinations
from collections import Counter
from functools import lru_cache
from math import gcd
import importlib.util
print("exact arithmetic modules:", {k:bool(importlib.util.find_spec(k)) for k in ("flint","gmpy2","sympy","z3")})
def cross(a,b):
    v=(a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
    g=gcd(*v)
    if v<(0,0,0):g=-g
    return tuple(i//g for i in v) if g else v
def on(x,l):return sum(i*j for i,j in zip(x,l))==0
def bits(m):return [i for i in range(m.bit_length()) if m>>i&1]
def sec(A):
    return {sum(1<<i for i,r in enumerate(A) if on(r,l)):l
            for l in {cross(x,y) for x,y in combinations(A,2)}}
F=((1,0,0),(0,1,0),(0,0,1),(1,1,1),(1,1,0),(1,0,1),(0,1,1))
print("non-Fano seven red lines",sorted(sec(F)))
# All ordinary lines of this seven-point set are conjugate under permutations
# of the four frame vertices. Adjoin point 7 on the line joining points 4,5.
t=12347
R=F+((1+t,1,t),)
L=sec(R)
assert len(L)==14
print("14 red secants (masks)",sorted(L))
def owners(x):return tuple(sorted(m for m,l in L.items() if on(x,l)))
X={cross(a,b) for a,b in combinations(L.values(),2)}-set(R)
double={owners(x):x for x in X if len(owners(x))==2}
print("ordinary double intersections as p",len(double))
# This first pass gives generic branch sizes for exact algebraic verification.
# Also obtain a parameter-independent exhaustion using only line incidence:
# the blue on n (not owned by u) has center in {p} U (R minus n and both
# u-secants). If center=r, v must avoid every p-secanted red pencil and
# necessarily lies on a line containing only that one center. If b and c
# have different centers, a red on either owned secant cannot own bc.
def solve(p,H,u,J,geometric):
    S=[m for m in sorted(L) if m not in H+J]
    assert len(S)==10
    A=R+(p,);rays=[cross(u,q) for q in A]
    bad=[cross(p,r) for r in R]
    if geometric and any(on(u,l) for l in bad):return -1
    V=[];classes=[]
    for n in S:
        C=[]
        for j in bits(511^(n|J[0]|J[1])):
            q=cross(L[n],rays[j])
            if geometric and (q in A or q==u or any(on(q,l) for l in bad)
                              or owners(q)!=(n,) or sum(on(a,rays[j]) for a in A)!=1):continue
            C.append(len(V));V.append((q,n,j))
        if not C:return -1
        classes.append(tuple(C))
    adj=[0]*len(V);col={}
    for i,k in combinations(range(len(V)),2):
        a,n,j=V[i];b,m,h=V[k]
        if n==m:continue
        if j==h:mask=1<<j
        else:mask=511 & ~(n|m|(1<<j)|(1<<h))
        if geometric:
            l=cross(a,b)
            actual=sum(1<<h for h,r in enumerate(A) if on(r,l))
            if actual.bit_count()!=1:continue
            assert actual&mask
            mask=actual
        if mask:
            adj[i]|=1<<k;adj[k]|=1<<i
            col[i,k]=col[k,i]=mask&255
    rows=[sum(1<<i for i in C) for C in classes];best=-1
    # In the relaxed (coordinate-free) run only, branch on the center of each
    # blue and use a bipartite matching at leaves: distinct unsafe reds need
    # distinct blue pairs. Most such branches find a relaxation witness early.
    def visit(rows,avail,chosen,colors):
        nonlocal best
        if best==8:return
        if not rows:
            if geometric:best=max(best,colors.bit_count());return
            possible=[[] for _ in range(8)]
            for ii,k in enumerate(chosen):
                if V[k][2]<8:possible[V[k][2]].append((k,k))
                for i in chosen[:ii]:
                    for r in bits(col[i,k]):possible[r].append((i,k))
            mate={}
            def aug(r,seen):
                for pair in possible[r]:
                    if pair in seen:continue
                    seen.add(pair)
                    if pair not in mate or aug(mate[pair],seen):
                        mate[pair]=r;return True
                return False
            best=max(best,sum(aug(r,set()) for r in range(8)));return
        idx=min(range(len(rows)),key=lambda i:(rows[i]&avail).bit_count())
        left=rows[:idx]+rows[idx+1:]
        for k in bits(rows[idx]&avail):
            add=(1<<V[k][2])&255
            if geometric:
                for i in chosen:add|=col[i,k]
            visit(left,avail&adj[k],chosen+(k,),colors|add)
            if best==8:return
    visit(rows,(1<<len(V))-1,(),0)
    return best
counts=Counter();examples={}
for H,p in sorted(double.items()):
    for J,u in sorted(double.items()):
        if H==J or set(H)&set(J):continue
        # The p-u line cannot contain a red. This may hold identically or
        # only at isolated t; do not treat a sample as a proof of exclusion.
        if any(on(r,cross(p,u)) for r in R):continue
        k=solve(p,H,u,J,True)
        counts[k]+=1;examples.setdefault(k,(H,J))
print("fixed t =",t,"ordered (p,u) branches by maximum # unsafe reds (-1=no completion)",sorted(counts.items()))
print("examples",examples)
print("necessary pool partitions by count of free red ray centers:",
      sorted(Counter(8-(j[0]|j[1]).bit_count() for j in double).items()))
```


