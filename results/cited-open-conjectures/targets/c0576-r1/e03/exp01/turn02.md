```python
from pathlib import Path
src = r'''
from itertools import combinations as choose, permutations, product
from math import comb
from collections import Counter
E=255
pts=[1<<i for i in range(8)]
def subsets(S,k):
    return [sum(t) for t in choose([p for p in pts if p&S],k)]
pairs=[pts[i]|pts[i+4] for i in range(4)]
X=pairs[0]|pairs[2]
Q=[s|t for s,t in choose(pairs,2) if s|t!=X]
H=Q+[s for s in subsets(E,3) if not any(s&q==s for q in Q)]
L=subsets(E,2)
I={l:[h for h in H if l&h==l] for l in L}
J={h:subsets(h,2) for h in H}
def C(t,j): return comb(t,j) if t>=j else 0
def row(a,l,b,d):
    k=len(I[l])
    return ((k-1)*b**3-3*d*b*b,(k-1)*C(b,3)+(1-d)*C(b,2))
group=[]
for perm in permutations(range(4)):
    if {perm[0],perm[2]}!={0,2}: continue
    for flip in product(range(2),repeat=4):
        im=[1<<(perm[i%4]+4*((i//4)^flip[i%4])) for i in range(8)]
        group.append({s:sum(im[i] for i in range(8) if (s>>i)&1) for s in L+H})
def canonical(S):
    return tuple(sorted(S))==min(tuple(sorted(g[s] for s in S)) for g in group)

# a=5, bounded maximum plane height <=3: all height-two lines are
# disjoint (two incident ones need a plane >=4), hence at most two
# ([empty,E]); no higher lines in the unresolved m=2 slice.
def heavysets5():
    for n in (1,2):
        for S in choose(L,n):
            if n==2 and S[0]&S[1]: continue
            if canonical(S): yield S
# Two height-three planes must meet in a line. Enumerate every clique,
# including its non-maximal subcliques.
def cliques(T=(),pool=None):
    if pool is None: pool=H
    yield T
    for i,h in enumerate(pool):
        yield from cliques(T+(h,),[j for j in pool[i+1:] if (h&j).bit_count()==2])

def lower5(S,T):
    b={l:2*int(l in S) for l in L}
    for h,j in choose(T,2): b[h&j]=max(b[h&j],1)
    c={h:max(3*int(h in T),max(sum(b[p|q] for q in pts if q&h and q!=p)
                                for p in pts if p&h),
             max((b[l]+b[j] for l,j in choose(J[h],2) if not l&j),default=0))
       for h in H}
    if any(v>(3 if h in T else 2) for h,v in c.items()): return
    if any(sum(b[l] for l in L if l&p)>5 for p in pts): return
    # Propagate [l,E]; increasing the line to satisfy the slack may be
    # necessary. For nonheavy lines the maximum is one.
    if any(sum(c[h] for h in I[l])>5+(len(I[l])-1)*(2 if l in S else 1) for l in L): return
    if not any(b[l] for l in L if l&X==l) and not any(h&X==h for h in T):
        pass # smaller unspecified heights in X can still be positive
    return b,c
'''
Path("vamos_exp.py").write_text(src)
from vamos_exp import *
from ctypes.util import find_library
from importlib.util import find_spec
print("exact solver libraries", {s:find_library(s) for s in ("z3","gmp","cddgmp","glpk","scip")})
print("PySAT optional / other packages", {s:bool(find_spec(s)) for s in ("pycard","pysat","highspy","swiglpk","cdd","ppl")})
Tlist=list(cliques())
print("tall cliques",Counter(map(len,Tlist)))
print("heavy support orbit reps",Counter(map(len,heavysets5())))
stats=Counter()
patterns=[]
for S in heavysets5():
    for T in Tlist:
        # A heavy line has all incident heights >=2. Its table entry for
        # P is -2 plus the number of incident tall planes.
        P=4-2*len(S)-len(T)+sum(h in I[l] for h in T for l in S)
        if P>=0: continue
        stats["P negative"]+=1
        if lower5(S,T) is None: continue
        stats["local survivors"]+=1
        stab=[g for g in group if {g[l] for l in S}==set(S)]
        if tuple(sorted(T))!=min(tuple(sorted(g[h] for h in T)) for g in stab): continue
        patterns.append((S,T,P))
print("a=5,max b=2,max c<=3:",stats,"joint orbit reps",len(patterns))
print("orbit distribution (heavy lines,tall planes,P)",Counter((len(s),len(t),p) for s,t,p in patterns))
Path("vamos_patterns5.txt").write_text(repr(patterns))
```
