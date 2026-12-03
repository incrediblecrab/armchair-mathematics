```python
from fractions import Fraction as F
from functools import cmp_to_key
from itertools import combinations
from collections import defaultdict
from pysat.solvers import Glucose4

# Without assuming symmetry of the truth table, test all possible extreme
# packing supports of masses 9/2 and 5. At these budgets a minimal block
# has size <=2: all of its coordinates are sensitive downward at its endpoint.
# A fractional matching vertex uses disjoint unit edges and odd half-cycles.
def supports(W):
    for u in range(int(W)+1):
        if u*u >= W:
            continue  # the u singleton blocks are sensitive upward at zero
        def rec(left, low, parts):
            if not left:
                blocks = [1 << i for i in range(u)]
                k = u
                for t in parts:
                    if t == 2:
                        blocks.append(3 << k)
                    else:
                        blocks.extend((1 << (k+i)) | (1 << (k+(i+1)%t))
                                      for i in range(t))
                    k += t
                yield k, u, parts, blocks
            for t in range(low, left+1):
                if t == 2 or (t >= 3 and t % 2):
                    yield from rec(left-t, t, parts+(t,))
        yield from rec(int(2*(W-u)), 2, ())

def profiles(n,T):
    # Represent x+y sqrt(T) by (x,y). Nonmonotone tables need
    # 1/sqrt(T)<q<sqrt(T); for monotone tables q=1 suffices.
    def sign(x,y):
        if x*y >= 0:
            return (x+y>0)-(x+y<0)
        z=x*x-y*y*T
        return ((z>0)-(z<0))*(1 if x>0 else -1)
    def cmp(p,z):
        return sign(p[0]-z[0],p[1]-z[1])
    lo,hi=(0,1/T),(0,F(1))
    cuts=[lo,hi]
    for a in range(n+1):
        if a*a>=T: break
        for b in range(1,n-a+1):
            t=b/(T-a*a)
            for p in [(F(-a,b),F(1,b)),(a*t,t)]:
                if cmp(lo,p)<0 and cmp(p,hi)<0: cuts.append(p)
    cuts.sort(key=cmp_to_key(cmp))
    res=set()
    for p,z in zip(cuts,cuts[1:]):
        if not cmp(p,z): continue
        x,y=(F(p[0]+z[0])/2,F(p[1]+z[1])/2)
        D=[]
        for v in [0,1]:
            for b in range(n+1):
                D.append(max((a for a in range(n-b+1) if
                    sign(a+b*x-(T*y if v else 0),b*y-(x if v else 1))<0),
                    default=-1))
        res.add(tuple(D))
    return sorted(p for p in res if not any(p!=z and all(i<=j for i,j in zip(p,z))
                                             for z in res))

def add_stars(S,n,D):
    for x in range(1<<n):
        up=[1+(x^(1<<i)) for i in range(n) if not (x>>i)&1]
        dn=[1+(x^(1<<i)) for i in range(n) if (x>>i)&1]
        for v,sg in [(0,1),(1,-1)]:
            d=v*(n+1)
            for b in range(len(dn)+1):
                a=max(0,D[d+b]+1)
                if a>len(up) or (b and a>D[d+b-1]):
                    continue
                for A in combinations(up,a):
                    prefix=[sg*(x+1)]+[-sg*i for i in A]
                    for B in combinations(dn,b):
                        S.add_clause(prefix+[-sg*i for i in B])

for W in [F(9,2),F(5)]:
    groups=defaultdict(list)
    for n,u,parts,blocks in supports(W):
        groups[n].append((u,parts,blocks))
    for n,group in sorted(groups.items()):
        Ps=profiles(n,W)
        cases=0
        for D in Ps:
            with Glucose4() as S:
                add_stars(S,n,D)
                for u,parts,blocks in group:
                    # Restriction to coordinates in the extreme support
                    # preserves the listed minimal blocks and the weight budget.
                    ass=[-1]+[1+x for x in blocks]+[-1-(1<<i) for i in range(u,n)]
                    if S.solve(assumptions=ass):
                        m=S.get_model()
                        print("HIT",W,n,u,parts,D,[i for i in range(1<<n) if m[i]>0],
                              flush=True)
                        raise SystemExit
                    cases+=1
        print("W",W,"n",n,"(singletons, components)",[(u,p) for u,p,_ in group],
              "maximal profiles",len(Ps),"UNSAT",cases,flush=True)
```
