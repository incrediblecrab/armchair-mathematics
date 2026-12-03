```python
from itertools import combinations, combinations_with_replacement
from functools import lru_cache
from math import gcd, lcm
import numpy as np
import sympy as S
from scipy.optimize import linprog

Q = S.Rational
x = S.symbols("x")
hs = [Q(1,25)] + [(4-x)*(x/4)**j for j in range(4)]
ps = [S.Poly(x**2*(1+x)**2*h,x) for h in hs]
gs = [S.cancel(((1+x)**2*h-int(j==0))/(4-x)) for j,h in enumerate(hs)]
cap = S.Matrix([16,0,0,0,0])
rows = {}
def put(key, r):
    r = tuple(r)
    if any(r):
        rows[key] = r

# A graph key is a tuple of components; each component is a tuple of
# independent part sizes of a complete multipartite graph.
@lru_cache(None)
def component_moments(parts):
    B = S.Matrix([[v if i!=j else 0 for j,v in enumerate(parts)]
                  for i in range(len(parts))])
    C = S.eye(len(parts))
    mm = []
    for k in range(1,9):
        C = C*B
        mm.append(S.trace(C))
    return mm

@lru_cache(None)
def graph(G):
    n = sum(map(sum,G))
    mm = list(map(sum,zip(*(component_moments(s) for s in G))))
    return tuple(cap[j]-sum(p.nth(k)*Q(5,n)**k*mm[k-1] for k in range(2,9))
                 for j,p in enumerate(ps))

def addgraph(*components):
    G = tuple(sorted(components))
    put(("G",G),graph(G))

def pos(t):
    put(("g",t),[g.subs(x,t) for g in gs])

def lp():
    K=list(rows)
    A=np.asarray([rows[k] for k in K],float)
    scale=np.maximum(1,np.max(abs(A[:,1:]),axis=1)/30)
    A/=scale[:,None]
    res=linprog([0,0,0,0,-1],A_ub=np.c_[-A[:,1:],np.ones(len(A))],
                b_ub=A[:,0],bounds=[(None,None)]*5,method="highs")
    if not res.success: return None
    ids=np.flatnonzero(-res.ineqlin.marginals>1.e-10)
    if res.x[-1]>=-1.e-9: return res.x[-1],None
    for size in range(1,min(5,len(ids))+1):
        for J in combinations(ids,size):
            kk=[K[j] for j in J]
            rr=[rows[k] for k in kk]
            M=S.Matrix([r[1:] for r in rr]).T
            N=M.nullspace()
            if len(N)!=1: continue
            w=N[0]
            if w[0]<0: w=-w
            if min(w)<=0: continue
            w=w*lcm(*(int(a.q) for a in w))
            w=w/gcd(*(int(a) for a in w))
            val=sum(a*r[0] for a,r in zip(w,rr))
            if val<0:
                return res.x[-1],(kk,list(w),val)
    return res.x[-1],None

def check(label):
    result=lp()
    print(label,"rows",len(rows),"margin",result[0] if result else "unbounded")
    if result and result[1]:
        keys,w,z=result[1]
        print("EXACT finite obstruction; required slacks and integer multipliers:")
        for k,a in zip(keys,w):
            print(k,a)
        print("weighted sum =",z)
        return True
    return False

def run():
    for t in (0,1,2,3,4):
        pos(t)
    for k in range(2,6):
        K=(1,)*k
        addgraph(K)
        addgraph(K,K)
    if check("uniform cliques and their doubles"): return
    for t in (Q(1,2),Q(3,2),Q(5,2),Q(7,2)):
        pos(t)
    for a,b in combinations_with_replacement(range(1,6),2):
        addgraph((1,)*a,(1,)*b)
    if check("two cliques"): return
    for n in range(4,27):
        for k in range(2,6):
            for m in range(1,k):
                for a in range(1,n//k+1):
                    b,rem=divmod(n-m*a,k-m)
                    if rem or b<=a or gcd(a,b)!=1: continue
                    addgraph((a,)*m+(b,)*(k-m))
        if check("two-size multipartite through n="+str(n)): return
    for i in range(1,32,2): pos(Q(i,8))
    for k in range(2,6):
        for j in range(2,6):
            for a,b in combinations_with_replacement(range(1,5),2):
                addgraph((a,)*k,(b,)*j)
                addgraph((b,)*k,(a,)*j)
    if check("weighted pairs of balanced components"): return
    print("No finite obstruction in this restricted collection.")

run()
```
