```python
from math import factorial, lcm
from fractions import Fraction
from collections import Counter
from itertools import combinations
from functools import cache
import numpy as np
from scipy.optimize import linprog
from pysat.solvers import Minisat22

# Independent completeness check. Tutte's rooted simple triangulation count
# T[k] uses k interior vertices and an ordered outer triangle. A nontrivial
# irreducible core with j interior vertices has 2*j+1 slots for substitutions.
N = 13
T = [2*factorial(4*k+1)//(factorial(k+1)*factorial(3*k+2)) for k in range(N+1)]
power = [[1]+[0]*N]
for _ in range(2*N+1):
    p = power[-1]
    power.append([sum(p[i]*T[k-i] for i in range(k+1)) for k in range(N+1)])
b = [0]
for k in range(1,N+1):
    b.append(T[k]-sum(b[j]*power[2*j+1][k-j] for j in range(1,k)))
observed = [12,52,241,1173,5929,30880,164796,897380,4970296]
assert b[5:] == observed
print("Independent rooted counts (dual orders 12..28):", b[5:], flush=True)

# Compute actual rational orbit-LP optima on the smaller census, including
# graphs for which an eight-cover was already found.
class Map:
    def __init__(self,F):
        self.F=F
        self.n=len(F)//2+2
        owner={}
        links=[{} for _ in range(self.n)]
        for f,t in enumerate(F):
            for j,u in enumerate(t):
                v,w=t[(j+1)%3],t[(j+2)%3]
                owner[u,v]=(f,j)
                links[u][v]=(w,f)
        self.links=links
        self.ports=[tuple(owner[t[(j+1)%3],t[j]] for j in range(3)) for t in F]
        self.nb=[sum(1<<v for v,k in ports) for ports in self.ports]
        types=[tuple(sorted(len(links[u]) for u in t)) for t in F]
        freq=Counter(types)
        rare=min(freq,key=lambda t:(freq[t],t))
        self.roots=[i for i,t in enumerate(types) if t==rare]

    def canonical(self,need_orbits=False):
        best=None
        orders=[]
        for f in self.roots:
            for j in range(3):
                for step in (1,-1):
                    lab=[-1]*len(self.F)
                    lab[f]=0
                    order=[(f,j)]
                    code=bytearray()
                    for u,k in order:
                        for h in (k,(k+step)%3,(k+2*step)%3):
                            v,l=self.ports[u][h]
                            if lab[v]<0:
                                lab[v]=len(order)
                                order.append((v,l))
                            code.append(lab[v])
                    if best is None or code<best:
                        best=code
                        orders=[]
                    if need_orbits and code==best:
                        orders.append(tuple(v for v,k in order))
        if not need_orbits:
            return bytes(best)
        groups=sorted({tuple(sorted(col)) for col in
                       (set(a) for a in zip(*orders))})
        assert sorted(u for g in groups for u in g)==list(range(len(self.F)))
        return groups

    def children(self):
        for u,link in enumerate(self.links):
            v=min(link)
            cyc=[]
            while not cyc or v!=cyc[0]:
                cyc.append(v)
                v=link[v][0]
            for i,j in combinations(range(len(cyc)),2):
                if j-i in (1,len(cyc)-1): continue
                C=list(self.F)
                for x in cyc[i:j]:
                    f=link[x][1]
                    C[f]=tuple(self.n if z==u else z for z in C[f])
                C.extend(((u,cyc[i],self.n),(self.n,cyc[j],u)))
                yield tuple(C)

def bits(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s-=b

def maximal(nb):
    allv=(1<<len(nb))-1
    cm=[allv^((1<<v)|s) for v,s in enumerate(nb)]
    def visit(R,P,X):
        if not P|X:
            yield R
            return
        pivot=max(bits(P|X),key=lambda v:(cm[v]&P).bit_count())
        for v in bits(P&~cm[pivot]):
            yield from visit(R|(1<<v),P&cm[v],X&cm[v])
            P^=1<<v
            X|=1<<v
    return list(visit(0,allv,0))

def scaled(vec,limit):
    vals=[Fraction(float(x)).limit_denominator(limit) for x in vec]
    d=lcm(*(x.denominator for x in vals))
    return d,[int(d*x) for x in vals]

def optimum(nb,groups):
    masks=[sum(1<<u for u in g) for g in groups]
    sizes=list(map(len,groups))
    mis=maximal(nb)
    profiles=sorted({tuple((s&m).bit_count() for m in masks) for s in mis})
    mat=np.array(profiles)
    res=linprog(-np.array(sizes),A_ub=mat,b_ub=np.ones(len(mat)),bounds=(0,None),method="highs")
    assert res.success
    for limit in (1000,100000,10000000):
        d,w=scaled(res.x,limit)
        h,y=scaled(-res.ineqlin.marginals,limit)
        if min(w+y)<0: continue
        if any(sum(a*b for a,b in zip(w,P))>d for P in profiles): continue
        active=[(t,P) for t,P in zip(y,profiles) if t]
        if any(sum(t*P[k] for t,P in active)<h*s for k,s in enumerate(sizes)): continue
        W=sum(s*a for s,a in zip(sizes,w))
        if W*h!=d*sum(y): continue
        weights=[0]*len(nb)
        for g,a in zip(groups,w):
            for v in g: weights[v]=a
        return Fraction(W,d), weights, max(s.bit_count() for s in mis)
    raise ArithmeticError(("uncertified",res.fun))

def eight(nb):
    def var(v,c): return 8*v+c+1
    with Minisat22() as sat:
        for v,s in enumerate(nb):
            for six in combinations(range(8),6):
                sat.add_clause([var(v,c) for c in six])
            for u in bits(s):
                if u<v:
                    for c in range(8):
                        sat.add_clause([-var(v,c),-var(u,c)])
        assert sat.solve()
        pos=set(sat.get_model())
    rows=[0]*8
    for v in range(len(nb)):
        cs=[c for c in range(8) if var(v,c) in pos][:3]
        assert len(cs)==3
        for c in cs: rows[c]|=1<<v
    assert all(not (s&nb[u]) for s in rows for u in bits(s))
    return rows

level=[tuple(t for i in range(4) for t in ((4,i,(i+1)%4),(5,(i+1)%4,i)))]
first=True
for n in range(7,14):
    nxt={}
    for F in level:
        for C in Map(F).children():
            nxt.setdefault(Map(C).canonical(),C)
    level=list(nxt.values())
    if n<8: continue
    hist=Counter()
    for F in level:
        M=Map(F)
        groups=M.canonical(True)
        if len(groups)==1: continue
        q,w,a=optimum(M.nb,groups)
        hist[q]+=1
        assert q<=Fraction(8,3)
        if first and q==Fraction(8,3) and 8*a>3*len(F):
            first=False
            @cache
            def mwis(s):
                if not s: return 0
                b=s&-s
                v=b.bit_length()-1
                return max(mwis(s^b),w[v]+mwis((s^b)&~M.nb[v]))
            A=mwis((1<<len(F))-1)
            assert 8*A==3*sum(w)
            print("Weighted-only equality: dual order",len(F),"alpha",a,
                  "edges",[(u,v) for u,ns in enumerate(M.nb) for v in bits(ns) if u<v],
                  "weights",w,"A",A,"W",sum(w),"rows",eight(M.nb),flush=True)
    print("Exact non-VT optimum frequencies, dual order",2*n-4,
          {str(q):hist[q] for q in sorted(hist)},flush=True)
```
