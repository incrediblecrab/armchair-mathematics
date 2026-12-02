```python
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import exp, log1p
from random import Random
from time import monotonic

import networkx as nx
import numpy as np
from scipy.optimize import linprog, milp, Bounds, LinearConstraint

start = monotonic()
rng = Random(413022)
def bits(m):
    while m:
        t = m & -m
        yield t.bit_length() - 1
        m ^= t

def nxgraph(g):
    h = nx.empty_graph(len(g))
    h.add_edges_from((i,j) for i,a in enumerate(g) for j in bits(a) if j>i)
    return h

def rows(h):
    return tuple(sum(1<<j for j in h[i]) for i in range(len(h)))

def graph6(g):
    return nx.to_graph6_bytes(nxgraph(g), header=False).decode().strip()

def mtf(g):
    full = (1<<len(g))-1
    for i,a in enumerate(g):
        covered = (1<<i) | a
        for j in bits(a):
            covered |= g[j]
        if covered != full:
            return False
    return True

def invariant(g):
    n=len(g)
    colors=[a.bit_count() for a in g]
    while True:
        sig=[(colors[i], tuple(sorted(colors[j] for j in bits(g[i])))) for i in range(n)]
        keys=sorted(set(sig))
        index={x:i for i,x in enumerate(keys)}
        new=[index[s] for s in sig]
        if len(set(colors))==len(keys):
            return tuple(sorted(sig)),new
        colors=new

def extend_catalog(old):
    groups=defaultdict(list)
    result=[]
    for g in old:
        n=len(g)
        twin=defaultdict(list)
        for i,a in enumerate(g):
            twin[a].append(i)
        options=[]
        for t in twin.values():
            options.append([sum(1<<v for v in t[:k]) for k in range(len(t)+1)])
        for pieces in product(*options):
            S=sum(pieces)
            if not S or any(not (a&S) for i,a in enumerate(g) if not(S>>i&1)):
                continue
            h=tuple(((a&~S)|(1<<n)) if S>>i&1 else a for i,a in enumerate(g))+(S,)
            if not mtf(h):
                continue
            key,colors=invariant(h)
            H=nxgraph(h)
            nx.set_node_attributes(H,dict(enumerate(colors)),'c')
            if any(nx.is_isomorphic(H,K,node_match=lambda a,b:a['c']==b['c'])
                   for K in groups[key]):
                continue
            groups[key].append(H)
            result.append(h)
    return result

# Removing v from a maximal triangle-free graph can uncover only pairs in N(v).
# Complete the deletion to a maximal graph, then reverse by deleting every edge
# within N(v) and putting v back. Equal-neighbourhood vertices are interchangeable
# in generating the unordered catalog, NOT in checking ordered paths.
catalog=[(0,)]
for b in range(2,13):
    catalog=extend_catalog(catalog)
    print("maximal triangle-free catalog",b,len(catalog),flush=True)

def weight_test(g,n,ell):
    b=len(g)
    cs=sorted(tuple(sorted(c)) for c in nx.find_cliques(nx.complement(nxgraph(g))))
    A=np.zeros((len(cs),b))
    for k,c in enumerate(cs):
        A[k,list(c)]=1
    rhs=np.full(len(cs),ell-1)
    lp=linprog(-np.ones(b),A_ub=A,b_ub=rhs,bounds=(1,7),method="highs")
    assert lp.success
    # Rational dual certificate, including both size bounds. No exclusion uses
    # floating-point comparison or the MILP solver's infeasibility status.
    y=[max(Fraction(),Fraction(float(-v)).limit_denominator(10000))
       for v in lp.ineqlin.marginals]
    d=[1-sum(y[k] for k,c in enumerate(cs) if i in c) for i in range(b)]
    upper=(ell-1)*sum(y)+sum(max(x,7*x) for x in d)
    if upper<n:
        return upper,None,cs
    # A balanced feasible seed leaves room for weight transfers.
    low=np.r_[np.ones(b),0]
    high=np.r_[np.full(b,7),3]
    M=np.vstack([np.column_stack([A,np.zeros(len(cs))]),
                 np.r_[np.ones(b),0],
                 np.column_stack([np.eye(b),-np.ones(b)]),
                 np.column_stack([-np.eye(b),-np.ones(b)])])
    lb=np.r_[np.full(len(cs),-np.inf),n,np.full(2*b,-np.inf)]
    ub=np.r_[rhs,n,np.full(b,4),np.full(b,-4)]
    sol=milp(np.r_[np.zeros(b),1],integrality=np.ones(b+1),
             bounds=Bounds(low,high),constraints=LinearConstraint(M,lb,ub),
             options={"time_limit":2.0})
    w=None if sol.x is None else [int(round(v)) for v in sol.x[:b]]
    if w is not None:
        assert sum(w)==n and min(w)>=1 and max(w)<=7
        assert max(sum(w[i] for i in c) for c in cs)<ell
    return upper,w,cs

def classify(gs,n,ell):
    out=[]
    bounds=Counter()
    unresolved=[]
    for g in gs:
        u,w,cs=weight_test(g,n,ell)
        if u<n:
            bounds[str(u)]+=1
        elif w is None:
            unresolved.append(graph6(g))
        else:
            out.append((g,w,cs))
    print("weight census",n,"proved impossible",sum(bounds.values()),
          "exact dual bounds",sorted(bounds.items()),"integer-feasible",len(out),
          "rounding/integrality unresolved",unresolved,flush=True)
    return out

cases12=classify(catalog,48,20)
print("12-block survivors as graph6:",[graph6(g) for g,_,_ in cases12],flush=True)

def duplicate_to(g,b):
    p=list(range(len(g)))
    p+=rng.choices(p,k=b-len(p))
    return tuple(sum(1<<j for j,y in enumerate(p) if g[x]>>y&1) for x in p)

def andrasfai(m):
    q=3*m-1
    return tuple(sum(1<<j for j in range(q) if ((j-i)%q)%3==1) for i in range(q))

clebsch=tuple(sum(1<<(i^d) for d in (1,2,4,8,15)) for i in range(16))
pool17=[andrasfai(6),duplicate_to(clebsch,17)]
for base in [andrasfai(3),andrasfai(4),andrasfai(5),rows(nx.chvatal_graph()),
             rows(nx.mycielski_graph(4))]+[g for g,_,_ in cases12]:
    pool17.append(duplicate_to(base,17))
cases17=classify(list(dict.fromkeys(pool17)),68,28)

def exact(g,w,p):
    a=[x for x in p for _ in range(w[x])]
    n=len(a)
    masks=[1<<x for x in a]
    col=[1]*n
    best=1
    ties=0
    for i in range(n-2,-1,-1):
        row=1
        red=g[a[i]]
        for j in range(i+1,n):
            if red&masks[j]:
                continue
            x=col[j]+1
            if row+1>col[j]:
                col[j]=row+1
            if x>row:
                row=x
            if x>best:
                best,ties=x,1
            elif x==best:
                ties+=1
    return best,ties

def independent(g,w,p):
    a=[x for x in p for _ in range(w[x])]
    @lru_cache(None)
    def f(i,j,left):
        if left:
            return max((1+f(t,j,False) for t in range(i+1,j)
                        if not(g[a[t]]>>a[j]&1)),default=0)
        return max((1+f(i,t,True) for t in range(i+1,j)
                    if not(g[a[i]]>>a[t]&1)),default=0)
    return max(2+f(i,j,True) for i,j in combinations(range(len(a)),2)
               if not(g[a[i]]>>a[j]&1))

def explore(cases,n,ell,until):
    if not cases:
        return False
    best=None
    per={}
    attempts=valid=0
    ordered=list(range(len(cases)))
    rng.shuffle(ordered)
    while monotonic()<until:
        template=ordered[attempts%len(ordered)]
        g,initial,cs=cases[template]
        b=len(g)
        if template in per and rng.random()<.75:
            _,_,p,w=per[template]
            p,w=p[:],w[:]
        else:
            p=list(range(b))
            rng.shuffle(p)
            w=initial[:]
        width=280 if attempts<len(cases) else 650
        attempts+=1
        cur,t=exact(g,w,p)
        score=cur+.15*log1p(t)
        for step in range(width):
            q,z=p[:],w[:]
            r=rng.random()
            if r<.42:
                i,j=rng.sample(range(b),2)
                if z[i]<=1 or z[j]>=7:
                    continue
                z[i]-=1
                z[j]+=1
                if any(sum(z[x] for x in c)>=ell for c in cs if j in c and i not in c):
                    continue
            else:
                i,j=sorted(rng.sample(range(b),2))
                if r<.62:
                    q[i],q[j]=q[j],q[i]
                elif r<.82:
                    q.insert(i,q.pop(j)) if rng.randrange(2) else q.insert(j,q.pop(i))
                else:
                    q[i:j+1]=q[i:j+1][::-1]
            m,t=exact(g,z,q)
            valid+=1
            if template not in per or (m,t)<per[template][:2]:
                per[template]=(m,t,q[:],z[:])
            if best is None or (m,t)<best[:2]:
                if best is None or m<best[0]:
                    print("clique-feasible improvement",n,m,"template",graph6(g),flush=True)
                best=(m,t,g,q[:],z[:])
            if m<ell:
                break
            ns=m+.15*log1p(t)
            temp=.10+.95*(1-step/width)**2
            if ns<=score or rng.random()<exp((score-ns)/temp):
                p,w,score=q,z,ns
        if best and best[0]<ell:
            break
    if best is None:
        print("no expansion examined",n,flush=True)
        return False
    m,_,g,p,w=best
    triangles=sum(bool((g[i]>>j)&(g[j]>>k)&(g[i]>>k)&1)
                  for i,j,k in combinations(range(len(p)),3))
    assert triangles==0 and independent(g,w,p)==m
    print("RESULT",n,"clique-feasible expansions",valid,"template best histogram",
          dict(Counter(x[0] for x in per.values())),"best sizes",[w[x] for x in p],
          "red pairs 1-based",[(i+1,j+1) for i,j in combinations(range(len(p)),2)
                               if g[p[i]]>>p[j]&1],
          "block triangles",triangles,"max AP",m,flush=True)
    return m<ell

remaining=max(0,275-(monotonic()-start))
if not explore(cases12,48,20,monotonic()+.53*remaining):
    explore(cases17,68,28,start+275)
```
