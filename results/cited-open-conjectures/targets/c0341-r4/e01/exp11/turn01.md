```python
import tempfile
from pathlib import Path

work = Path(tempfile.mkdtemp(prefix="hexladder-"))
lib = r'''
from itertools import product
from collections import Counter
import networkx as nx
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import shortest_path
from pysat.solvers import Glucose4

def edges(h,n):
    for x,r in product(range(n),range(h)):
        yield x,r,'H'
        if r<h-1 and (x+r)%2==0:
            yield x,r,'V'

def ends(e,n):
    x,r,t=e
    return (x,r), ((x+1)%n,r) if t=='H' else (x,r+1)

def templates(h,p):
    E=[e for e in edges(h,p) if all(0<r<h-1 for x,r in ends(e,p))]
    def gen(i,S,used):
        if i==len(E):
            if S: yield tuple(S)
            return
        yield from gen(i+1,S,used)
        uv=set(ends(E[i],p))
        if not uv & used:
            yield from gen(i+1,S+[E[i]],used|uv)
    def canonical(S):
        forms=[]
        for a,b,d in product((1,-1),(False,True),range(0,p,2)):
            T=[]
            for x,r,t in S:
                xx=a*x+d+(h%2 if b else 0)-(a==-1 and t=='H')
                rr=(h-1-r-(t=='V')) if b else r
                T.append((xx%p,rr,t))
            forms.append(tuple(sorted(T)))
        return min(forms)
    return sorted({canonical(s) for s in gen(0,[],set())})

def graph(h,p,S,m,k):
    n=p*m
    L=2*k-3
    G=nx.Graph()
    matched={}
    selected={(x+i*p,r,t) for x,r,t in S for i in range(m)}
    for e in sorted(selected):
        x,r,t=e
        for s,u in enumerate(ends(e,n)):
            assert u not in matched
            matched[u]=(e,s)
        for j in range(L+1):
            G.add_edge((x,r,t,j,0),(x,r,t,j,1))
            if j:
                for s in (0,1):
                    G.add_edge((x,r,t,j-1,s),(x,r,t,j,s))
    def port(u,v):
        x,r=u; y,q=v
        if u not in matched: return (x,r,'U',0,0)
        e,s=matched[u]
        if e[2]=='V': high=(y-x)%n==1
        elif r!=q: high=q>r
        else: high=(r+x)%2==1
        return (*e,L*int(high),s)
    for e in edges(h,n):
        if e not in selected:
            u,v=ends(e,n)
            G.add_edge(port(u,v),port(v,u))
    assert len(G)==h*n+2*L*len(selected) and max(dict(G.degree()).values())==3
    return G

def oddcycle(G,p):
    V=list(G); N=len(V); idx={v:i for i,v in enumerate(V)}
    rows=[]; cols=[]
    for a,b in G.edges:
        i,j=idx[a],idx[b]
        rows.extend([i,j,i+N,j+N]); cols.extend([j+N,i+N,j,i])
    B=coo_matrix((np.ones(len(rows)),(rows,cols)),shape=(2*N,2*N)).tocsr()
    reps=np.array([i for i,v in enumerate(V) if v[0]<p],dtype=int)
    D=shortest_path(B,indices=reps,unweighted=True)
    lengths=D[np.arange(len(reps)),reps+N]
    a=int(np.argmin(lengths))
    if np.isinf(lengths[a]): return []
    i=int(reps[a]); target=i+N; j=i; C=[]
    while j!=target:
        C.append(V[j%N])
        # Distances to target follow by parity reversal from distances to i.
        j=next(z for z in B.indices[B.indptr[j]:B.indptr[j+1]]
               if D[a,(int(z)+N)%(2*N)]==D[a,(j+N)%(2*N)]-1)
    assert len(set(C))==len(C)==int(lengths[a])
    return C

def cyclemap(G,C,budget=1500):
    g=len(C)
    V=list(G); base={v:i*g+1 for i,v in enumerate(V)}
    with Glucose4() as sat:
        for v in V:
            a=base[v]
            sat.add_clause(list(range(a,a+g)))
            # Support clauses are also valid without at-most-one, but
            # one-hot makes extracting a checked coloring straightforward.
            for j in range(g):
                for i in range(j): sat.add_clause([-a-i,-a-j])
        for u,v in G.edges:
            a,b=base[u],base[v]
            for i in range(g):
                sat.add_clause([-a-i,b+(i+1)%g,b+(i-1)%g])
                sat.add_clause([-b-i,a+(i+1)%g,a+(i-1)%g])
        for i,v in enumerate(C): sat.add_clause([base[v]+i])
        sat.conf_budget(budget)
        res=sat.solve_limited()
        if res is True:
            model=set(sat.get_model())
            f={v:next(i for i in range(g) if base[v]+i in model) for v in V}
            assert all((f[u]-f[v])%g in (1,g-1) for u,v in G.edges)
        return res
'''
(work/"lad.py").write_text(lib)
exec(lib)
import random, time, json
print("workspace",work,flush=True)
rng=random.Random(3107)
start=time.monotonic()
hard=[]
for h,p,m,cap in [(4,2,5,100),(5,2,5,100),(6,2,5,70),
                  (4,4,3,100),(5,4,3,45),(6,4,3,35)]:
    Ts=templates(h,p)
    sample=Ts if len(Ts)<=cap else rng.sample(Ts,cap)
    print("dimensions",h,p,m,"canonical",len(Ts),"scheduled",len(sample),flush=True)
    for k in (2,3,4):
        stats=Counter()
        for S in sample:
            if time.monotonic()-start>205: break
            G=graph(h,p,S,m,k)
            C=oddcycle(G,p)
            g=len(C)
            if g!=2*k+3:
                stats[('other_g',g)]+=1
                continue
            res=cyclemap(G,C)
            stats[('cyclemap',str(res))]+=1
            if res is not True: hard.append((h,p,S,m,k,str(res)))
        print("k",k,dict(stats),flush=True)
        if time.monotonic()-start>205: break
    if time.monotonic()-start>205: break
(work/"hard.json").write_text(json.dumps(hard))
print("first nonmapped",hard[:8],"total",len(hard),flush=True)
```
