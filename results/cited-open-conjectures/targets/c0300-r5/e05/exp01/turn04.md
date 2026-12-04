```python
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations
from math import lcm
import networkx as nx
import numpy as np
import sympy as sp
from scipy.optimize import linprog
from pysat.solvers import Solver

codes = [
    'IqMAHGQAW','Gr`HOk','Kl_GICW@GCcH','Kr?GHCXQ?GoP',
    'Ml_GGD@E?G_P?PGG_','Ml_IG_@?GQcC@C?`_','Ml`G?C@CgA?PAIH@?',
    'Ml`G_C@?hA?CAD@B?','Mr?GGC`EIO?`?`_O_','Ohe?IC?GG@?JCG?a??WW@',
    'Ol_GGC@OGo?`?`?O_CH?`','Ol_IG_@?GAcC?CAA__OCH',
    'Ol_IG_@?GAcO?H?C@@GGE','Ol`G?C@CgA?@?`?I@?hGC',
    'Ol`G?C@CgA?P?I?@@?XGA','Ol`G_C@?hA?C?D?@@?WGQ',
    'Or?GGC@AIO?`?`_OcC?_`','Or?GGC@GGoh?@@?__GK@@',
    'Or?GGC`EI??@@@AAoG?CH','Or?GGC`EIO?@@@?@OGGCE',
    'Or?GHCHO??`@?D@AOOG`C']
parents = [nx.from_graph6_bytes(s.encode()) for s in codes]
for L in (12,16):
    G = nx.Graph()
    for i in range(L):
        G.add_edges_from([(i,(i+1)%L),(i,L+i),(L+i,L+(i+2)%L)])
    parents.append(G)

def patches():
    for pid,G in enumerate(parents):
        ok,E=nx.check_planarity(G)
        assert ok
        aut=list(nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter())
        def after(v,u):
            s=list(E.neighbors_cw_order(v))
            i=s.index(u)
            return s[i+1:]+s[:i]
        for u,v in sorted(tuple(sorted(e)) for e in G.edges):
            if (u,v)!=min(tuple(sorted((f[u],f[v]))) for f in aut):
                continue
            V=sorted(set(G)-{u,v})
            H=nx.relabel_nodes(G.subgraph(V),dict(zip(V,range(len(V)))),copy=True)
            bd=tuple(V.index(x) for x in after(u,v)+after(v,u))
            autos=list(nx.isomorphism.GraphMatcher(H,H).isomorphisms_iter())
            def canon(t):
                return min(tuple(f[x] for x in t) for f in autos)
            layouts=set()
            for b in (bd,bd[::-1]):
                for i in range(4):
                    a,c,d,e=b[i:]+b[:i]
                    layouts.add(canon((a,c,e,d)))
            groups=Counter()
            for a,b,c,d in layouts:
                groups[min(map(canon,[(a,b,c,d),(b,a,d,c),(c,d,a,b),(d,c,b,a)]))]+=1
            yield (pid,u,v),H,groups

def build(H,t,k):
    n=len(H)
    G=nx.Graph()
    for j in range(k):
        G.add_edges_from((j*n+a,j*n+b) for a,b in H.edges)
        G.add_edges_from((j*n+t[b+2],((j+1)%k)*n+t[b]) for b in range(2))
    assert len(G)==n*k and all(d==3 for _,d in G.degree)
    assert not any(nx.triangles(G).values())
    return G

def integerize(xs):
    a=[F(float(x)).limit_denominator(10**6) for x in xs]
    d=lcm(*(x.denominator for x in a))
    return [int(x*d) for x in a]

def upper(H):
    sets=list(nx.find_cliques(nx.complement(H)))
    M=np.zeros((len(sets),len(H)),dtype=np.int8)
    for i,s in enumerate(sets):
        M[i,s]=1
    lp=linprog(-np.ones(len(H)),A_ub=M,b_ub=np.ones(len(M)),method='highs-ds')
    assert lp.success
    W=integerize(lp.x)
    assert min(W)>=0 and sum(W)
    return F(max(sum(W[v] for v in s) for s in sets),sum(W)),W

def five_two(G):
    def x(v,i): return 1+5*v+i
    with Solver(name='g4') as sat:
        for v in G:
            for c in combinations(range(5),4):
                sat.add_clause([x(v,i) for i in c])
            for c in combinations(range(5),3):
                sat.add_clause([-x(v,i) for i in c])
        for a,b in G.edges:
            for i in range(5): sat.add_clause([-x(a,i),-x(b,i)])
        a,b=next(iter(G.edges))
        if not sat.solve(assumptions=[x(a,0),x(a,1),x(b,2),x(b,3)]): return False
        yes=set(sat.get_model())
        s={v:sum(1<<i for i in range(5) if x(v,i) in yes) for v in G}
        assert all(m.bit_count()==2 for m in s.values())
        assert all(not(s[a]&s[b]) for a,b in G.edges)
        return True

def tabulate(H,t):
    n=len(H)
    blocks=[]
    for mask in range(16):
        S=[v for i,v in enumerate(t) if mask>>i&1]
        if any(H.has_edge(a,b) for a,b in combinations(S,2)): continue
        free=set(H)-set(t)
        for v in S: free.difference_update(H[v])
        sets=[S+list(s) for s in nx.find_cliques(nx.complement(H.subgraph(free)))] if free else [S]
        M=np.zeros((len(sets),n),dtype=np.int8)
        ms=[]
        for i,s in enumerate(sets):
            M[i,s]=1
            ms.append(sum(1<<v for v in s))
        blocks.append((mask,M,ms))
    return blocks

def optimize(H,t,k,blocks,W0):
    n=len(H)
    def price(w):
        T={}
        for mask,M,ms in blocks:
            vals=M@w
            i=int(np.argmax(vals))
            z=vals[i].item() if hasattr(vals[i],'item') else vals[i]
            r=mask>>2
            for p in range(4):
                if not(p&mask&3) and ((p,r) not in T or z>T[p,r][0]):
                    T[p,r]=z,ms[i]
        wins=[]
        for start in range(4):
            dp={start:(0,())}
            for _ in range(k):
                nxt={}
                for (p,r),(z,m) in T.items():
                    if p in dp:
                        val=dp[p][0]+z
                        if r not in nxt or val>nxt[r][0]:
                            nxt[r]=(val,dp[p][1]+(m,))
                dp=nxt
            if start in dp: wins.append(dp[start])
        return wins
    paths={}
    def add(w):
        wins=price(w)
        for z,path in wins:
            c=tuple(sum((m>>i)&1 for m in path) for i in range(n))
            paths[c]=path
        return max(z for z,path in wins)
    add(np.array(W0,dtype=object))
    add(np.ones(n))
    for w in np.eye(n): add(w)
    for _ in range(1000):
        C=list(paths)
        M=np.array(C)
        lp=linprog([0]*n+[1],A_ub=np.column_stack((M,-np.ones(len(C)))),
                   b_ub=np.zeros(len(C)),A_eq=[[1]*n+[0]],b_eq=[1],method='highs-ds')
        assert lp.success
        z=add(np.round(lp.x[:n],12))
        if z>lp.fun+1e-8: continue
        W=integerize(lp.x[:n])
        assert min(W)>=0 and sum(W)>0
        z=max(v for v,path in price(np.array(W,dtype=object)))
        q=F(z,k*sum(W))
        ix=np.flatnonzero(-lp.ineqlin.marginals>1e-10)
        cnt=M[ix].T
        for j in ix:
            path=paths[C[j]]
            for a,m in enumerate(path):
                assert all(not(m>>u&1 and m>>v&1) for u,v in H.edges)
                assert all(not(m>>t[h+2]&1 and path[(a+1)%k]>>t[h]&1) for h in (0,1))
            assert C[j]==tuple(sum((m>>i)&1 for m in path) for i in range(n))
        mass=-lp.ineqlin.marginals[ix]
        y=integerize(mass)
        def certified(y):
            return min(y)>=0 and sum(y)>0 and all(
                sum(int(c)*m for c,m in zip(row,y))>=q*k*sum(y) for row in cnt)
        if not certified(y):
            A=sp.Matrix([[1]*len(ix)]+cnt[np.abs(cnt@mass-float(k*q))<1e-8].tolist())
            b=sp.Matrix([1]+[sp.Rational(q.numerator*k,q.denominator)]*(A.rows-1))
            inds=A.T.rref()[1]
            assert len(inds)==len(ix)
            sol=A[list(inds),:].inv()*b[list(inds),:]
            den=lcm(*(int(x.q) for x in sol))
            y=[int(x*den) for x in sol]
        assert certified(y)
        return q,W,z,[(m,paths[C[j]]) for j,m in zip(ix,y)]
    raise RuntimeError("iteration limit")

def independently_verify(G,W):
    # Component splitting and branching on positive-weight vertices only.
    adj=[sum(1<<j for j in G[i]) for i in range(len(G))]
    @cache
    def mw(S):
        if not S: return 0
        comp=pending=S&-S
        while pending:
            b=pending&-pending
            pending-=b
            v=b.bit_length()-1
            new=adj[v]&S&~comp
            pending|=new
            comp|=new
        if comp!=S: return mw(comp)+mw(S^comp)
        i=max((j for j in range(len(G)) if S>>j&1),key=lambda j:(adj[j]&S).bit_count())
        R=S^(1<<i)
        return max(mw(R),W[i]+mw(R&~adj[i]))
    return mw(sum(1<<i for i,v in enumerate(W) if v))

hist,exceptional,failed=Counter(),Counter(),[]
minex={}
for desc,H,groups in patches():
    ub,W0=upper(H)
    for t,count in groups.items():
        variants=[(t,False)]
        if desc==(14,13,14):
            J=H.copy()
            J.add_edges_from([(-1,t[0]),(-1,t[1]),(-2,t[2]),(-2,t[3])])
            if len(list(nx.node_disjoint_paths(J,-1,-2)))<2:
                variants.append((t[:2]+t[2:][::-1],True))
        for ports,twisted in variants:
            blocks=None
            for k in (3,5,7):
                G=build(H,ports,k)
                if not nx.check_planarity(G)[0]:
                    assert twisted
                    exceptional['nonplanar',k]+=count
                    continue
                dist=None
                if nx.is_bipartite(G):
                    q=F(1,2)
                elif ub==F(2,5) and not twisted and k>3:
                    q=ub  # All these layouts certified at 2/5 in run 3.
                elif ub==F(2,5) and five_two(G):
                    q=ub
                else:
                    if blocks is None: blocks=tabulate(H,ports)
                    q,W,z,dist=optimize(H,ports,k,blocks,W0)
                    if ub==F(2,5): failed.append((desc,ports,k,str(q),twisted))
                    if q<F(3,8):
                        assert independently_verify(G,W*k)==z and 8*z<3*k*sum(W)
                        print("COUNTEREXAMPLE:",sorted(G.edges()),W*k,z,flush=True)
                        raise SystemExit
                (exceptional if twisted else hist)[k,str(q)]+=count
                if dist is not None and (k not in minex or q<minex[k][0]):
                    minex[k]=(q,desc,ports,W,z,len(dist))
    if desc[0]>=21:
        print("finished large patch",desc,flush=True)
print("A^k all straight, exact:",sorted(hist.items()))
print("additional one-twist cases without two rails:",sorted(exceptional.items()))
print("cases needing more than a 5:2 coloring at patch upper 2/5:",failed)
print("minimum LP exemplars:",minex)
```
