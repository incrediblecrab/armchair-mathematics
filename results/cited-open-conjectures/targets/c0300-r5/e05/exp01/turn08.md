```python
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations
from math import gcd, lcm

import networkx as nx
import numpy as np
import sympy as sp
from scipy.linalg import qr
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, hstack, vstack, csc_matrix

# Unrestricted closed-cycle LP for the remaining hard-layout pairs.
# A local row variable specifies one independent set, with its exact
# boundary mask. A path column specifies terminal-mask counts for an
# actual closed walk. Independently filling the occurrences of each
# mask from its conditional local row distribution realizes the LP.
parents = {9:nx.from_graph6_bytes(b'Ohe?IC?GG@?JCG?a??WW@'),
           20:nx.from_graph6_bytes(b'Or?GHCHO??`@?D@AOOG`C')}
for pid,L in [(21,12),(22,16)]:
    G=nx.Graph()
    for i in range(L):
        G.add_edges_from([(i,(i+1)%L),(i,L+i),(L+i,L+(i+2)%L)])
    parents[pid]=G

@cache
def patch(desc):
    pid,u,v=desc
    G=parents[pid]
    V=sorted(set(G)-{u,v})
    H=nx.relabel_nodes(G.subgraph(V),dict(zip(V,range(len(V)))),copy=True)
    bs=tuple(sorted(x for x,d in H.degree if d==2))
    assert len(bs)==4
    aut=[tuple(f[x] for x in range(len(H))) for f in
         nx.isomorphism.GraphMatcher(H,H).isomorphisms_iter()]
    return H,bs,aut

def canon(desc,t):
    return min(tuple(f[x] for x in t) for f in patch(desc)[2])

def flip(desc,t):
    return canon(desc,(t[1],t[0],t[3],t[2]))

# Include all two-by-two combinations when reconstructing the truncated
# tail of run 7, even those already certified in that run.
hard=[]
soft=[]
for dest,d,t in [
    (hard,(22,0,1),(0,15,14,13)),(hard,(22,0,16),(0,14,16,28)),
    (hard,(22,16,18),(0,28,2,18)),
    (soft,(9,0,1),(0,2,5,3)),(soft,(20,0,14),(0,1,12,5)),
    (soft,(21,0,1),(0,10,11,9)),(soft,(21,0,12),(0,12,10,20))]:
    dest.extend((d,v) for v in sorted({canon(d,t),flip(d,t)}))
assert len(hard)==6 and len(soft)==8
pairs=[(a,b) for a in hard for b in soft]+[(a,b) for i,a in enumerate(hard) for b in hard[i:]]
def pair_key(a,b):
    orbit=[]
    for f in (False,True):
        for r in (False,True):
            vs=[]
            for d,t in (a,b):
                if f: t=(t[1],t[0],t[3],t[2])
                if r: t=t[2:]+t[:2]
                vs.append((d,canon(d,t)))
            orbit.append(tuple(sorted(vs, key=lambda x:(-x[0][0],x))))
    return min(orbit)
groups=Counter(pair_key(a,b) for a,b in pairs)
print("layout pairs and equivalence groups",len(pairs),len(groups),flush=True)

def integerize(xs):
    a=[F(float(x)).limit_denominator(10**7) for x in xs]
    den=lcm(*(x.denominator for x in a))
    w=[int(den*x) for x in a]
    g=gcd(*w)
    assert g
    return tuple(x//g for x in w)

@cache
def rawdata(d):
    H,bd,_=patch(d)
    ns=list(range(len(H)))
    maximal=list(nx.find_cliques(nx.complement(H)))
    M=np.zeros((len(maximal),len(H)),np.int8)
    for i,s in enumerate(maximal): M[i,s]=1
    lp=linprog(-np.ones(len(H)),A_ub=M,b_ub=np.ones(len(M)),method="highs-ds")
    assert lp.success
    W=integerize(lp.x)
    z=max(sum(W[v] for v in s) for s in maximal)
    assert min(W)>=0 and sum(W)>0
    rows=[]
    for m in range(16):
        S=[v for i,v in enumerate(bd) if m>>i&1]
        if any(H.has_edge(a,b) for a,b in combinations(S,2)): continue
        free=set(H)-set(bd)
        for v in S: free.difference_update(H[v])
        cs=nx.find_cliques(nx.complement(H.subgraph(free))) if free else [()]
        for c in cs:
            s=tuple(sorted(S+list(c)))
            assert all(not H.has_edge(a,b) for a,b in combinations(s,2))
            rows.append((m,s,sum(W[v] for v in s)==z))
    return W,z,rows

@cache
def local(dt,restricted):
    d,t=dt
    H,bd,_=patch(d)
    W,z,rows=rawdata(d)
    p=[bd.index(v) for v in t]
    cv=[sum((m>>b&1)<<i for i,b in enumerate(p)) for m in range(16)]
    return [(cv[m],s) for m,s,tight in rows if not restricted or tight]

def graph(pair,k):
    blocks=pair*k
    G=nx.Graph()
    off=np.cumsum([0]+[len(patch(d)[0]) for d,t in blocks]).tolist()
    G.add_nodes_from(range(off[-1]))
    for j,(d,t) in enumerate(blocks):
        G.add_edges_from((off[j]+a,off[j]+b) for a,b in patch(d)[0].edges)
        h=(j+1)%len(blocks)
        for u in range(2):
            G.add_edge(off[j]+t[u+2],off[h]+blocks[h][1][u])
    assert nx.is_connected(G) and all(d==3 for _,d in G.degree)
    assert not any(nx.triangles(G).values()) and nx.check_planarity(G)[0]
    return G

def rational_certificate(E,e,B,b,x):
    ix=np.flatnonzero(x>1e-11)
    D=vstack([E[:,ix],B[:,ix]]).toarray().astype(np.int64)
    rhs=np.r_[e,b].astype(np.int64)
    def verify(y):
        if not len(y) or min(y)<0: return False
        den=lcm(*(v.denominator for v in y))
        v=D.astype(object)@np.array([int(a*den) for a in y],dtype=object)
        return all(v[i]==int(rhs[i])*den for i in range(len(e))) and all(
            v[i]<=int(rhs[i])*den for i in range(len(e),len(rhs)))
    y=[F(float(a)).limit_denominator(10**7) for a in x[ix]]
    if verify(y): return True
    active=np.r_[np.arange(len(e)),len(e)+np.flatnonzero(
        np.abs(D[len(e):]@x[ix]-b)<1e-7)]
    if len(active)<len(ix): return False
    piv=qr(D[active].T.astype(float),pivoting=True,mode='economic')[2][:len(ix)]
    sel=active[piv]
    A=sp.Matrix(D[sel].tolist()).to_DM()
    bb=sp.Matrix([int(rhs[i]) for i in sel]).to_DM().convert_to(A.domain)
    if not A.det(): return False
    num,den=A.solve_den(bb)
    return verify([F(int(v),int(den)) for v in num.to_Matrix()])

def paths_for(rewards,masks,k):
    # Four possibilities for the last right mask. Optimize only walks
    # ending at that same mask, recording the maximizing terminal path.
    tables=[]
    for ms,ws in zip(masks,rewards):
        T={}
        for m in ms:
            r=m>>2
            for p in range(4):
                if p&m&3: continue
                if (p,r) not in T or ws[m]>T[p,r][0]:
                    T[p,r]=(ws[m],m)
        tables.append(T)
    ans=[]
    for start in range(4):
        dp={start:(0,())}
        for T in tables*k:
            nxt={}
            for (p,r),(z,m) in T.items():
                if p not in dp: continue
                c=(dp[p][0]+z,dp[p][1]+(m,))
                if r not in nxt or c>nxt[r]: nxt[r]=c
            dp=nxt
        if start in dp: ans.append(dp[start])
    return ans

@cache
def terminal_upper(dt,W):
    return tuple(max((sum(W[v] for v in s) for m,s in local(dt,False) if m==i),
                     default=-1) for i in range(16))

def opt(pair,k,restricted):
    sizes=[len(patch(d)[0]) for d,t in pair]
    localrows=[local(dt,restricted and dt[0][0]==22) for dt in pair]
    masks=[sorted({m for m,s in rows}) for rows in localrows]
    assert all(0 in ms for ms in masks)
    vs=[]; es=[]; bs=[]
    for j,rows in enumerate(localrows):
        for m,s in rows:
            i=len(vs); vs.append((j,m,s))
            es.append((j*16+m,i))
            bs.extend((v+j*sizes[0],i) for v in s)
    n=sum(sizes)
    N=len(vs)
    def mat(edges,shape,val):
        r,c=zip(*edges)
        return coo_matrix((np.full(len(r),val,dtype=np.int64),(r,c)),shape=shape).tocsc()
    L=mat(es,(33,N),k)
    B=mat(bs,(n,N),-1)
    pool={}
    def add(path):
        assert len(path)==2*k and all(m in masks[i%2] for i,m in enumerate(path))
        assert not any((path[i]>>2)&path[(i+1)%len(path)] for i in range(len(path)))
        c=[0]*32
        for i,m in enumerate(path): c[i%2*16+m]+=1
        pool[tuple(c)]=path
    add((0,)*(2*k))
    for j,ms in enumerate(masks):
        for m in ms:
            path=[0]*(2*k)
            path[j]=m
            add(tuple(path))
    for repeat in range(1000):
        C=list(pool)
        P=csc_matrix(np.row_stack([-np.array(C,dtype=np.int64).T,np.ones(len(C),dtype=np.int64)]))
        E=hstack([L,P,csc_matrix((33,1),dtype=np.int64)],format='csc')
        U=hstack([B,csc_matrix((n,len(C)),dtype=np.int64),
                  csc_matrix(np.ones((n,1),dtype=np.int64))],format='csc')
        e=[0]*32+[1]
        lp=linprog([0]*(N+len(C))+[-1],A_eq=E,b_eq=e,A_ub=U,b_ub=np.zeros(n),
                   method='highs-ds')
        assert lp.success,lp.message
        qnum=lp.x[-1]
        eq=lp.eqlin.marginals
        if not (restricted and qnum>=11/28-1e-9):
            old=len(pool)
            for z,path in paths_for((-eq[:16],-eq[16:32]),masks,k):
                if z>-eq[32]+1e-9: add(path)
            if len(pool)>old: continue
        if restricted:
            if qnum<11/28-1e-8: return None
            q=F(11,28)
            W,z,_=rawdata(pair[0][0])
            assert F(z,sum(W))==q
            W=tuple(W)+(0,)*sizes[1]
        else:
            W=integerize(-lp.ineqlin.marginals)
            assert min(W)>=0 and sum(W)>0
            rewards=[terminal_upper(pair[0],W[:sizes[0]]),terminal_upper(pair[1],W[sizes[0]:])]
            ms=[[i for i,x in enumerate(a) if x>=0] for a in rewards]
            z=max(v for v,path in paths_for(rewards,ms,k))
            q=F(z,k*sum(W))
            assert abs(float(q)-qnum)<1e-8,(q,qnum)
        # Discard objective variable, impose the claimed marginal exactly.
        V=U[:,:-1]*q.denominator
        assert rational_certificate(E[:,:-1],e,V,[-q.numerator]*n,lp.x[:-1]), (pair,k,q)
        return q,W,repeat+1,len(C)
    raise RuntimeError("pricing did not converge")

def independent_check(G,W):
    adj=[sum(1<<j for j in G[i]) for i in range(len(G))]
    @cache
    def mw(S):
        if not S: return 0
        C=P=S&-S
        while P:
            b=P&-P; P-=b
            more=adj[b.bit_length()-1]&S&~C
            C|=more; P|=more
        if C!=S: return mw(C)+mw(S^C)
        i=max((j for j in range(len(G)) if S>>j&1),key=lambda j:(adj[j]&S).bit_count())
        R=S^(1<<i)
        return max(mw(R),W[i]+mw(R&~adj[i]))
    return mw(sum(1<<i for i,w in enumerate(W) if w))

hist=Counter()
depressed=[]
for pair,mult in groups.items():
    line=[]
    for k in (3,5,7):
        G=graph(pair,k)
        sol=opt(pair,k,True)
        if sol is None: sol=opt(pair,k,False)
        q,W,it,nc=sol
        hist[k,str(q)]+=mult
        line.append((k,str(q),it,nc))
        if q<F(11,28):
            depressed.append((pair,k,str(q),mult))
        if q<F(3,8):
            full=W*k
            val=independent_check(G,full)
            assert F(val,sum(full))==q and 8*val<3*sum(full)
            print("COUNTEREXAMPLE:",sorted(G.edges()),full,val,flush=True)
            raise SystemExit
    print("pair",pair,"multiplicity",mult,"(k,opt,rounds,paths)",line,flush=True)
print("exact unrestricted optima for the 69 targeted pairs per k:",sorted(hist.items()))
print("below local upper bound:",depressed)
```
