```python
import itertools as it
import math, time
from collections import Counter
from fractions import Fraction
from functools import lru_cache

import networkx as nx
import numpy as np
from pysat.solvers import Solver
from pysat.card import CardEnc
from scipy.optimize import linprog

start=time.monotonic()
G=nx.icosahedral_graph()
E=sorted(tuple(sorted(e)) for e in G.edges())
ix={e:i for i,e in enumerate(E)}
def edge(a,b): return ix[tuple(sorted((a,b)))]
u,v=np.array(E).T
B=(np.arange(4096)[:,None]>>np.arange(12))&1
D=B[:,u]^B[:,v]
S=1-2*B
def walk(path,holes):
    a,b=path[0],path[-1]
    if len(path)>=3 and a in G[b]:
        if path[1]<b: yield tuple(edge(i,j) for i,j in zip(path,path[1:]+path[:1]))
        if holes: return
    if not holes and len(path)>=11: return
    for j in G[b]:
        if j>a and j not in path and (not holes or all(j not in G[h] for h in path[1:-1])):
            yield from walk(path+[j],holes)
ind=[c for a in G for c in walk([a],True)]
long=[c for a in G for c in walk([a],False) if len(c)==11]
autos=np.array([[edge(f[a],f[b]) for a,b in E] for f in nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter()])
# Exactly eight unit edges on an 11-cycle: two arcs of length 2 and one of length 3.
# L=15, proper residual=4, edgewise-best residual=6. Search for genuinely joint obstructions.
seen=set(); reps=[]
for c in long:
    key=tuple(sorted(c))
    if key not in seen:
        seen.update(tuple(sorted(f[list(c)])) for f in autos)
        reps.append(c)
seen=set(); witnesses=[]
for c in reps:
    for exc in it.combinations(c,3):
        for j in exc:
            w=tuple(sorted((i,3 if i==j else 1 if i in exc else 4) for i in c))
            if w not in seen:
                ii,pp=zip(*w)
                seen.update(tuple(sorted(zip(f[list(ii)],pp))) for f in autos)
                witnesses.append(w)
rng=np.random.default_rng(433018)
rng.shuffle(witnesses)
print("11-cycle representatives, labeled witnesses, witness orbits:",len(reps),len(seen),len(witnesses),flush=True)

s=Solver(name="cadical195")
top=1; s.add_clause([1])
def new():
    global top
    top+=1
    return top
q=[[new() for _ in range(3)] for e in E]
for a,b,c in q: s.add_clause([-b,a]); s.add_clause([-c,b])
units=[z[-1] for z in q]
cn=CardEnc.atmost(units,8,top_id=top,encoding=1)
top=cn.nv; s.append_formula(cn.clauses)
def clause(*args):
    if 1 not in args: s.add_clause([x for x in args if x!=-1])
@lru_cache(None)
def le(ts,r):
    if r<0: return -1
    if r>=3*len(ts): return 1
    if len(ts)==1:
        t=ts[0]
        return -q[t-1][r] if t>0 else q[-1-t][2-r]
    h=new(); m=len(ts)//2; a,b=ts[:m],ts[m:]
    for k in range(max(0,r+1-3*len(b)),min(3*len(a),r+1)+1):
        clause(-h,le(a,k-1),le(b,r-k))
    for k in range(max(0,r-3*len(b)),min(3*len(a),r)+1):
        clause(h,-le(a,k),-le(b,r-k))
    return h
row=[]; lits=[]
for c in ind:
    c=sorted(c)
    for k in range(1,len(c)+1,2):
        for f0 in it.combinations(c,k):
            f=set(f0); base=2*len(c)-k
            ts=tuple(-(i+1) if i in f else i+1 for i in c)
            clause(-le(ts,(7-base)//2))
            lits.append([le(ts,(L-base)//2) for L in (9,11,15)])
            row.append([1 if (i+1) in ts else -1 if -(i+1) in ts else 0 for i in range(30)])
R=np.array(row); l9,l11,l15=np.array(lits).T
def wide(h,*tails):
    a=set(h)
    for t in tails: a.update(t.tolist())
    a.discard(-1)
    if 1 not in a: s.add_clause(sorted(a))
for i in range(30):
    wide([-q[i][0],q[i][2]],l9[R[:,i]!=0])
for i,j in it.combinations(range(30),2):
    for sg in (-1,1):
        a=abs(R[:,i]+sg*R[:,j])
        wide([-q[i][0],q[i][2],-q[j][0],q[j][2]],l9[a==1],l11[a==2])
neg=(R<0).sum(axis=1)
for d in D[:2048]:
    h=neg+R@d
    wide([units[i] for i in np.flatnonzero(d==0)],l11[h==3],l15[h==5])
def fix(i,p):
    return ([q[i][p-2]] if p>1 else [])+([-q[i][p-1]] if p<4 else [])
def ints(vals):
    f=[Fraction(float(x)).limit_denominator(10**6) for x in vals]
    h=math.lcm(*(x.denominator for x in f))
    return h,np.array([int(h*z) for z in f],dtype=object)
U=np.concatenate((D,1-D),axis=1).T
def price(p):
    rhs=np.r_[2*p,9-2*p]
    r=linprog(-np.ones(4096),A_ub=U,b_ub=rhs,A_eq=S.T,b_eq=np.ones(12),method="highs")
    assert r.success
    ids=np.flatnonzero(r.x>1e-9); h,x=ints(r.x[ids])
    assert min(x)>=0 and all(S[ids].T@x==h) and all(U[:,ids]@x<=rhs*h)
    g,y=ints(-np.r_[r.eqlin.marginals,r.ineqlin.marginals])
    assert min(y[12:])>=0 and min(S@y[:12]+U.T@y[12:])>=g
    T=Fraction(int(sum(x)),h)
    assert T==Fraction(int(sum(y[:12])+rhs@y[12:]),g)
    chi=2*T/(T-1)
    if T<7:
        # Project the dual onto the actual expanded graph; verify independent weights by terminal masks.
        z=y[:12]; w=y[12:]; a=2*z.copy()
        for i,(b,c) in enumerate(E):
            a[b]+=w[i]+w[30+i]; a[c]+=w[i]+w[30+i]
        a=np.maximum(a,0); weights=2*w
        W=sum(a)+sum((rhs-1)*weights)
        valid=~np.any(B[:,u[p==4]]*B[:,v[p==4]],axis=1)
        ends=B[:,u]+B[:,v]
        A=max((B@a+((rhs-np.c_[ends,ends])//2)@weights)[valid])
        assert 3*W>7*A
        print("WIN",p.tolist(),a.tolist(),weights.tolist(),W,A,flush=True)
    return str(chi)

def minodd(a,b):
    d=np.full((24,24),999); np.fill_diagonal(d,0)
    for x in (0,12):
        for y,w in ((x,a),(12-x,b)):
            d[u+x,v+y]=w; d[v+x,u+y]=w
    for j in range(24): d=np.minimum(d,d[:,j,None]+d[j,None,:])
    return int(d[np.arange(12),np.arange(12)+12].min())

def skeleton(w):
    H=nx.Graph(); H.add_nodes_from(G)
    H.add_edges_from(E[i] for i,p in w if p==4)
    if not nx.is_bipartite(H): return None
    col=nx.bipartite.color(H)
    comp={v:min(g) for g in nx.connected_components(H) for v in g}
    sig=np.array([col[a]^col[b] for a,b in E])
    groups={}
    for i,(a,b) in enumerate(E):
        e=tuple(sorted((comp[a],comp[b])))
        groups.setdefault(e,[]).append(i)
    return sig,groups

def palette(p):
    allowed=np.flatnonzero(np.all(D[:2048,p==4],axis=1))
    ds=D[allowed]
    # Integral thresholds for each oriented component-pair distance.
    # This is an exact relaxation: for fixed classes all interval endpoints are integers.
    with Solver(name="cadical195") as h:
        h.add_clause([1]); n=1
        def var():
            nonlocal n
            n+=1; return n
        cs=[[var() for _ in range(4)] for a in G]
        for c in cs:
            h.add_clause(c)
            for a,b in it.combinations(c,2): h.add_clause([-a,-b])
        h.add_clause([cs[0][0]])
        ts=[var() for _ in E]
        for i,(a,b) in enumerate(E):
            for j in range(4):
                h.add_clause([-cs[a][j],-cs[b][j],-ts[i]])
                h.add_clause([-cs[a][j],cs[b][j],ts[i]])
            if p[i]==4: h.add_clause([ts[i]])
        def add(*ls):
            if 1 not in ls: h.add_clause([z for z in ls if z!=-1])
        table={}
        for i in range(30):
            col=ds[:,i]; flip=int(col[0]); key=tuple(col^flip)
            if not any(key): zz=[-1]*5
            else:
                if key not in table:
                    table[key]=[var() for _ in range(5)]
                    for a,b in zip(table[key],table[key][1:]): add(a,-b)
                zz=table[key]
            if flip: zz=[-j for j in zz[::-1]]
            def ge(k): return 1 if k<=0 else -1 if k>5 else zz[k-1]
            for t in (0,1):
                off=-ts[i] if t else ts[i]
                add(off,ge(2*p[i]-2-t)); add(off,-ge(2*p[i]-t+1))
        count=0
        while h.solve():
            m=set(h.get_model()); t=np.array([int(x in m) for x in ts])
            lo=2*p-2-t; hi=2*p-t
            # Find a signed cycle to exclude, without relying on numerical LP infeasibility.
            if minodd(hi,5-lo)<5:
                found=False
                def dfs(root,a,vis,path,parity,cost):
                    if path and a==root:
                        return path if parity else None
                    for b in G[a]:
                        if b<root or (b!=root and b in vis): continue
                        i=edge(a,b)
                        for odd,z in ((0,hi[i]),(1,5-lo[i])):
                            if cost+z<5:
                                r=dfs(root,b,vis|{b},path+[(i,odd)],parity^odd,cost+z)
                                if r is not None: return r
                    return None
                for a in G:
                    bad=dfs(a,a,{a},[],0,0)
                    if bad:
                        ids={i for i,f in bad}
                        h.add_clause([-ts[i] if t[i] else ts[i] for i in ids])
                        found=True; break
                assert found
                count+=1
                continue
            r=linprog(np.zeros(len(ds)),A_eq=np.ones((1,len(ds))),b_eq=[5],
                      A_ub=np.r_[ds.T,-ds.T],b_ub=np.r_[hi,-lo],method="highs")
            assert r.success,r.message
            den,x=ints(r.x); val=ds.T@x
            assert min(x)>=0 and sum(x)==5*den and all(lo*den<=val) and all(val<=hi*den)
            cert=([next(j for j in range(4) if cs[a][j] in m) for a in range(12)],
                  [(int(a),str(Fraction(b,den))) for a,b in zip(allowed,x) if b])
            return 'feasible',count,cert
        return 'joint obstruction',count,None

stats=Counter(); priced=Counter(); examples={}; profiles=set()
for k,w in enumerate(witnesses):
    if time.monotonic()-start>225 or len(profiles)>=500: break
    stats["witness orbits tried"]+=1
    sk=skeleton(w)
    if sk is None: stats["odd unit skeleton"]+=1; continue
    sig,groups=sk
    # In the parity double cover, units have best half-cost zero. A signed
    # odd walk of half-cost <=2 then uses one cost-1/2 arc or two cost-1 arcs.
    gate=new()
    for (a,b),ids in groups.items():
        if a==b:
            for i in ids:
                s.add_clause([-gate,q[i][1] if sig[i] else -q[i][0]])
        else:
            for i,j in it.combinations(ids,2):
                for pi,pj in it.product((1,3),repeat=2):
                    if ((pi==3)^(pj==3)) != (sig[i]^sig[j]):
                        s.add_clause([-gate]+[-x for x in fix(i,pi)+fix(j,pj)])
    ass=[gate]+[x for i,p in w for x in fix(i,p)]
    s.conf_budget(2500)
    ans=s.solve_limited(assumptions=ass)
    if ans:
        m=set(s.get_model())
        p=np.array([1+sum(x in m for x in z) for z in q])
        key="".join(map(str,p))
        if key not in profiles:
            profiles.add(key)
            assert minodd(2*p,9-2*p)==9 and minodd(2*p,8-2*p)>=5
            assert minodd(2*p-1,8-2*p)<5
            verdict,n,cert=palette(p)
            chi=price(p)
            stats[verdict]+=1; priced[verdict,chi]+=1
            if (verdict,chi) not in examples:
                examples[verdict,chi]=(key,n,cert)
                print("first",verdict,chi,key,"cycle exclusions",n,"certificate",cert,flush=True)
    else: stats["UNSAT" if ans is False else "SAT budget"]+=1
    s.add_clause([-gate])
print("exact sample counts",dict(stats),"unrestricted optima",dict(priced),"distinct profiles",len(profiles),flush=True)
```
