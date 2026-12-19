```python
from pathlib import Path
import sys
work = Path("/tmp/digraph314-wlqk1b33")
sys.path.insert(0, str(work))
src = r'''
from core import *
import numpy as np
from functools import lru_cache
from pysat.formula import IDPool
from pysat.card import CardEnc
from pysat.solvers import Solver
from time import monotonic

ALL = (1<<14)-1
bc = np.array([i.bit_count() for i in range(ALL+1)], dtype=np.int16)

@lru_cache(maxsize=2)
def table(p):
    X,Y=[],[]
    for s,t in combinations(range(14),2):
        rem=ALL^(1<<s)^(1<<t)
        x=rem
        while x:
            y=rem^x
            if 2<=x.bit_count()<=10:
                X.append(x); Y.append(y)
            x=(x-1)&rem
    X=np.array(X,np.uint16); Y=np.array(Y,np.uint16)
    P=(1<<p)-1; Q=ALL^P
    cross={(u,v): ((X&(1<<u))!=0)&((Y&(1<<v))!=0)
           for u in range(p,14) for v in range(p)}
    return X,Y,bc[X],bc[X&P],bc[Y&P],bc[X&Q],bc[Y&Q],cross

def table_domains(p,q,l,H,bounds):
    X,Y,size,xp,yp,xq,yq,cross=table(p)
    deg=[0]*14
    for u,v in H: deg[u]+=1; deg[v]+=1
    count=np.zeros(len(X),np.uint8)
    for e in H: count+=cross[e]
    good=count==1
    # Light arcs needed by P rows in X and Q columns in Y are disjoint.
    row=np.maximum(0,3-(p-yp-1))
    col=np.maximum(0,3-(q-xq-1))
    good &= (row*xp+col*yq<=l)
    good &= ((xp==0)|(row<=l-2)) & ((yq==0)|(col<=l-2))
    for u in range(p,14):
        good &= ((X&(1<<u))==0)|(q-yq-1+deg[u]>=4)
    for v in range(p):
        good &= ((Y&(1<<v))==0)|(p-xp-1+deg[v]>=4)
    lo,hi=bounds
    return [(X[idx],Y[idx]) for i,e in enumerate(H)
            for idx in [good & cross[e] & (size>=lo[i]) & (size<=hi[i])]]

def upward(masks):
    a=np.zeros(ALL+1,np.bool_)
    a[masks]=True
    for j in range(14):
        b=a.reshape(-1,2,1<<j)
        b[:,1,:]|=b[:,0,:]
    return a

def reduce_domains(p,q,l,H,domains):
    inc=[[] for _ in range(14)]
    for i,(u,v) in enumerate(H):
        inc[u].append(i); inc[v].append(i)
    P=(1<<p)-1
    while all(len(x) for x,y in domains):
        keep=[np.ones(len(x),np.bool_) for x,y in domains]
        caps=[]
        cache=[]
        for v,I in enumerate(inc):
            head=v<p; d=len(I); part=p if head else q
            own=P if head else ALL^P
            masks=[domains[i][0 if head else 1] for i in I]
            vals=[(bc[M],bc[M&own],bc[M&(ALL^own)]) for M in masks]
            minima=[tuple(int(z.min()) for z in V) for V in vals]
            total=tuple(sum(a) for a in zip((0,0,0),*minima))
            cap=min(part-1+d-total[1],13+d-total[0])
            caps.append(cap)
            cache.append((vals,minima,total))
            if d>1:
                supers=[upward(M) for M in masks]
                for a,i in enumerate(I):
                    complement=ALL^masks[a]
                    for b in range(d):
                        if b!=a:
                            keep[i]&=supers[b][complement]
        sums=(sum(caps[:p]),sum(caps[p:]))
        targets=(3*p-l+len(H),3*q-l+len(H))
        if any(s<t for s,t in zip(sums,targets)):
            return None
        for v,I in enumerate(inc):
            head=v<p; d=len(I); part=p if head else q
            vals,minima,total=cache[v]
            g=int(not head)
            lower=max(4,d,targets[g]-(sums[g]-caps[v]))
            if caps[v]<lower:
                return None
            budgets=(13+d-lower,part-1+d-lower,14-part)
            for a,i in enumerate(I):
                for j in range(3):
                    keep[i] &= vals[a][j]<=budgets[j]-total[j]+minima[a][j]
        if all(np.all(k) for k in keep):
            return domains
        domains=[(x[k],y[k]) for (x,y),k in zip(domains,keep)]
    return None

def cnf(p,q,l,H,domains):
    pool=IDPool()
    C=[]
    def card(lits,op,b):
        lits=list(lits)
        if op=='eq':
            card(lits,'le',b); card(lits,'ge',b); return
        if op=='ge':
            card([-i for i in lits],'le',len(lits)-b); return
        if b<0: C.append([])
        elif b==0: C.extend([[-i] for i in lits])
        elif b<len(lits):
            C.extend(CardEnc.atmost(lits,b,vpool=pool).clauses)
    A={(u,v):pool.id(('a',u,v)) for u in range(14) for v in range(14)
       if u!=v and (u<p or v>=p or (u,v) in H)}
    C.extend([[A[e]] for e in H])
    for u in range(14):
        out=[a for (v,w),a in A.items() if u==v]
        inn=[a for (v,w),a in A.items() if u==w]
        card(out,'eq' if u<p else 'ge',3 if u<p else 4)
        card(inn,'ge' if u<p else 'eq',4 if u<p else 3)
    L={(u,v):a for (u,v),a in A.items() if u<p<=v}
    card(L.values(),'eq',l)
    if l==3:
        for i in range(14):
            card([a for e,a in L.items() if i in e],'le',1)
    for u,v in combinations(range(14),2):
        C.append([a for e,a in L.items() if u not in e and v not in e])
    XX=[]; YY=[]
    for i,(t,h) in enumerate(H):
        B=[pool.id(('x',i,u)) for u in range(14)]
        D=[pool.id(('y',i,u)) for u in range(14)]
        XX.append(B); YY.append(D)
        x,y=domains[i]
        # An extensional table on the smaller side projection; the opposite
        # side can use implicit separator and crossing constraints.
        for M,vs in ((x,B),(y,D)):
            unique=np.unique(M)
            mn=int(bc[unique].min()); mx=int(bc[unique].max())
            card(vs,'ge',mn); card(vs,'le',mx)
            common=int(np.bitwise_and.reduce(unique))
            union=int(np.bitwise_or.reduce(unique))
            for u,a in enumerate(vs):
                if common&(1<<u): C.append([a])
                if not union&(1<<u): C.append([-a])
            if 1<len(unique)<=100:
                selectors=[]
                for mask in map(int,unique):
                    b=pool.id(); selectors.append(b)
                    C.extend([[-b,a if mask&(1<<u) else -a] for u,a in enumerate(vs)])
                C.append(selectors)
        sep=[pool.id() for _ in B]
        for xj,yj,sj in zip(B,D,sep):
            C.extend([[xj,yj,sj],[-xj,-yj],[-xj,-sj],[-yj,-sj]])
        card(sep,'eq',2)
        C.extend([[B[t]],[D[h]]])
        for (u,v),a in A.items():
            if (u,v)!=(t,h):
                C.append([-B[u],-D[v]] if (u,v) in H else [-B[u],-D[v],-a])
    for i,(t,h) in enumerate(H):
        for j,(u,v) in enumerate(H[:i]):
            if t==u: C.extend([[-a,-b] for a,b in zip(YY[i],YY[j])])
            if h==v: C.extend([[-a,-b] for a,b in zip(XX[i],XX[j])])
    return C,A

def verify(p,H,A,model):
    pos=set(a for a in model if a>0)
    E=set(e for e,a in A.items() if a in pos)
    G=nx.DiGraph()
    G.add_nodes_from(range(14)); G.add_edges_from(E)
    bad=[]; checks=0
    witnesses={}
    for m in range(3):
        for S in combinations(range(14),m):
            K=G.subgraph(set(G)-set(S)).copy()
            checks+=1
            if not nx.is_strongly_connected(K):
                components=list(nx.strongly_connected_components(K))
                X=next(x for x in components if all(b in x for a in x for b in K[a]))
                Y=set(K)-X
                bad.append(tuple(sorted(a for (u,v),a in A.items() if u in X and v in Y)))
                continue
            if m!=2: continue
            for u,v in H:
                if (u,v) in witnesses or u in S or v in S: continue
                K.remove_edge(u,v)
                X={u}|nx.descendants(K,u)
                if v not in X:
                    Y=set(K)-X
                    assert [(a,b) for a,b in E if a in X and b in Y]==[(u,v)]
                    witnesses[u,v]=(sorted(X),S,sorted(Y))
                K.add_edge(u,v)
    if not bad:
        assert checks==106 and len(witnesses)==len(H)
        assert all((G.out_degree(u)==3 and G.in_degree(u)>=4) if u<p else
                   (G.in_degree(u)==3 and G.out_degree(u)>=4) for u in G)
        print("CANDIDATE",sorted(E),"checks",checks,"witnesses",witnesses,flush=True)
    return sorted(set(bad))

def solve_one(profile,H,D,budget=100000):
    p,q,l,h=profile
    C,A=cnf(p,q,l,H,D)
    started=monotonic(); added=0
    with Solver(name='g4',bootstrap_with=C) as s:
        while True:
            s.conf_budget(budget)
            ans=s.solve_limited()
            if ans is not True: break
            bad=verify(p,H,A,s.get_model())
            if not bad: break
            for cut in bad: s.add_clause(cut)
            added+=len(bad)
    return ans, len(C),added,round(monotonic()-started,3)
'''
(work/"search.py").write_text(src)
from search import *
profile=(7,7,3,10)
for parts,H,bds in todo(profile):
    if not pm(H): continue
    D=table_domains(*profile[:3],H,bds)
    print("PM heavy",H,"local",[len(x) for x,y in D],flush=True)
    D=reduce_domains(*profile[:3],H,D)
    print("joint packing",None if D is None else [len(x) for x,y in D],flush=True)
    if D is not None:
        print("PM SAT (status,clauses,connectivity cuts,seconds)",solve_one(profile,H,D),flush=True)

for profile in profiles:
    p,q,l,h=profile
    stats=Counter()
    for parts,H,bds in todo(profile):
        D=table_domains(p,q,l,H,bds)
        if any(len(x)==0 for x,y in D):
            stats["empty local"]+=1
        elif reduce_domains(p,q,l,H,D) is None:
            stats["packing conflict"]+=1
        else:
            stats["needs SAT"]+=1
    print("profile",profile,dict(stats),flush=True)
```
