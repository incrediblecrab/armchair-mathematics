```python
from itertools import combinations
from collections import Counter, defaultdict
from time import monotonic
from hashlib import sha256
import networkx as nx
from pysat.solvers import Solver
from pysat.card import CardEnc
from pysat.formula import IDPool

X,Y,V=range(6),range(6,14),range(14)
FULL=(1<<14)-1
def mask(it): return sum(1<<i for i in it)
def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b
def arc(i,j): return 1+14*i+j
def orbits(size):
    reps,wt={},Counter()
    for v in X:
        for u in Y:
            for a in combinations([i for i in Y if i!=u],size-1):
                l=mask((u,*a))
                for ss in combinations([i for i in V if i!=v and not (l>>i&1)],2):
                    s=mask(ss)
                    r=tuple(3 if i in (v,u) else 2 if s>>i&1 else 1 if l>>i&1 else 0 for i in V)
                    key=tuple(sorted((r[i],r[i+6]) for i in range(3))),tuple(sorted(r[3:6])),tuple(sorted(r[9:]))
                    reps.setdefault(key,(u,v,l,s))
                    wt[key]+=1
    return [(reps[k],wt[k]) for k in sorted(reps)]
def base(rep):
    u,v,l,s=rep
    d={(i,j):None for i in V for j in V}
    for i in V: d[i,i]=0
    for i in X:
        for j in Y: d[i,j]=int(i<3 and i+6==j)
        if i!=v: d[i,v]=1
    for i in Y: d[i,v]=int(i==u)
    for i in bits(l):
        for j in bits(FULL^(l|s)): d[i,j]=int((i,j)==(u,v))
    groups=[([(i,j) for j in V],3 if i in X else 4) for i in V]
    groups += [([(i,j) for i in V],(6 if j==v else 4) if j in X else 3) for j in V]
    while True:
        changed=False
        for es,k in groups:
            free=[e for e in es if d[e] is None]
            n=k-sum(d[e]==1 for e in es)
            if not 0<=n<=len(free): return None
            if free and n in (0,len(free)):
                for e in free: d[e]=int(n!=0)
                changed=True
        if not changed: break
    F=[[arc(*e) if a else -arc(*e)] for e,a in d.items() if a is not None]
    p=IDPool(start_from=197)
    for es,k in groups:
        free=[arc(*e) for e in es if d[e] is None]
        if free: F.extend(CardEnc.equals(free,k-sum(d[e]==1 for e in es),vpool=p).clauses)
    return F,p,d
def reach(A,m,i):
    vis=q=1<<i
    while q:
        b=q&-q; q^=b
        add=A[b.bit_length()-1]&m&~vis
        vis|=add; q|=add
    return vis
SURV=[FULL^mask(s) for k in range(3) for s in combinations(V,k)]
def strong(sol):
    while True:
        sol.conf_budget(90000)
        ans=sol.solve_limited()
        if ans is None: return "unknown"
        if not ans: return None
        pos=set(a for a in sol.get_model() if 0<a<=196)
        A=[mask(j for j in V if arc(i,j) in pos) for i in V]
        B=[mask(i for i in V if A[i]>>j&1) for j in V]
        bad=set()
        for m in SURV:
            i=(m&-m).bit_length()-1
            for rev,H in enumerate((A,B)):
                l=reach(H,m,i)
                if l!=m: bad.add((m^l,l) if rev else (l,m^l))
        if not bad: return A
        for l,r in sorted(bad):
            sol.add_clause([arc(i,j) for i in bits(l) for j in bits(r)])
def critical(A):
    cert={}
    for i in Y:
        for j in bits(A[i]&63):
            B=A.copy(); B[i]^=1<<j
            for m in SURV:
                if not (m>>i&1 and m>>j&1): continue
                l=reach(B,m,i)
                if not l>>j&1:
                    cert[i,j]=(l,FULL^m)
                    break
    return cert
def add_guest(sol,p,d,E,g,prev):
    L,R,S=([p.id() for _ in V] for a in range(3))
    F=[]
    for i in V:
        F.extend([[L[i],R[i],S[i]],[-L[i],-R[i]],[-L[i],-S[i]],[-R[i],-S[i]]])
    F.extend(CardEnc.equals(S,2,vpool=p).clauses)
    sel={e:p.id() for e in E}
    F.extend(CardEnc.equals(list(sel.values()),1,vpool=p).clauses)
    smaller=[]
    for (i,j),q in sel.items():
        F.extend([[-q,L[i]],[-q,R[j]],[-q,arc(i,j)],[-q,g[i,j]]])
        if prev is not None:
            F.append([-q]+smaller)
            smaller=smaller+[prev[i,j]]
    for (i,j),val in d.items():
        if val==0: continue
        cl=[-L[i],-R[j]]
        if val is None: cl.append(-arc(i,j))
        if (i,j) in sel: cl.append(sel[i,j])
        F.append(cl)
    sol.append_formula(F)
    return sel
def bypasses(sol,A,cert,g):
    G=nx.DiGraph()
    G.add_nodes_from(V)
    G.add_edges_from((i,j) for i in V for j in bits(A[i]))
    n=0
    for i in Y:
        for j in bits(A[i]&63):
            if (i,j) in cert: continue
            G.remove_edge(i,j)
            paths=list(nx.node_disjoint_paths(G,i,j,cutoff=3))
            interiors=[v for P in paths for v in P[1:-1]]
            assert len(paths)==3 and len(interiors)==len(set(interiors))
            es=sorted({e for P in paths for e in zip(P,P[1:])})
            assert all(G.has_edge(*e) for e in es)
            G.add_edge(i,j)
            # Guard by the criticality claim: removable arcs may remain when maximizing a partial score.
            sol.add_clause([-g[i,j],-arc(i,j)]+[-arc(*e) for e in es])
            n+=1
    return n
def optimize(rep):
    b=base(rep)
    if b is None: return -1,-1,None,0
    F,p,d=b
    u,v,l,s=rep
    E=sorted((i,j) for i in Y for j in X if j!=v and d[i,j]!=0)
    g={e:p.id() for e in E}
    prev=None; best=None; lo=-1; blockers=0
    with Solver(name='cadical195',bootstrap_with=F) as sol:
        for m in range(0,min(10,len(E))+1):
            if m:
                prev=add_guest(sol,p,d,E,g,prev)
                if m<=lo: continue
            A=strong(sol)
            if A=="unknown": return lo,min(10,len(E)),best,blockers
            if A is None: return lo,m-1,best,blockers
            cert=critical(A)
            assert (u,v) in cert and len(cert)-1>=m
            assert sum((A[i]&63).bit_count() for i in Y)==11
            blockers+=bypasses(sol,A,cert,g)
            lo,best=len(cert)-1,A
    return lo,lo,best,blockers

start=monotonic()
audit=sha256()
for size in (3,8,7,6,5,4):
    reps=orbits(size)
    hist=Counter(); weights=Counter(); ids=defaultdict(list)
    top=-1; nblock=0
    print("BATCH",size,"orbits",len(reps),"labelled",sum(w for _,w in reps),flush=True)
    for k,(rep,wt) in enumerate(reps):
        if monotonic()-start>244: break
        lo,hi,A,nb=optimize(rep)
        j=(rep[3]&63).bit_count()
        hist[j,lo,hi]+=1; weights[j,lo,hi]+=wt; ids[lo,hi].append(k)
        nblock+=nb
        audit.update(f"{size}:{k}:{wt}:{lo}:{hi}\n".encode())
        if lo>top:
            top=lo
            print("ATTAINER",size,k,rep,"score",lo,"row masks",A,"heavy cuts",critical(A),flush=True)
        if (k+1)%50==0:
            print("progress",size,k+1,"seconds",round(monotonic()-start,1),flush=True)
    print("RESULT",size,"complete",sum(hist.values()),"/",len(reps),
          "(|S_X|,lo,hi):orbits,labelled",[(key,hist[key],weights[key]) for key in sorted(hist)],
          "bypass clauses",nblock,"digest so far",audit.hexdigest(),flush=True)
    if size==3:
        print("size-three positive score or unresolved IDs",{a:ks for a,ks in ids.items() if a[1]>0},flush=True)
    if sum(hist.values())<len(reps): break
```
