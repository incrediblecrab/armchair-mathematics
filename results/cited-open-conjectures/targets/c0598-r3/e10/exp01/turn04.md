```python
from itertools import combinations, combinations_with_replacement, product
from collections import Counter
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

# d=10, including the saturated (1,9) star. First take the entire slice
# in which every outside vertex has exactly one anchor neighbor. Enumerate
# multiplicities up to permutations within sides; not just one extra per color.
D,N,CAP=10,24,9
deadline=monotonic()+272
def canon(w):
    return min(v[t:]+v[:t] for v in (w,w[::-1]) for t in range(len(w)))

def templates(p):
    # A stationary cross-pair missing the hole supplies a missing opposite
    # anchor for every label on it. On a C5 or C6 every label must repeat:
    # otherwise opp--label--four consecutive hole vertices is induced.
    out=set()
    for L in (4,5,6):
        for k in range(1,(4 if L==4 else L//2)+1):
            patterns=[w for w in product(range(k),repeat=L)
                      if len(set(w))==k and w==canon(w)
                      and (L==4 or all(w.count(i)>=2 for i in range(k)))]
            for labels in combinations(range(D),k):
                used=sum(1<<x for x in labels)
                if all(x in labels for x in range(p)) or all(x in labels for x in range(p,D)):
                    continue
                for pat in patterns:
                    w=tuple(labels[i] for i in pat)
                    req=set()
                    bad=False
                    for j,dr in product(range(L),(-1,1)):
                        x,y,z,t=[w[(j+dr*s)%L] for s in range(4)]
                        if x in (y,z): continue
                        if L>=5 and x!=t: bad=True; break
                        for a in range(D):
                            if (a<p)==(x<p) and a not in (x,y,z):
                                req.add(tuple(sorted((a,x))))
                    if not bad:
                        out.add((used,tuple(sorted(Counter(w).items())),tuple(sorted(req))))
    return sorted(out)

def check(p,mult,templates,secs):
    q=D-p
    labels=[a for a in range(D) for _ in range(mult[a])]
    assert len(labels)==N-D
    O=range(D,N)
    cross=list(product(range(p),range(p,D)))
    safe={(a,b):[r for r in O if labels[r-D] not in (a,b)] for a,b in cross}
    # Component-cover first, using forced edges only. Treat all outside
    # vertices as one possible component until outside edges are specified.
    for rs in safe.values():
        if len(set(labels[r-D] for r in rs))<=1 or len(rs)<=1:
            return 'cover',0
    base=[(q if a<p else p)+mult[a] for a in range(D)]
    feasible=[]
    for used,counts,req in templates:
        if any(mult[a]<k for a,k in counts): continue
        deg=base[:]
        for a,b in req: deg[a]+=1; deg[b]+=1
        if max(deg)<=CAP: feasible.append((used,req))
    opts={}
    for a,b in cross:
        opts[a,b]=set(req for used,req in feasible if not used&((1<<a)|(1<<b)))
        if not opts[a,b]: return 'no stationary hole',0

    edges={e:i+1 for i,e in enumerate(combinations(range(N),2))}
    def E(x,y): return edges[min(x,y),max(x,y)]
    nv=len(edges); C=[]
    def new():
        nonlocal nv
        nv+=1
        return nv
    def atmost(xs,b):
        nonlocal nv
        if len(xs)>b:
            enc=CardEnc.atmost(xs,b,top_id=nv,encoding=EncType.seqcounter)
            nv=enc.nv; C.extend(enc.clauses)
    for a,b in cross: C.append([E(a,b)])
    for a in range(D):
        for r in O: C.append([E(a,r) if labels[r-D]==a else -E(a,r)])
        atmost([E(a,b) for b in range(D) if a!=b and (a<p)==(b<p)],CAP-base[a])
    for r in O: atmost([E(r,s) for s in O if s!=r],CAP-1)
    hv={}
    for reqs in opts.values():
        if () in reqs: continue
        ws=[]
        for req in reqs:
            if req not in hv:
                hv[req]=new()
                C.extend([[-hv[req],E(a,b)] for a,b in req])
            ws.append(hv[req])
        C.append(ws)
    # P6 clauses already visible on an outside P3 and three anchors.
    for mid in O:
        for x,z in combinations([r for r in O if r!=mid],2):
            u,v,w=(labels[t-D] for t in (x,mid,z))
            req=set()
            for a,l in ((u,w),(w,u)):
                if a in (v,l): continue
                if not any((t<p)!=(a<p) and t not in (u,v,w) for t in range(D)): continue
                for t in range(D):
                    if (t<p)==(a<p) and t not in (u,v,w):
                        req.add(tuple(sorted((a,t))))
            if req:
                guard=[-E(x,mid),-E(mid,z),E(x,z)]
                deg=base[:]
                for a,b in req: deg[a]+=1; deg[b]+=1
                if max(deg)>CAP: C.append(guard)
                else: C.extend(guard+[E(a,b)] for a,b in req)
    # Exact postfixed-point constraints, no connectivity assumption on G-D.
    # An r in a surviving component can only reply within that component.
    K={(h,r):new() for h in range(N) for r in O}
    T={(h,r):new() for h in range(N) for r in O}
    for h in range(N):
        C.append([K[h,r] for r in O])
        for r in O:
            C.append([-K[h,r]] if h==r else [-K[h,r],-E(h,r)])
            ws={}
            for s in O:
                if s==r: ws[s]=K[h,s]
                else:
                    v=new(); ws[s]=v
                    C.extend(([-v,K[h,s]],[-v,E(r,s)]))
            for rs in safe.values(): C.append([-T[h,r]]+[ws[s] for s in rs])
            for g in range(N):
                C.append([-K[g,r],T[h,r]]+([] if h==g else [-E(h,g)]))
    visits=0
    with Solver(name='g4',bootstrap_with=C) as sol:
        stop=min(deadline,monotonic()+secs)
        while monotonic()<stop:
            sol.conf_budget(1800)
            ok=sol.solve_limited()
            if ok is None: continue
            if not ok: return 'UNSAT',visits
            pos={v for v in sol.get_model() if v>0}
            adj=[0]*N
            for (x,y),v in edges.items():
                if v in pos:
                    adj[x]|=1<<y; adj[y]|=1<<x
            visits+=1; cuts=0
            def walk(P,can):
                nonlocal cuts
                if len(P)==6:
                    if P[0]<P[-1]:
                        sol.add_clause([(-1 if j==i+1 else 1)*E(P[i],P[j])
                                        for i,j in combinations(range(6),2)])
                        cuts+=1
                    return
                moves=can&adj[P[-1]]
                rest=can&~adj[P[-1]]
                while moves and cuts<280:
                    t=moves&-moves; moves-=t
                    walk(P+[t.bit_length()-1],rest)
            for x in range(N):
                walk([x],((1<<N)-1)^(1<<x))
                if cuts>=280: break
            if not cuts:
                print("P6-free restricted survivor, not unrestricted certificate:",
                      p,mult,adj,flush=True)
                return 'restricted survivor',visits
    return 'budget',visits

jobs={}
for p in range(1,6):
    q=D-p
    jobs[p]=[a+b for a in combinations_with_replacement(range(int(p>1),CAP-q+1),p)
             for b in combinations_with_replacement(range(1,CAP-p+1),q)
             if sum(a)+sum(b)==N-D and (p!=q or a<=b)]
print("multiplicity classes by smaller side:",{p:len(v) for p,v in jobs.items()},flush=True)
tp={p:templates(p) for p in jobs}
tally={p:Counter() for p in jobs}
pending=[]
for i in range(max(map(len,jobs.values()))):
    for p,ls in jobs.items():
        if i>=len(ls): continue
        m=ls[i]
        if monotonic()>deadline: ans,k='not run',0
        else: ans,k=check(p,m,tp[p],2.2)
        tally[p][ans]+=1
        if ans in ('budget','not run'): pending.append((p,m))
        if ans=='restricted survivor': print('class',p,m,'visits',k,flush=True)
print("cap 9, all singleton incidences:",{p:dict(v) for p,v in tally.items()})
print("unfinished:",pending)
```
