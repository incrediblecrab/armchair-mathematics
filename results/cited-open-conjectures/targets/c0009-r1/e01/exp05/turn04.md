```python
from itertools import combinations, product
from time import monotonic
from pysat.solvers import Glucose4

# Dilate a period-five span rule: each coarse vertex of residue r becomes
# h[r] consecutive vertices. Internal edges are red. Translation by
# sum(h) preserves the coloring, even when the first or last run is partial.
def layout(N,h,offset):
    labels=[]
    i=0
    while len(labels)<N+offset:
        labels.extend([i]*h[i%5])
        i+=1
    return labels[offset:offset+N]

def audit(N,b,labels,D):
    def blue(x,y):
        i,j=labels[x],labels[y]
        return j-i in D[i%5][j%5]
    counts=[0,0]
    lo=[1]*N
    hi=lo.copy()
    for w in range(1,N):
        for x in range(N-w):
            y=x+w
            if not blue(x,y):
                u,v=hi[y]+1,lo[x]+1
                lo[x],hi[y]=max(lo[x],u),max(hi[y],v)
    cycles=0
    adj=[[j for j in range(i+1,N) if blue(i,j)] for i in range(N)]
    for x in range(N):
        f=[0]*N
        f[x]=1
        for _ in range(b-1):
            g=[0]*N
            for i,z in enumerate(f):
                if z:
                    for j in adj[i]:
                        g[j]+=z
            f=g
        cycles+=sum(f[j] for j in adj[x])
    bad=None
    if b==3:
        M=max(labels)+1
        bad=sum(len({u+v for u in D[r][s] for v in D[s][t] if r+u+v<M}
                    & D[r][t]) for r,s,t in product(range(5),repeat=3))
    return max(lo),max(hi),cycles,bad

def solve(a,b,N,h,offset,limit):
    labels=layout(N,h,offset)
    M=max(labels)+1
    ids={(r,w):k for k,(r,w) in enumerate(
        ((r,w) for r in range(5) for w in range(1,M-r)),1)}
    def edge(i,j):
        return 0 if i==j else ids[i%5,j-i]
    # Only representatives of translation orbits of blue b-tuples.
    cycle_clauses=set()
    for r in range(min(M,5)):
        for tail in combinations(range(r+1,M),b-1):
            v=(r,)+tail
            vs={edge(v[0],v[-1])}|{edge(i,j) for i,j in zip(v,v[1:])}
            cycle_clauses.add(tuple(sorted(-z for z in vs)))
    edges=[[(x,x+w,edge(labels[x],labels[x+w])) for x in range(N-w)]
           for w in range(1,N)]
    bits=[0]+[1<<(i-1) for i in range(1,len(ids)+1)]
    until=monotonic()+limit
    with Glucose4(bootstrap_with=cycle_clauses) as S:
        steps=0
        while monotonic()<until:
            S.conf_budget(1800)
            ok=S.solve_limited()
            if ok is None:
                continue
            if not ok:
                return "UNSAT",None
            blue={v for v in S.get_model() if v>0}
            steps+=1
            L=[1]*N
            H=L.copy()
            Lmask=[0]*N
            Hmask=Lmask.copy()
            conflicts=set()
            for group in edges:
                for x,y,e in group:
                    if e in blue:
                        continue
                    u,v=H[y]+1,L[x]+1
                    masku,maskv=Hmask[y]|bits[e],Lmask[x]|bits[e]
                    if u==a:
                        conflicts.add(masku)
                    elif u>L[x] or (u==L[x] and masku.bit_count()<Lmask[x].bit_count()):
                        L[x],Lmask[x]=u,masku
                    if v==a:
                        conflicts.add(maskv)
                    elif v>H[y] or (v==H[y] and maskv.bit_count()<Hmask[y].bit_count()):
                        H[y],Hmask[y]=v,maskv
            if not conflicts:
                D=[[set() for _ in range(5)] for _ in range(5)]
                for (r,w),z in ids.items():
                    if z in blue:
                        D[r][(r+w)%5].add(w)
                cert=audit(N,b,labels,D)
                assert max(cert[:2])<a and cert[2]==0 and cert[3] in (0,None)
                return "SAT",([[sorted(v) for v in row] for row in D],cert,steps)
            minimal=[]
            for c in sorted(conflicts,key=int.bit_count):
                if not any((c&v)==v for v in minimal):
                    minimal.append(c)
                    lits=[]
                    while c:
                        v=c&-c
                        lits.append(v.bit_length())
                        c-=v
                    S.add_clause(lits)
        return "open",None

start=monotonic()
stats={}
cases=set()
near=[]
def test(a,b,h,offset,delta=0,limit=.6):
    N=(a-1)*(2*b-1)//2+delta
    key=(a,b,h,offset,delta)
    if key in cases or monotonic()-start>266:
        return
    cases.add(key)
    status,ans=solve(a,b,N,h,offset,limit)
    k=(b,delta,status)
    stats[k]=stats.get(k,0)+1
    if status=="SAT":
        D,cert,steps=ans
        if not delta:
            print("COUNTEREXAMPLE a,b,N,h,offset",a,b,N,h,offset,
                  "coarse D",D,"audit (low max, high max, cycles, triangle intersections)",
                  cert,flush=True)
            raise SystemExit
        near.append((a,b,N,h,offset,D,cert))
        if sum(x[1]==b for x in near)==1:
            print("N-1 witness",near[-1],flush=True)

# Search the boundary orders of equal-block dilations first, including
# instances where different values of a give different partial last runs.
for b in (3,4,5,6,8):
    for q in range(max(b+1,6),17):
        for t in (2,3,4,6,9):
            a=1+(2*q*t+1)//(2*b-1)
            if a<5:
                continue
            test(a,b,(t,)*5,0)
            if q<=11 and t in (2,3,6):
                test(a,b,(t,)*5,0,-1)
    print("equal blocks through b",b,"seconds",round(monotonic()-start,1),
          "cumulative counts",stats,flush=True)

# Nonuniform period-five widths and partial initial runs. Interleave
# orders and b values so a hard region cannot monopolize the sweep.
import random
rng=random.Random(4704)
jobs=[]
for b in (3,4,5,6,8):
    for q in range(max(6,b+1),17):
        for t in (2,3,4,6,9):
            for _ in range(4):
                h=tuple(rng.randint(max(1,t-2),t+2) for _ in range(5))
                offset=rng.randrange(h[0])
                n0=sum(h[i%5] for i in range(q))-offset
                a=1+(2*n0+1)//(2*b-1)
                if a>=5:
                    jobs.append((a,b,h,offset))
rng.shuffle(jobs)
for a,b,h,offset in jobs:
    if monotonic()-start>266:
        break
    test(a,b,h,offset,limit=.35)
print("completed counts (b, delta relative to conjectured N, status)",stats)
print("N-1 certificates",len(near),"tested cases",len(cases),
      "elapsed",round(monotonic()-start,1))
```
