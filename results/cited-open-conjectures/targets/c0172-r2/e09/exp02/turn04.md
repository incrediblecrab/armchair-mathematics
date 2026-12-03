```python
from itertools import combinations, permutations
from collections import Counter, defaultdict
from functools import lru_cache

F=[s.split() for s in ("019 089 126 167 179 236 345 356 789",
                       "01c 123 13b 1bc 347 37b 456 467 78b 89b 9ab")]
X=[{"089","789"},{"01c","1bc"}]
P=list(permutations(range(4)))
PM={p:[sum(1<<p[c] for c in range(4) if x>>c&1) for x in range(16)] for p in P}
def nm(t):
    s,l,h,r,rev,j=t
    return 'LR'[s]+f'{l}{h}{r}'+'+-'[rev]+('' if j<0 else ':'+F[s][j])
@lru_cache(None)
def source(s,j):
    n=(10,13)[s]; raw=[set() for _ in range(n)]; neq=[set() for _ in range(n)]; mk=[]
    for k,f in enumerate(F[s]):
        vs=tuple(int(c,16) for c in f)
        marked=(f not in X[s])^(k==j)
        if marked: mk.append(vs)
        for a,b in combinations(vs,2):
            raw[a].add(b);raw[b].add(a)
            if marked: neq[a].add(b);neq[b].add(a)
    order=[]
    while len(order)<n:
        order.append(max(set(range(n))-set(order),key=lambda v:(len(neq[v]&set(order)),len(neq[v]),-v)))
    prev=[tuple(neq[v]&set(order[:i])) for i,v in enumerate(order)]
    deg=[len(ns)+sum(v in f for f in mk) for v,ns in enumerate(raw)]
    col=[0]*n; out=[]
    def visit(i,k):
        if i<n:
            v=order[i];bad={col[u] for u in prev[i]}
            for c in range(min(k+1,4)):
                if c not in bad:
                    col[v]=c;visit(i+1,max(k,c+1))
        else:
            m=[sum(1<<c for c in {col[u] for u in ns}) for ns in raw]
            for f in mk:
                bit=15^sum(1<<col[v] for v in f)
                for v in f: m[v]|=bit
            deficit=sum(1<<v for v in range(n) if m[v].bit_count()<min(3,deg[v]))
            out.append((bytes(col),bytes(15 if x.bit_count()>=3 else x for x in m),deficit))
    visit(0,0)
    return raw,out
@lru_cache(None)
def ren(w):
    d={}
    a=tuple(d.setdefault(c,len(d)) for c in w)
    return a,[PM[p] for p in P if tuple(p[c] for c in w)==a]
def maximal(S):
    M=[]
    for x in sorted(S,key=int.bit_count,reverse=True):
        if not any((y&x)==x for y in M): M.append(x)
    return tuple(M)
@lru_cache(None)
def table(t):
    s,l,h,r,rev,j=t; raw,data=source(s,j)
    p=tuple(range(h,l-1,-1));q=tuple(range(h,r+1))
    if rev:p,q=q,p
    def chords(w):
        return frozenset((i,j) for i in range(len(w)) for j in range(i+2,len(w)) if w[j] in raw[w[i]])
    port=p+q[1:]; seam=sum(1<<v for v in port)
    rows=defaultdict(set)
    for c,m,d in data:
        if d&~seam: continue
        w,perms=ren(tuple(c[v] for v in port))
        for pm in perms:
            rows[w].add(sum(pm[m[v]]<<(4*i) for i,v in enumerate(port)))
    return chords(p),chords(q),{w:maximal(v) for w,v in rows.items()}
def types(a,b):
    return [(s,l,l+(b if z else a),l+a+b,z,j)
            for s in range(2) for l in range(8-a-b) for z in range(2)
            for j in range(-1,len(F[s]))]
@lru_cache(None)
def harder(t,u):
    x,y,R=table(t); a,b,S=table(u)
    return (x<=a and y<=b and R.keys()<=S.keys() and
            all(any((m&n)==m for n in S[w]) for w,V in R.items() for m in V))
def frontier(ts):
    # On a tie prefer an unchanged marking, then the native tuple ordering.
    ts=sorted(ts,key=lambda t:(t[-1]!=-1,t))
    keep=[]
    for t in ts:
        if any(harder(u,t) for u in keep):continue
        keep=[u for u in keep if not harder(t,u)];keep.append(t)
    assert all(any(harder(u,t) for u in keep) for t in ts)
    return keep
K={}
for a,b in [(3,3),(3,4),(4,3)]:
    T=types(a,b); base=[t for t in T if t[-1]<0]
    K[a,b]=frontier(T)
    print("lengths",a,b,"alphabet",len(T),"exact maximal row totals",
          sum(sum(map(len,table(t)[2].values())) for t in T),
          "dominated by an unchanged tile",sum(any(harder(u,t) for u in base) for t in T),
          "minimal alphabet",len(K[a,b]),[nm(t) for t in K[a,b]],flush=True)
    print("profiles with unsaturated hub possible",
          [nm(t) for t in K[a,b] if any(m&15!=15 for V in table(t)[2].values() for m in V)],flush=True)

# Exact joint returns on the minimal alphabet. Words on both sides use
# one labeling. Keep the hub contribution as part of the outgoing state.
@lru_cache(None)
def relation(t):
    s,l,h,r,rev,j=t; a=r-h if rev else h-l
    D=defaultdict(set)
    for w,V in table(t)[2].items():
        for p in P:
            if p[0]:continue
            u=tuple(p[c] for c in w[:a+1]);v=(u[0],)+tuple(p[c] for c in w[a+1:])
            pm=PM[p]
            for m in V:
                masks=tuple(pm[(m>>(4*i))&15] for i in range(len(w)))
                D[(u,masks[1:a+1])].add((v,masks[a+1:],masks[0]))
    return dict(D)
def fit(x,y):
    return all((a|b).bit_count()>=3 for a,b in zip(x,y))
@lru_cache(None)
def step(t,w,m):
    return frozenset(z for (v,n),Z in relation(t).items() if v==w and fit(m,n) for z in Z)
@lru_cache(None)
def legal(t,u):return not (table(t)[1]&table(u)[0])
@lru_cache(maxsize=40000)
def extend(t,Z):
    return frozenset((v,n,15 if (h|g).bit_count()>=3 else h|g)
                     for w,m,h in Z for v,n,g in step(t,w,m))
def check(seq):
    ret=set()
    for (w,m),Z in relation(seq[0]).items():
        if w!=ren(w)[0] or w in ret:continue
        Z=frozenset(Z)
        for t in seq[1:]:
            Z=extend(t,Z)
            if not Z:break
        if any(w==v and fit(m,n) and h.bit_count()>=3 for v,n,h in Z):ret.add(w)
    return ret
from itertools import product
for lens in [(3,3,3),(3,4,3,4),(4,3,4,3)]:
    opts=[K[a,b] for a,b in zip(lens,lens[1:]+lens[:1])]
    H=Counter();best=None; total=0
    for ts in product(*opts):
        if not all(legal(t,u) for t,u in zip(ts,ts[1:]+ts[:1])):continue
        ret=check(ts);H[len(ret)]+=1;total+=1
        if best is None or len(ret)<best[0]:best=(len(ret),list(map(nm,ts)),sorted(ret))
        if not ret:
            print("ZERO TO VERIFY",best,flush=True);raise SystemExit
    print(lens,"minimal-alphabet legal cycles",total,"return histogram",sorted(H.items()),"minimum",best,flush=True)
```
