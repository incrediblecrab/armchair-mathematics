```python
from itertools import combinations as cb, combinations_with_replacement as cr, permutations, product
from functools import lru_cache
from collections import Counter
from time import monotonic
from pysat.solvers import Solver

def bits(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s-=b
def mask(it): return sum(1<<i for i in set(it))
def add(h,t): return tuple(a|((t>>i&1)<<len(h)) for i,a in enumerate(h))+(t,)
cycle=tuple(mask(((i+1)%6,(i-1)%6)) for i in range(6))
def key(h,S): return sum((h[i]>>j&1)<<k for k,(i,j) in enumerate(cb(S,2)))
b1={}; b2=[{},{}]
for p in permutations(range(6)):
    if p[0]>p[-1]: continue
    h=[0]*6
    for i,j in zip(p,p[1:]): h[i]|=1<<j; h[j]|=1<<i
    b1.setdefault(key(h,range(5)),set()).add(h[5]&31)
    b2[h[5]>>4&1].setdefault(key(h,range(4)),set()).add((h[4]&15,h[5]&15))
def groups(u,cols,S):
    a=[u]
    for i in S: a=[q&~cols[i] for q in a]+[q&cols[i] for q in a]
    return a
@lru_cache(maxsize=256)
def traces(h):
    n=len(h)
    if not n: return (0,)
    old=traces(tuple(a%(1<<(n-1)) for a in h[:-1]))
    T=old+tuple(t|(1<<(n-1)) for t in old)
    u=(1<<len(T))-1
    cols=[mask(i for i,t in enumerate(T) if t>>j&1) for j in range(n)]
    for s in cb(range(n-1),4):
        S=s+(n-1,); bad=b1.get(key(h,S))
        if bad:
            g=groups(u,cols,S)
            for a in bad: u &= ~g[a]
    return tuple(T[i] for i in bits(u))

def experiment(y,extra,seconds):
    st=monotonic()
    h=add(add(cycle,42),64+y)
    req=[((1,2,3),5),((0,2,4),6),((1,3,5),7)]
    for t,c in extra:
        req.append((c,len(h)));h=add(h,t)
    n=len(h);T=traces(h);nt=len(T);N=n+nt
    top=1
    def var():
        nonlocal top
        top+=1
        return top
    U=(1<<nt)-1
    cols=[mask(i for i,t in enumerate(T) if t>>j&1) for j in range(n)]
    ok=[[U]*nt for _ in range(2)]
    for S in cb(range(n),4):
        k=key(h,S); gs=groups(U,cols,S)
        for e in range(2):
            f=[0]*16
            for a,b in b2[e].get(k,()):f[a]|=gs[b]
            for a,v in enumerate(f):
                if v:
                    for i in bits(gs[a]):ok[e][i]&=~v
    pin=[a|(1<<i)|(cols[i]<<n) for i,a in enumerate(h)]
    R=pin+[t|((a|1<<i)<<n) for i,(t,a) in enumerate(zip(T,ok[1]))]
    C=list(cr(range(n),3)); idx={c:i for i,c in enumerate(C)}
    nb=[tuple(bits(a|1<<j)) for j,a in enumerate(h)]
    M=[tuple({idx[tuple(sorted(d))] for d in product(*(nb[i] for i in c))}) for c in C]
    full=(1<<N)-1
    W=[full&~(R[a]|R[b]|R[c]) for a,b,c in C]
    with Solver(name='g4') as s:
        put=s.add_clause
        put([1]);tv=[var() for _ in T]
        sv=[{r:var() for r in bits(w)} for w in W]
        for c,r in req:put([sv[idx[c]][r]])
        for i in range(nt):
            for j in bits(((1<<i)-1)&~(ok[0][i]|ok[1][i])):put([-tv[i],-tv[j]])
        for row in sv:
            put(list(row.values()))
            for r,v in row.items():
                if r>=n:put([-v,tv[r-n]])
        for d,row in enumerate(sv):
            aux={}
            for c in M[d]:
                if c==d:continue
                for r,v in sv[c].items():
                    a=W[d]&R[r]
                    if a not in aux:
                        if a.bit_count()==1:aux[a]=row[a.bit_length()-1]
                        else:
                            aux[a]=var()
                            put([-aux[a]]+[row[j] for j in bits(a)])
                    put([-v,aux[a]])
        # One jointly chosen representative for each realized trace.
        # Constants +/-1 denote pinned or structurally forced edge bits.
        def forced(i,j):
            if i>=n and j>=n:
                a,b=i-n,j-n
                if not ok[1][a]>>b&1:return -1
                if not ok[0][a]>>b&1:return 1
                return 0
            if j<i:i,j=j,i
            z=(h[j] if j<n else T[j-n])>>i&1
            return 1 if z else -1
        @lru_cache(None)
        def pair(i,j):
            return forced(i,j) or var()
        def E(i,j):return pair(*sorted((i,j)))
        @lru_cache(None)
        def witnesses(j,r,b):
            # r is a state-specific winning representative. It need not
            # coincide with the jointly chosen representative of its type.
            if r<n:return E(r,b)
            return forced(r,b) or var()
        indep={}
        for j,c in enumerate(C):
            if len(set(c))<3:continue
            a=mask(c)
            if any(h[i]&a for i in c):continue
            neigh=[h[i] if i<n else T[i-n] for i in range(N)]
            indep[j]=[[b for b,v in enumerate(neigh) if v&a==a^(1<<k) and b not in c] for k in c]
        seen=set(); rounds=0; counts=Counter()
        def clause(lits):
            if 1 in lits:return
            put(list(dict.fromkeys(l for l in lits if l!=-1)))
        def enforce(j,B):
            # If A,B form an induced C6, every winning r for A has a
            # constant adjacency bit on B: singleton gives P6, and the
            # two-neighbor case was excluded without the root in turn 6.
            B=tuple(sorted(B))
            if (j,B) in seen:return 0
            seen.add((j,B))
            g=[-tv[b-n] for b in B if b>=n]+[E(v,w) for v,w in cb(B,2)]
            if 1 in g:return 0
            for r,l in sv[j].items():
                assert r not in B
                a,b,c=(witnesses(j,r,v) for v in B)
                for u,v in ((a,b),(b,c),(c,a)):
                    if u!=v:clause(g+[-l,-u,v])
            counts[sum(v>=n for v in B)]+=1
            return 1
        # Seed the cheap constraints, including all wholly pinned transversals.
        for j,parts in indep.items():
            for ix in range(3):
                pp=[q if k==ix else [b for b in q if b<n] for k,q in enumerate(parts)]
                for B in product(*pp):enforce(j,B)
        last=None
        while monotonic()-st<seconds:
            s.conf_budget(18000);res=s.solve_limited()
            if res is not True:
                print("case",y,extra,"status",res,"rounds",rounds,"transversals",dict(counts),
                      "sec",round(monotonic()-st,2),flush=True)
                return
            model={i for i in s.get_model() if i>0}
            def val(l):return (abs(l) in model)==(l>0)
            active=set(range(n))|{i+n for i,l in enumerate(tv) if l in model}
            last=len(active)-n
            cuts=0
            for j,parts in indep.items():
                pp=[[b for b in q if b in active] for q in parts]
                for B in product(*pp):
                    z=tuple(sorted(B))
                    if (j,z) in seen:continue
                    if any(val(E(v,w)) for v,w in cb(z,2)):continue
                    if any(l in model and len({val(witnesses(j,r,b)) for b in z})>1 for r,l in sv[j].items()):
                        cuts+=enforce(j,z)
                        if cuts>=180:break
                if cuts>=180:break
            rounds+=1
            if cuts:continue
            # Allocating previously unseen variables during inspection does
            # not assert their values. The implicit false extension is a
            # legitimate assignment when no violated constraint remains.
            print("case",y,extra,"transversal-consistent SAT relaxation","selected",last,
                  "rounds",rounds,"transversals",dict(counts),"sec",round(monotonic()-st,2),flush=True)
            return
        print("case",y,extra,"budget, last model size",last,"rounds",rounds,
              "transversals",dict(counts),"sec",round(monotonic()-st,2),flush=True)

for y,opts,c in [(0,[128,164,172],(0,1,6)),(21,[162,178,226,242],(0,2,3))]:
    experiment(y,[],25)
    for t in opts:experiment(y,[(t,c)],25)
```
