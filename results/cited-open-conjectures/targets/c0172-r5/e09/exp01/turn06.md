```python
from itertools import product, combinations
from functools import lru_cache, reduce
from collections import Counter
import operator, time, numpy as np
from pysat.solvers import Solver
start=time.monotonic()
def norm(t):
    d={}
    return tuple(d.setdefault(x,len(d)) for x in t)
def union(it): return reduce(operator.or_,it,0)
T=sorted({norm(t) for t in product(range(4),repeat=5) if all(x!=y for x,y in zip(t,t[1:]))})
idx={t:j for j,t in enumerate(T)}
full=(1<<len(T))-1

@lru_cache(None)
def disks(b,i):
    if b==2: return ((),) if i==0 else ()
    out=[]
    for j in range(1,b-1):
        for h in range(i+1):
            for A in disks(j+1,h):
                a=tuple(tuple(v if v<=j else b+v-j-1 for v in f) for f in A)
                for B in disks(b-j,i-h):
                    z=tuple(tuple(v+j if v<b-j else b+h+v-(b-j) for v in f) for f in B)
                    out.append(((0,j,b-1),)+a+z)
    if i: out.extend(((0,b-1,b),)+D for D in disks(b+1,i-1) if not any(0 in f and b-1 in f for f in D))
    return tuple(out)
caps={}
for e in range(4):
    tc=np.array([t+a for t in T for a in product(range(4),repeat=e)],np.int8).T
    for i in range(e+1):
        for D in disks(5+e-i,i):
            ok=np.ones(tc.shape[1],bool)
            for f in D:
                for a,b in combinations(f,2): ok&=tc[a]!=tc[b]
            c=union(1<<j for j,v in enumerate(ok.reshape(len(T),-1).any(axis=1)) if v)
            assert c
            caps.setdefault(c,D)
mins=[]
for c in sorted(caps,key=int.bit_count):
    if not any(s&c==s for s in mins): mins.append(c)

partitions={norm(p) for p in product(range(5),repeat=5)}
rules=[]
for t in T:
    row=[]
    for d in (1,2,3):
        g=[x not in (0,d) for x in t]
        opt=set()
        for p in partitions:
            if any((p[a]==p[b] and g[a]!=g[b]) or (b==a+1 and g[a]==g[b] and p[a]!=p[b])
                   for a,b in combinations(range(5),2)): continue
            if any(p[a]==p[c]!=p[b]==p[e] for a,b,c,e in combinations(range(5),4)): continue
            ss={idx[norm(tuple(x^d if m>>p[j]&1 else x for j,x in enumerate(t)))]
                for m in range(1<<(max(p)+1))}
            opt.add(sum(1<<j for j in ss))
        row.append(opt)
    rules.append(row)
@lru_cache(None)
def prune(r):
    h=sum(1<<j for j in range(len(T)) if r>>j&1 and all(any(s&r==s for s in opts) for opts in rules[j]))
    return h if h==r else prune(h)
assert all(prune(c)==c for c in caps)

words=["065 076 017 167 126 236 346 486 458 568","065 076 017 167 126 286 258 235 345 568"]
bases=[tuple(tuple(map(int,f)) for f in w.split()) for w in words]
sat=lambda a: 15 if a.bit_count()>=3 else a
S=[(m,x,a,b) for m,x in product(range(4),repeat=2) for a,b in product(range(1,16),repeat=2)
   if a==sat(a) and b==sat(b) and a&1 and a>>x&1 and b>>m&1]
sid={s:i for i,s in enumerate(S)}
L=len(S)
comp=[[j for j,(n,y,c,d) in enumerate(S) if (m,x)==(n,y) and sat(a|c)==15 and sat(b|d)==15] for m,x,a,b in S]
down=[sum(1<<j for j,(n,y,c,d) in enumerate(S) if (m,x)==(n,y) and c&a==c and d&b==d) for m,x,a,b in S]
lut=np.full((4,4,16,16),-1,np.int32)
for j,s in enumerate(S): lut[s]=j
C=np.zeros((9,4**8),np.uint8)
for j in range(1,9): C[j]=np.arange(4**8)//4**(j-1)%4
SAT=np.array([sat(x) for x in range(16)],np.uint8)
NBYTE=(L+7)//8
def packed(row): return int.from_bytes(b''.join(v.to_bytes(NBYTE,"little") for v in row),'little')
matrices={}; nclosed=0
for typ,D in enumerate(bases):
    N=[{w for f in D if v in f for w in f if v!=w} for v in range(9)]
    assert all(len(N[v])>=3 for v in (3,6,7,8))
    # A single sector can supply only TWO neighbors at a spoke endpoint.
    # An internal join has >=3: both sides have a private neighbor besides m.
    for m,x in ((1,2),(5,4)):
        assert N[x]-{0,m} and N[m]-{0,x}
    supplies=[SAT[np.bitwise_or.reduce([1<<C[w] for w in n],axis=0)] for n in N]
    facebits=[sum(1<<v for v in f if v) for f in D]
    bad=np.zeros(C.shape[1],np.uint16)
    for j,(a,b,c) in enumerate(D): bad|=((C[a]==C[b])|(C[a]==C[c])|(C[b]==C[c])).astype(np.uint16)<<j
    for cov in sorted({union(facebits[j] for j in range(10) if M>>j&1) for M in range(1024)}):
        M=sum(1<<j for j,b in enumerate(facebits) if not b&~cov)
        ok=(bad&M)==0
        for z in (3,6,7,8):
            if not cov>>z&1: ok &= supplies[z]==15
        def spoke(m,x):
            return lut[C[m,ok],C[x,ok],15 if cov>>m&1 else supplies[m][ok],
                       15 if cov>>x&1 else supplies[x][ok]]
        a,b=spoke(1,2),spoke(5,4)
        assert np.all(a>=0) and np.all(b>=0)
        for flip in range(2):
            nclosed+=1
            g=[0]*L
            for v in np.unique(a*L+b):
                l,r=divmod(int(v),L); g[l]|=down[r]
            row=tuple(union(g[t] for t in u) for u in comp)
            matrices.setdefault(packed(row),((typ,flip,M),row))
            a,b=b,a
sm=[]
for v in sorted(matrices,key=int.bit_count):
    if not any(z&v==z for z in sm): sm.append(v)
moves=[matrices[z] for z in sm]
print("cap sets/minimal",len(caps),len(mins),"spoke states",L,
      "oriented sector markings/closures/relations/minimal",4096,nclosed,len(matrices),len(moves),
      "sec",round(time.monotonic()-start,2),flush=True)

def push(bits,row):
    out=0
    while bits:
        bit=bits&-bits; bits-=bit; out|=row[bit.bit_length()-1]
    return out
S0=(1<<sid[1,0,15,15],1<<sid[1,2,15,15])
def step(F,row): return tuple(push(bits,row) for bits in F)
def le(A,B): return all(x&y==x for x,y in zip(A,B))
def minimize(dic):
    ans={}
    for F in sorted(dic,key=lambda F:sum(x.bit_count() for x in F)):
        if not any(le(A,F) for A in ans): ans[F]=dic[F]
    return ans
@lru_cache(None)
def allowed(F):
    c=0
    for x0,bits in zip((0,2),F):
        while bits:
            bit=bits&-bits; bits-=bit
            m,x,_,_=S[bit.bit_length()-1]
            if m and m!=x: c|=1<<idx[norm((x0,1,0,m,x))]
    return c

def direct(word):
    n=len(word)
    P=(2,1,0,2*n+1,2*n+2)
    fs=[]; V=2*n+3
    for j,(typ,flip,M) in enumerate(word):
        a,b=(j+1,j) if flip else (j,j+1)
        s={0:0,1:2*a+1,2:2*a+2,5:2*b+1,4:2*b+2}
        for z in (3,6,7,8):
            s[z]=V; V+=1
        for i,f in enumerate(bases[typ]):
            p,q,r=(s[z] for z in f)
            if M>>i&1:
                fs.extend([(p,q,V),(q,r,V),(r,p,V)]); V+=1
            else: fs.append((p,q,r))
    N=[set() for _ in range(V)]
    for f in fs:
        for a,b in combinations(f,2): N[a].add(b); N[b].add(a)
    var=lambda v,c: 1+4*v+c
    with Solver(name="g3") as sol:
        for v in range(V):
            sol.add_clause([var(v,c) for c in range(4)])
            for a,b in combinations(range(4),2): sol.add_clause([-var(v,a),-var(v,b)])
            if v not in P:
                for ban in combinations(range(4),min(3,len(N[v]))-1):
                    sol.add_clause([var(w,c) for w in N[v] for c in range(4) if c not in ban])
        return sum(1<<i for i,t in enumerate(T) if sol.solve(assumptions=[var(v,c) for v,c in zip(P,t)]))

seen={}; todo={step(S0,row):(label,) for label,row in moves}; counts=Counter()
rounds=0; unresolved=[]; least=15; minfixed=15; generated=0; checked=0
while todo and time.monotonic()-start<225 and rounds<40:
    allmin=minimize(seen|todo)
    fresh={F:w for F,w in allmin.items() if F not in seen}
    seen=allmin
    if not fresh: todo={}; break
    rounds+=1
    for F,w in fresh.items():
        c=allowed(F); h=prune(full^c)
        least=min(least,c.bit_count())
        minfixed=min(minfixed,h.bit_count())
        if checked<80:
            assert direct(w)==c,(w,c,direct(w))
            checked+=1
        if not h: key="empty fixed point"
        elif any(not s&h for s in mins): key="auxiliary cap excludes every cap"
        else:
            key="unresolved"
            if len(unresolved)<4: unresolved.append((w,[T[i] for i in range(len(T)) if c>>i&1],
                                                     [s for s in mins if s&h==s]))
        counts[key]+=1
    todo={}
    for F,w in fresh.items():
        for label,row in moves:
            H=step(F,row); generated+=1
            if H not in seen and H not in todo: todo[H]=w+(label,)
    print("depth/minimal/fresh/new",rounds,len(seen),len(fresh),len(todo),flush=True)
print("fixed point",not todo,"transitions",generated,"evaluated outcomes",dict(counts),
      "minimum allowed trace count",least,"minimum fixed survivor count",minfixed,"direct marked-graph SAT checks",
      checked,"unresolved",unresolved,"sec",round(time.monotonic()-start,2))
```
