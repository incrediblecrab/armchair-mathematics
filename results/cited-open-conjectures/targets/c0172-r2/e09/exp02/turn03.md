```python
from itertools import combinations, permutations
from collections import Counter, defaultdict
from functools import lru_cache

faces = [s.split() for s in ("019 089 126 167 179 236 345 356 789",
                             "01c 123 13b 1bc 347 37b 456 467 78b 89b 9ab")]
exceptions = [{"089","789"},{"01c","1bc"}]
P = list(permutations(range(4)))
satmask = lambda m: 15 if m.bit_count() >= 3 else m
@lru_cache(None)
def core(s):
    n=(10,13)[s]
    raw=[set() for _ in range(n)]; neq=[set() for _ in range(n)]
    marked=[]
    for f in faces[s]:
        vs=tuple(int(c,16) for c in f)
        for a,b in combinations(vs,2): raw[a].add(b); raw[b].add(a)
        if f in exceptions[s]: continue
        marked.append(vs)
        for a,b in combinations(vs,2): neq[a].add(b); neq[b].add(a)
    order=[]
    while len(order)<n:
        order.append(max(set(range(n))-set(order),key=lambda v:(len(neq[v]&set(order)),len(neq[v]),-v)))
    earlier=[tuple(neq[v]&set(order[:i])) for i,v in enumerate(order)]
    col=[0]*n; out=[]
    def visit(i,k):
        if i<n:
            v=order[i]; bad={col[u] for u in earlier[i]}
            for c in range(min(4,k+1)):
                if c not in bad:
                    col[v]=c; visit(i+1,max(k,c+1))
        else:
            m=[sum(1<<c for c in {col[u] for u in ns}) for ns in raw]
            deg=[len(ns) for ns in raw]
            for f in marked:
                bit=15^sum(1<<col[v] for v in f)
                for v in f: m[v]|=bit; deg[v]+=1
            d=frozenset(v for v in range(n) if m[v].bit_count()<min(3,deg[v]))
            out.append((tuple(col),tuple(map(satmask,m)),d))
    visit(0,0)
    return raw,out

def types(a,b):
    return [(s,lo,lo+(b if r else a),lo+a+b,r)
            for s in range(2) for lo in range(8-a-b) for r in range(2)]
def label(t): return 'LR'[t[0]]+''.join(map(str,t[1:4]))+'+-'[t[4]]
def canon(w):
    d={}
    return tuple(d.setdefault(c,len(d)) for c in w)
def maskperm(m,p):
    return sum(1<<p[c] for c in range(4) if m>>c&1)
def bits(m):
    while m:
        b=m&-m; yield b.bit_length()-1; m-=b
@lru_cache(None)
def tile(t):
    s,lo,h,hi,r=t
    p=tuple(range(h,lo-1,-1)); q=tuple(range(h,hi+1))
    if r: p,q=q,p
    raw,data=core(s)
    def chords(w):
        return frozenset((i,j) for i in range(len(w)) for j in range(i+2,len(w)) if w[j] in raw[w[i]])
    seam=set(p+q); base=set()
    for c,m,d in data:
        if d<=seam:
            assert m[h]==15
            base.add(tuple((tuple(c[v] for v in w),tuple(m[v] for v in w[1:])) for w in (p,q)))
    rows=set()
    for a,b in base:
        for perm in P:
            if perm[a[0][0]]: continue
            rows.add(tuple((tuple(perm[c] for c in w),tuple(maskperm(x,perm) for x in m))
                           for w,m in (a,b)))
    A=tuple(sorted({a for a,b in rows})); B=tuple(sorted({b for a,b in rows}))
    ib={b:i for i,b in enumerate(B)}
    R=defaultdict(int)
    for a,b in rows: R[a]|=1<<ib[b]
    return chords(p),chords(q),len(p),len(q),A,B,tuple(R[a] for a in A)
def fits(a,b):
    return a[0]==b[0] and all((x|y).bit_count()>=3 for x,y in zip(a[1],b[1]))
@lru_cache(None)
def legal(t,u):
    _,r,_,n,*_=tile(t); l,_,m,*_=tile(u)
    return n==m and not r&l
@lru_cache(None)
def bridge(t,u):
    B=tile(t)[5]; A,_,R=tile(u)[4:]
    def image(b):
        z=0
        for a,row in zip(A,R):
            if fits(a,b): z|=row
        return z
    return tuple(map(image,B))
@lru_cache(maxsize=200000)
def apply(t,u,z):
    out=0; M=bridge(t,u)
    for j in bits(z): out|=M[j]
    return out
@lru_cache(None)
def start(t):
    A,_,R=tile(t)[4:]
    return tuple((a,row) for a,row in zip(A,R) if a[0]==canon(a[0]))
@lru_cache(None)
def endcheck(t,u):
    B=tile(u)[5]
    return tuple(sum(1<<i for i,b in enumerate(B) if fits(a,b)) for a,row in start(t))
def returns(t,u,M):
    return frozenset(a[0] for (a,row),z,ok in zip(start(t),M,endcheck(t,u)) if z&ok)
def advance(t,u,M):
    return tuple(apply(t,u,z) for z in M)

def run(T):
    nxt={t:[u for u in T if legal(t,u)] for t in T}
    front=[((t,),tuple(row for a,row in start(t))) for t in T]
    minima=defaultdict(list); minret=1000; example=None; d=1
    print("tiles, input/output half-profile counts",[(label(t),len(tile(t)[4]),len(tile(t)[5])) for t in T],flush=True)
    while front:
        nf=[]; h=Counter(); closed=0; dominated=0; considered=0
        for path,M in front:
            t=path[0]; u=path[-1]
            for v in nxt[u]:
                N=advance(u,v,M); new=path+(v,); considered+=1
                if d+1>=3:
                    if legal(v,t):
                        ret=returns(t,v,N); h[len(ret)]+=1; closed+=1
                        if len(ret)<minret:
                            minret=len(ret); example=([label(x) for x in new],sorted(ret))
                        if not ret:
                            print("ZERO: independently check full graph",example,flush=True); return
                    # Smaller relations with identical terminal tiles suffice
                    # for all continuations, including closure on the first spoke.
                    L=minima[t,v]
                    if any(all((x&y)==x for x,y in zip(K,N)) for K in L):
                        dominated+=1; continue
                    L[:]=[K for K in L if not all((x&y)==x for x,y in zip(N,K))]
                    L.append(N)
                nf.append((new,N))
        d+=1
        print("length",d,"extensions",considered,"simple closures",closed,"hist",sorted(h.items()),
              "dominated",dominated,"new",len(nf),"antichain",sum(map(len,minima.values())),flush=True)
        front=nf
        if d>=20 and front:
            print("depth cap: not an all-length result",flush=True); break
    print("minimum",minret,"example",example,"fixed point",not front,flush=True)

run(types(3,3))
run(types(3,4)+types(4,3))
```
