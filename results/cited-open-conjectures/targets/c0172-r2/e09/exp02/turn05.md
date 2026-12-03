```python
from itertools import combinations, permutations
from collections import defaultdict, Counter
from functools import lru_cache
import time

# Test arbitrary interleavings of (3,3), (3,4), (4,3), on the exact
# one-toggle frontier from turn 4. A cyclic word may be rotated or reversed.
F=[s.split() for s in ("019 089 126 167 179 236 345 356 789",
                       "01c 123 13b 1bc 347 37b 456 467 78b 89b 9ab")]
X=[{"089","789"},{"01c","1bc"}]
P=list(permutations(range(4)))
sat=lambda m:15 if m.bit_count()>=3 else m
PM={p:tuple(sum(1<<p[c] for c in range(4) if m>>c&1) for m in range(16)) for p in P}
def canon(w):
    d={};return tuple(d.setdefault(c,len(d)) for c in w)
def name(t):
    s,l,h,r,z,j=t
    return 'LR'[s]+f'{l}{h}{r}'+'+-'[z]+('' if j<0 else ':'+F[s][j])
def reverse(t):
    s,l,h,r,z,j=t;return (s,l,h,r,1-z,j)
@lru_cache(None)
def source(s,j):
    n=(10,13)[s];raw=[set() for _ in range(n)];neq=[set() for _ in raw];mk=[]
    for k,f in enumerate(F[s]):
        vs=tuple(int(c,16) for c in f);mark=(f not in X[s])^(k==j)
        if mark:mk.append(vs)
        for a,b in combinations(vs,2):
            raw[a].add(b);raw[b].add(a)
            if mark:neq[a].add(b);neq[b].add(a)
    order=[]
    while len(order)<n:
        order.append(max(set(range(n))-set(order),key=lambda v:(len(neq[v]&set(order)),len(neq[v]),-v)))
    prev=[tuple(neq[v]&set(order[:i])) for i,v in enumerate(order)]
    deg=[len(ns)+sum(v in f for f in mk) for v,ns in enumerate(raw)]
    col=[0]*n;out=[]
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
                for v in f:m[v]|=bit
            deficit=sum(1<<v for v in range(n) if m[v].bit_count()<min(3,deg[v]))
            out.append((bytes(col),bytes(map(sat,m)),deficit))
    visit(0,0);return raw,deg,out
def alphabet():
    for s in range(2):
        for l,h,r in [(0,3,6),(1,4,7),(0,3,7),(0,4,7)]:
            extra=['345'] if not s else ['123','456']+(['1bc'] if (l,h,r)!=(1,4,7) else [])
            for j in [-1]+[F[s].index(f) for f in extra]:
                for z in range(2):yield s,l,h,r,z,j
T=sorted(alphabet())
@lru_cache(None)
def sector(t):
    s,l,h,r,z,j=t;raw,deg,data=source(s,j)
    p=tuple(range(h,l-1,-1));q=tuple(range(h,r+1))
    if z:p,q=q,p
    port=p+q[1:]; allowed=sum(1<<v for v in port)
    base={(tuple(c[v] for v in port),tuple(m[v] for v in port))
          for c,m,d in data if not (d&~allowed)}
    by=defaultdict(set)
    for c,m in base:
        for perm in P:
            if perm[c[0]]:continue
            w=tuple(perm[v] for v in c);mp=PM[perm]
            by[w].add(sum(mp[v]<<(4*i) for i,v in enumerate(m)))
    D=defaultdict(set)
    for w,S in by.items():
        maximal=[]
        for x in sorted(S,key=int.bit_count,reverse=True):
            if any(x&y==x for y in maximal):continue
            maximal.append(x);m=tuple((x>>(4*i))&15 for i in range(len(port)))
            D[(w[:len(p)],m[1:len(p)])].add(((0,)+w[len(p):],m[len(p):],m[0]))
    def side(w):
        return (frozenset((i,j) for i in range(len(w)) for j in range(i+2,len(w)) if w[j] in raw[w[i]]),
                tuple(deg[v] for v in w))
    A=tuple(sorted(D))
    # For each outgoing profile include exactly the possible encodings of an
    # accumulated hub mask (some may be unreachable; initialization is exact).
    B=tuple(sorted({(w,m,sat(h|g)) for S in D.values() for w,m,h in S for g in range(16)}))
    ix={b:i for i,b in enumerate(B)}
    return side(p),side(q),A,B,tuple(tuple(ix[b] for b in D[a]) for a in A),ix
@lru_cache(None)
def legal(t,u):
    c,d=sector(t)[1];a,b=sector(u)[0]
    if len(d)!=len(b) or c&a:return False
    assert all(d[i]+b[i]-(1 if i==len(b)-1 else 2)>=3 for i in range(1,len(b)))
    return True
def fit(m,n):return all((a|b).bit_count()>=3 for a,b in zip(m,n))
@lru_cache(None)
def bridge(t,u):
    B=sector(t)[3];_,_,A,Q,R,ix=sector(u)
    dest=defaultdict(list)
    for (w,m),row in zip(A,R):dest[w].append((m,row))
    out=[]
    for w,m,g in B:
        ids=set()
        for n,row in dest[w]:
            if fit(m,n):
                for i in row:
                    v,b,h=Q[i];ids.add(ix[v,b,sat(h|g)])
        out.append(sum(1<<i for i in ids))
    return out
@lru_cache(maxsize=300000)
def apply(t,u,z):
    row=bridge(t,u);r=0
    while z:
        b=z&-z;r|=row[b.bit_length()-1];z-=b
    return r
@lru_cache(None)
def first(t):
    _,_,A,B,R,_=sector(t)
    return tuple((a,sum(1<<i for i in row)) for a,row in zip(A,R) if a[0]==canon(a[0]))
@lru_cache(None)
def end(t,u):
    B=sector(u)[3];W=len(B)
    by=defaultdict(int)
    for i,((v,n),_) in enumerate(first(t)):
        by[v]|=sum(1<<j for j,(w,m,h) in enumerate(B) if h==15 and w==v and fit(n,m))<<(W*i)
    return dict(by)
def pack(M,W):
    z=0
    for v in reversed(M):z=(z<<W)|v
    return z
def search(t,active):
    nxt={u:[v for v in active if legal(u,v)] for u in active}
    F0=[((t,),tuple(row for a,row in first(t)))]
    ant=defaultdict(list); hist=Counter();levels=[];minimum=None;links=0
    while F0:
        NF=[];nex=0
        for seq,M in F0:
            u=seq[-1]
            for v in nxt[u]:
                N=tuple(apply(u,v,z) for z in M);new=seq+(v,);nex+=1
                if len(new)>=3:
                    k=pack(N,len(sector(v)[3]));L=ant[v]
                    if any((e&k)==e for e in L):continue
                    if legal(v,t):
                        ret=[w for w,q in end(t,v).items() if k&q];hist[len(ret)]+=1
                        if minimum is None or len(ret)<minimum[0]:
                            minimum=(len(ret),list(map(name,new)),sorted(ret))
                        if not ret:
                            print("ZERO, needs independent unrestricted SAT",minimum,flush=True)
                            raise SystemExit
                    L[:]=[e for e in L if (k&e)!=k];L.append(k)
                NF.append((new,N))
        levels.append(len(NF));F0=NF;links+=nex
    return levels,hist,len([k for L in ant.values() for k in L]),minimum,links

print("combined alphabet",len(T),"half-state maxima",
      max(len(sector(t)[2]) for t in T),max(len(sector(t)[3]) for t in T),flush=True)
# Start with the narrowest normalized left boundary. Once all cycles through
# t are excluded, reversal excludes reverse(t) too. Remaining cycles avoid both.
active=set(T);total=Counter();examined=0;deep=0;clock=time.monotonic()
while active:
    t=min(active,key=lambda t:(len(first(t)),len(sector(t)[3]),name(t)))
    levels,hist,size,ex,links=search(t,sorted(active));total.update(hist);examined+=links
    deep=max(deep,1+len(levels))
    print("first",name(t),"remaining alphabet",len(active),"new prefixes",levels,
          "final antichain",size,"closure histogram",sorted(hist.items()),
          "minimum",ex,"sec",round(time.monotonic()-clock,1),flush=True)
    active-={t,reverse(t)}
    apply.cache_clear()
print("ALL LENGTHS, mixed allowed; generated extensions",examined,"terminal depth <=",deep,
      "new checked returns histogram",sorted(total.items()),flush=True)
```
