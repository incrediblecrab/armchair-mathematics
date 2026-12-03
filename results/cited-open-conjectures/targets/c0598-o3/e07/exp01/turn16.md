```python
from itertools import combinations as C, permutations, product
from functools import lru_cache
from collections import defaultdict, Counter
import networkx as nx
import time

# Recheck the six residual four-set cases. Every designated winning
# private vertex has winning neighbors in the other three colors.
# EVERY selection of three such neighbors is a viable rooted star.
def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b

def U(xs):
    a=0
    for x in xs: a|=x
    return a

def add(A,t):
    return [q|((t>>i&1)<<len(A)) for i,q in enumerate(A)]+[t]

def pe(t,p):
    return sum(1<<p[j] for j in bits(t))

def inner(A,S):
    return sum((A[u]>>v&1)<<j for j,(u,v) in enumerate(C(S,2)))

def conn(A,s):
    t=s&-s
    while True:
        u=t|(s&U(A[v] for v in bits(t)))
        if u==t: return t==s
        t=u

P=list(C(range(4),2)); allp=list(permutations(range(4)))
@lru_cache(None)
def pi(p):
    return tuple(P.index(tuple(sorted((p[u],p[v])))) for u,v in P)
def pm(m,p): return pe(m,pi(p))

cores=[nx.graph_atlas(i) for i in range(13,19)]
Ds={ix:[sum(1<<j for j in G[i]) for i in range(4)] for ix,G in enumerate(cores,13)}
keys={pm(inner(Ds[ix],range(4)),p) for ix in (16,17,18) for p in allp}
connected_keys={pm(inner(D,range(4)),p) for D in Ds.values() for p in allp}
res={16:[47,63],17:[47,63],18:[31,63]}

T={k:defaultdict(set) for k in (4,5)}
for p in permutations(range(6)):
    if p[0]>p[-1]: continue
    A=[sum(1<<j for j in range(6) if abs(p[i]-p[j])==1) for i in range(6)]
    for k in T:
        T[k][inner(A,range(k))].add(tuple(A[v]&((1<<k)-1) for v in range(k,6))
            +((A[4]>>5&1,) if k==4 else ()))

def groups(S,hit,full):
    g=[full]
    for v in S:
        g=[a&~hit[v] for a in g]+[a&hit[v] for a in g]
    return g

class Node:
    def __init__(self,B,must,R=None,pin=None):
        self.B=B; self.n=n=len(B); full=(1<<n)-1
        self.must=set(must)
        if R is None:
            tr=[t for t in range(1,1<<n) if t&15]
        else:
            tr=[t|(e<<(n-1)) for e in (0,1) for j,t in enumerate(R.tr)
                if (R.live&R.rel[e][pin])>>j&1]
        def hits(ts):
            return [sum(1<<i for i,t in enumerate(ts) if t>>v&1) for v in range(n)]
        h=hits(tr); allT=(1<<len(tr))-1
        if R is None:
            live=allT
            for S in C(range(n),5):
                pat=T[5][inner(B,S)]
                if pat:
                    g=groups(S,h,allT)
                    for a, in pat: live&=~g[a]
            tr=[tr[i] for i in bits(live)]
            h=hits(tr)
        self.h=h; self.tr=tr; self.index={t:i for i,t in enumerate(tr)}
        self.nt=nt=len(tr); self.live=allT=(1<<nt)-1
        self.rel=rel=[[allT for _ in tr] for _ in (0,1)]
        if R is not None:
            self.old=old=[R.index[t&((1<<(n-1))-1)] for t in tr]
            copies=[0]*R.nt
            for i,j in enumerate(old): copies[j]|=1<<i
            for e in (0,1):
                cache={}
                for i,j in enumerate(old):
                    v=R.rel[e][j]
                    if v not in cache: cache[v]=U(copies[q] for q in bits(R.live&~v))
                    rel[e][i]&=~cache[v]
        for S in C(range(n),4):
            if R is not None and n-1 not in S: continue
            pat=T[4][inner(B,S)]
            if pat:
                g=groups(S,h,allT)
                for a,b,e in pat:
                    if g[b]:
                        keep=~g[b]
                        for i in bits(g[a]): rel[e][i]&=keep
        self.cl=cl=[q|1<<v for v,q in enumerate(B)]
        cs=self.cs=list(C(range(n),3)); self.idx=idx={c:i for i,c in enumerate(cs)}
        nb=[list(bits(q)) for q in cl]
        self.moves=[{idx[z] for p in product(*(nb[u] for u in c))
                     if (z:=tuple(sorted(p))) in idx} for c in cs]
        self.top=set(); self.req=[(set(),set()) for _ in tr]
        for u,v in permutations(range(n),2):
            if not B[u]&~cl[v]: self.top.add(h[u]&~h[v])
        for a,b,c in cs:
            if cl[a]|cl[b]|cl[c]==full:
                self.top.add(allT&~(h[a]|h[b]|h[c]))
        for S in C(range(n),4):
            key=inner(B,S)
            if key in connected_keys-keys and U(cl[v] for v in S)==full:
                self.top.add(allT&~U(h[v] for v in S))
        for i,t in enumerate(tr):
            for u in range(n):
                if not t&~cl[u]: self.req[i][1].add(allT&~h[u])
                if not B[u]&~t: self.req[i][0].add(h[u])
            for a,b in C(range(n),2):
                if cl[a]|cl[b]|t==full:
                    self.req[i][0].add(allT&~(h[a]|h[b]))
            A=add(B,t)
            for S in cs:
                if U(cl[v] for v in S)|t==full and inner(A,S+(n,)) in connected_keys-keys:
                    self.req[i][0].add(allT&~U(h[v] for v in S))
        closed=[q|(mask<<n) for q,mask in zip(cl,h)]
        self.safe=[(full|(allT<<n))&~U(closed[v] for v in c) for c in cs]
        if R is not None:
            fib=[0]*(n-1+R.nt)
            for v in range(n-1): fib[v]=1<<v
            fib[n-1+pin]|=1<<(n-1)
            for i,j in enumerate(old): fib[n-1+j]|=1<<(n+i)
            for c,s in zip(R.cs,R.safe):
                self.safe[idx[c]]&=U(fib[v] for v in bits(s))

        # Incompatible partial rooted stars rule out *winning positions*,
        # not arbitrary presence of a private vertex.
        known={v for c,v in self.must if max(c)<4}
        def violates(A,K):
            for r in K:
                d=(A[r]&15).bit_length()-1
                if d not in eligible: continue
                groups=[[v for v in K if A[r]>>v&1 and A[v]&15==1<<j] or [None]
                        if j!=d else [r] for j in range(4)]
                for S in product(*groups):
                    fixed=val=0
                    for k,(a,b) in enumerate(P):
                        if S[a] is not None and S[b] is not None:
                            fixed|=1<<k
                            val|=(A[S[a]]>>S[b]&1)<<k
                    if not any(x&fixed==val for x in eligible[d]): return True
            return False
        for d in range(4):
            c=tuple(v for v in range(4) if v!=d); j=idx[c]
            for r in bits(self.safe[j]):
                if r<n: A=B
                else: A=add(B,tr[r-n])
                if violates(A,known|{min(r,n)}): self.safe[j]&=~(1<<r)

    def close(self):
        n=self.n; full=(1<<n)-1; live=self.live; rel=self.rel
        wanted={(self.idx[c],r) for c,r in self.must}
        while True:
            dead=0
            for i in bits(live):
                co=(rel[0][i]|rel[1][i]|1<<i)&live
                if any(not a&co for a in self.top) or any(
                    not a&rel[e][i]&live for e in (0,1) for a in self.req[i][e]):
                    dead|=1<<i
            if dead:
                live&=~dead
                continue
            if any(not a&live for a in self.top): return False
            closed=[q|(h<<n) for q,h in zip(self.cl,self.h)]
            closed.extend(t|((a|1<<i)<<n) for i,(t,a) in enumerate(zip(self.tr,rel[1])))
            safe=[s&(full|(live<<n)) for s in self.safe]
            while all(safe) and all(safe[h]>>v&1 for h,v in wanted):
                pre={s:U(closed[r] for r in bits(s)) for s in set(safe)}
                new=[]
                for s,js in zip(safe,self.moves):
                    for j in js:
                        s&=pre[safe[j]]
                        if not s: break
                    new.append(s)
                if new==safe: break
                safe=new
            if not all(safe) or any(not safe[h]>>v&1 for h,v in wanted): return False
            lists={s>>n for s in safe if not s&full}
            self.claim={s>>n:c for c,s in zip(self.cs,safe) if not s&full}
            for h,v in wanted:
                for j in self.moves[h]:
                    a=closed[v]&safe[j]
                    if not a&full:
                        lists.add(a>>n); self.claim[a>>n]=self.cs[j]
            self.safe=safe
            if lists<=self.top:
                self.live=live
                return True
            self.top.update(lists)

def refine(R,aut,deadline,roundcap):
    acts=[([R.index[pe(t,p)] for t in R.tr],
           [R.idx[tuple(sorted(p[v] for v in c))] for c in R.cs]) for p in aut]
    for rd in range(roundcap):
        if not R.close(): return 'closed'
        reps={min(p[i] for p,a in acts) for i in bits(R.live)}
        def priority(i):
            return (min(((a&R.live).bit_count() for a in R.top if a>>i&1),default=100000),
                    -sum(s>>(R.n+i)&1 for s in R.safe),i)
        touched=False
        for i in sorted(reps,key=priority):
            if time.monotonic()>deadline: return 'budget'
            if not R.live>>i&1: continue
            n=R.n
            H=Node(add(R.B,R.tr[i]),R.must,R,i)
            stats['pins']+=1
            if not H.close():
                R.live&=~U(1<<p[i] for p,a in acts); touched=True
            else:
                proj=[U(1<<H.old[k] for k in bits(H.live) if H.tr[k]>>n==e) for e in (0,1)]
                for e in (0,1):
                    for j in bits(R.live&R.rel[e][i]&~proj[e]):
                        for p,a in acts:
                            u,v=p[i],p[j]
                            if R.rel[e][u]>>v&1:
                                R.rel[e][u]&=~(1<<v); R.rel[e][v]&=~(1<<u)
                                touched=True
                for h,c in enumerate(R.cs):
                    if H.safe[H.idx[c]]>>n&1: continue
                    for p,a in acts:
                        k=a[h]; f=1<<(n+p[i])
                        if R.safe[k]&f: touched=True; R.safe[k]&=~f
            if not R.close(): return 'closed'
        if not touched: return 'stable'
    return 'round cap'

def search(R,aut,deadline,depth):
    if not R.close(): return 'closed'
    code=refine(R,aut,deadline,3 if depth==0 else 1)
    if code in ('budget','closed') or depth>=2: return code
    z=min(R.top,key=lambda a:((a&R.live).bit_count(),a not in R.claim,a))
    c=R.claim.get(z)
    aut=[p for p in aut if c is None or tuple(sorted(p[u] for u in c))==c]
    reps={}
    for i in bits(z&R.live):
        reps.setdefault(min(pe(R.tr[i],p) for p in aut),i)
    for i in reps.values():
        n=R.n
        H=Node(add(R.B,R.tr[i]),R.must|({(c,n)} if c else set()),R,i)
        stats['branches']+=1
        a=[p+(n,) for p in aut if pe(R.tr[i],p)==R.tr[i]]
        val=search(H,a,deadline,depth+1)
        if val!='closed': return val
    return 'closed'

start=time.monotonic()
for ix,ms in res.items():
    D=Ds[ix]; core=inner(D,range(4))
    aut=[p for p in allp if pm(core,p)==core]
    for m in ms:
        # Maximize (#edges, canonical mask) over all viable stars at
        # any center in the orbit of 0. No condition on other centers.
        eligible=defaultdict(set)
        for p in aut:
            for a in ms:
                if (a.bit_count(),a)<=(m.bit_count(),m):
                    eligible[p[0]].add(pm(a,p))
        B=D[:]
        for v in range(4): B=add(B,1<<v)
        for j,(u,v) in enumerate(P):
            if m>>j&1: B[4+u]|=1<<(4+v); B[4+v]|=1<<(4+u)
        syms=[p+tuple(4+j for j in p) for p in aut if p[0]==0 and pm(m,p)==m]
        must={(tuple(i for i in range(4) if i!=v),4+v) for v in range(4)}
        stats=Counter()
        R=Node(B,must)
        code=search(R,syms,min(start+267,time.monotonic()+42),0)
        print(ix,m,code,dict(stats),'elapsed',round(time.monotonic()-start,1),flush=True)
```
