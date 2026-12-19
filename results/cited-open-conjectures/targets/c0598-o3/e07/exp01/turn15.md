```python
from itertools import combinations as C, permutations, product
from collections import defaultdict, Counter
from functools import lru_cache
import time
import networkx as nx

# Independent four-set audit. Project *edge and nonedge* support back
# from a named representative, not just whether its type is possible.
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

def inner(A,S):
    return sum((A[u]>>v&1)<<j for j,(u,v) in enumerate(C(S,2)))

def pm(t,p):
    return sum(1<<p[j] for j in bits(t))

P=set()
T={k:defaultdict(set) for k in (4,5)}
for p in permutations(range(6)):
    if p[0]>p[-1]: continue
    A=[sum(1<<j for j in range(6) if abs(p[i]-p[j])==1) for i in range(6)]
    P.add(inner(A,range(6)))
    for k in T:
        T[k][inner(A,range(k))].add(tuple(A[i]&((1<<k)-1) for i in range(k,6))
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
        self.top=set()
        self.req=[(set(),set()) for _ in tr]
        for u,v in permutations(range(n),2):
            if not B[u]&~cl[v]: self.top.add(h[u]&~h[v])
        for a,b,c in cs:
            if cl[a]|cl[b]|cl[c]==full:
                self.top.add(allT&~(h[a]|h[b]|h[c]))
        for i,t in enumerate(tr):
            for u in range(n):
                if not t&~cl[u]: self.req[i][1].add(allT&~h[u])
                if not B[u]&~t: self.req[i][0].add(h[u])
            for a,b in C(range(n),2):
                if cl[a]|cl[b]|t==full:
                    self.req[i][0].add(allT&~(h[a]|h[b]))
        closed=[q|(mask<<n) for q,mask in zip(cl,h)]
        self.safe=[(full|(allT<<n))&~U(closed[v] for v in c) for c in cs]
        if R is not None:
            fib=[0]*(n-1+R.nt)
            for v in range(n-1): fib[v]=1<<v
            fib[n-1+pin]|=1<<(n-1)
            for i,j in enumerate(old): fib[n-1+j]|=1<<(n+i)
            for c,s in zip(R.cs,R.safe):
                self.safe[idx[c]]&=U(fib[v] for v in bits(s))

    def close(self):
        n=self.n; full=(1<<n)-1; live=self.live; rel=self.rel; B=self.B
        wanted={(self.idx[c],r) for c,r in self.must}
        while True:
            # Positive witness lists and binary type coexistence. Forcing
            # one type cannot invalidate any top-level existential list.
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
            for h,v in wanted:
                for j in self.moves[h]:
                    a=closed[v]&safe[j]
                    if not a&full: lists.add(a>>n)
            self.safe=safe
            if lists<=self.top:
                self.live=live
                return True
            self.top.update(lists)

def refine(R,aut,deadline,roundcap=4):
    assert all(len(p)==R.n for p in aut)
    acts=[([R.index[pm(t,p)] for t in R.tr],
           [R.idx[tuple(sorted(p[v] for v in c))] for c in R.cs]) for p in aut]
    stat=Counter()
    for rd in range(roundcap):
        if not R.close(): return 'closed',dict(stat)
        reps={min(p[i] for p,a in acts) for i in bits(R.live)}
        def priority(i):
            lists=[(a&R.live).bit_count() for a in R.top if a>>i&1]
            return (min(lists,default=10**8),-sum(s>>(R.n+i)&1 for s in R.safe),i)
        touched=False
        for i in sorted(reps,key=priority):
            if time.monotonic()>deadline: return 'budget',dict(stat)
            if not R.live>>i&1: continue
            n=R.n
            H=Node(add(R.B,R.tr[i]),R.must,R,i)
            stat['pins']+=1
            if not H.close():
                before=R.live
                R.live&=~U(1<<p[i] for p,a in acts)
                stat['banned']+=(before^R.live).bit_count()
                touched=True
            else:
                proj=[U(1<<H.old[k] for k in bits(H.live) if H.tr[k]>>n==e) for e in (0,1)]
                for e in (0,1):
                    lost=R.live&R.rel[e][i]&~proj[e]
                    for j in bits(lost):
                        for p,a in acts:
                            u,v=p[i],p[j]
                            if R.rel[e][u]>>v&1:
                                stat['pair_deletions']+=1
                                R.rel[e][u]&=~(1<<v)
                                R.rel[e][v]&=~(1<<u)
                                touched=True
                for h,c in enumerate(R.cs):
                    if H.safe[H.idx[c]]>>n&1: continue
                    for p,a in acts:
                        k=a[h]; f=1<<(n+p[i])
                        if R.safe[k]&f:
                            touched=True; stat['state_deletions']+=1
                            R.safe[k]&=~f
            if not R.close(): return 'closed',dict(stat)
        stat['scans']+=1
        if not touched: return 'stable',dict(stat)
    return 'round cap',dict(stat)

atlas=nx.graph_atlas_g(); start=time.monotonic()
jobs=[]
for ix,G in enumerate(atlas):
    if len(G)!=4 or not nx.is_connected(G): continue
    D=[sum(1<<j for j in G[i]) for i in range(4)]
    pairs=list(C(range(4),2)); pa={p:i for i,p in enumerate(pairs)}
    autos=[tuple(a[v] for v in range(4)) for a in nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
    roots=[]
    for d in range(4):
        syms=[(p,[pa[tuple(sorted((p[u],p[v])))] for u,v in pairs]) for p in autos if p[d]==d]
        cases=[]
        for m in range(64):
            if any(not(m>>j&1) for j,p in enumerate(pairs) if d in p): continue
            if min(pm(m,p) for a,p in syms)!=m: continue
            B=D[:]
            for i in range(4): B=add(B,1<<i)
            for j,(u,v) in enumerate(pairs):
                if m>>j&1: B[4+u]|=1<<(4+v); B[4+v]|=1<<(4+u)
            if any(inner(B,s) in P for s in C(range(8),6)): continue
            gs=[a+tuple(4+j for j in a) for a,p in syms if pm(m,p)==m]
            cases.append((ix,m,B,gs))
        roots.append((len(cases),d,cases))
    jobs.extend(min(roots,key=lambda a:a[:2])[2])
must={(tuple(i for i in range(4) if i!=v),4+v) for v in range(4)}
ct=Counter()
for ix,m,B,aut in jobs:
    left=260-(time.monotonic()-start)
    if left<1: break
    R=Node(B,must)
    ans,st=refine(R,aut,min(start+260,time.monotonic()+min(left,14)))
    ct[ans]+=1
    print(ix,m,ans,st,'elapsed',round(time.monotonic()-start,1),flush=True)
print('four-set star audit',dict(ct),'of',len(jobs))
```
