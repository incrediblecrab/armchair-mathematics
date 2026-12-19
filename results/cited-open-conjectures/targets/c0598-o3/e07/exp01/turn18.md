```python
from itertools import combinations as C, permutations, product
from collections import Counter, defaultdict
from functools import lru_cache
import time
import networkx as nx

# SAT-free replay: an unavailable witness is checked by bit-set intersection.
# If q is the only possible witness conditional on type i, every other
# type coexisting with i must also coexist with q.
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

def components(A,s):
    res=[]
    while s:
        a=s&-s
        while True:
            b=a|(U(A[i] for i in bits(a))&s)
            if a==b: break
            a=b
        res.append(a); s^=a
    return res

P6=set(); F={k:defaultdict(set) for k in (4,5)}
for p in permutations(range(6)):
    if p[0]>p[-1]: continue
    A=[sum(1<<j for j in range(6) if abs(p[i]-p[j])==1) for i in range(6)]
    P6.add(inner(A,range(6)))
    for k in F:
        F[k][inner(A,range(k))].add(tuple(A[v]&((1<<k)-1) for v in range(k,6))
            +((A[4]>>5&1,) if k==4 else ()))

def part(S,h,allT):
    g=[allT]
    for v in S:
        g=[a&~h[v] for a in g]+[a&h[v] for a in g]
    return g

class Bank:
    def __init__(self,B,dp,allowed=None,R=None,pin=None):
        self.B=B; self.n=n=len(B); full=(1<<n)-1
        self.dp=dp; self.allowed=allowed
        if R is None:
            tr=[t for t in range(1,1<<n) if t&31]
        else:
            tr=[t|(e<<(n-1)) for e in (0,1) for j,t in enumerate(R.tr)
                if (R.live&R.rel[e][pin])>>j&1]
        def hits(ts):
            return [sum(1<<j for j,t in enumerate(ts) if t>>v&1) for v in range(n)]
        if R is None:
            h=hits(tr); allT=(1<<len(tr))-1; live=allT
            for S in C(range(n),5):
                pat=F[5][inner(B,S)]
                if pat:
                    g=part(S,h,allT)
                    for a, in pat: live&=~g[a]
            tr=[tr[i] for i in bits(live)]
        pg=[[v for v in range(5,n) if B[v]&31==1<<d] for d in dp]
        color={1<<d:i for i,d in enumerate(dp)}
        if allowed is not None:
            assert all(inner(B,S) in allowed for S in product(*pg))
            def ok(t):
                p=color.get(t&31)
                if p is None: return True
                A=add(B,t); g=pg[:]; g[p]=[n]
                return all(inner(A,S) in allowed for S in product(*g))
            tr=[t for t in tr if ok(t)]
        self.tr=tr; self.index={t:i for i,t in enumerate(tr)}
        self.h=h=hits(tr); self.nt=nt=len(tr); self.live=allT=(1<<nt)-1
        rel=self.rel=[[allT for t in tr] for _ in (0,1)]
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
            pat=F[4][inner(B,S)]
            if pat:
                g=part(S,h,allT)
                for a,b,e in pat:
                    if g[b]:
                        keep=~g[b]
                        for i in bits(g[a]): rel[e][i]&=keep
        if allowed is not None:
            pr=[(i,color[t&31]) for i,t in enumerate(tr) if t&31 in color]
            for (i,p),(j,q) in C(pr,2):
                if p==q: continue
                g=pg[:]; g[p]=[n]; g[q]=[n+1]
                A=add(add(B,tr[i]),tr[j])
                for e in (0,1):
                    if e: A[n]|=1<<(n+1); A[n+1]|=1<<n
                    if any(inner(A,S) not in allowed for S in product(*g)):
                        rel[e][i]&=~(1<<j); rel[e][j]&=~(1<<i)
        cl=self.cl=[a|1<<v for v,a in enumerate(B)]
        cs=self.cs=list(C(range(n),3)); idx=self.idx={c:i for i,c in enumerate(cs)}
        nb=[list(bits(q)) for q in cl]
        self.moves=[{idx[z] for p in product(*(nb[v] for v in c))
                     if (z:=tuple(sorted(p))) in idx} for c in cs]
        close=[q|(a<<n) for q,a in zip(cl,h)]
        self.safe=[(full|(allT<<n))&~U(close[v] for v in c) for c in cs]
        if R is not None:
            fib=[0]*(n-1+R.nt)
            for v in range(n-1): fib[v]=1<<v
            fib[n-1+pin]|=1<<(n-1)
            for i,j in enumerate(old): fib[n-1+j]|=1<<(n+i)
            for c,s in zip(R.cs,R.safe): self.safe[idx[c]]&=U(fib[v] for v in bits(s))
        self.top=set(); self.req=[(set(),set()) for _ in tr]
        self.fixed4=False
        for k in (2,3,4):
            for S in C(range(n),k):
                z=sum(1<<v for v in S); cc=components(B,z)
                miss=full&~U(cl[v] for v in S); avoid=allT&~U(h[v] for v in S)
                if not miss and (k==3 or k==4 and len(cc)==1):
                    self.top.add(avoid)
                    if k==4 and not avoid: self.fixed4=True
                if k==4 or allowed is None: continue
                for i,t in enumerate(tr):
                    if not miss&~t and (k==2 or all(t&a for a in cc)):
                        self.req[i][0].add(avoid)
        if allowed is not None:
            for u,v in permutations(range(n),2):
                if not B[u]&~cl[v]: self.top.add(h[u]&~h[v])
            for i,t in enumerate(tr):
                for v in range(n):
                    if not t&~cl[v]: self.req[i][1].add(allT&~h[v])
                    if not B[v]&~t: self.req[i][0].add(h[v])

    def game(self):
        n=self.n; full=(1<<n)-1
        closed=[q|(h<<n) for q,h in zip(self.cl,self.h)]
        closed.extend(t|((a|1<<i)<<n) for i,(t,a) in enumerate(zip(self.tr,self.rel[1])))
        safe=[s&(full|(self.live<<n)) for s in self.safe]
        while all(safe):
            pre={s:U(closed[r] for r in bits(s)) for s in set(safe)}
            nxt=[]
            for s,js in zip(safe,self.moves):
                for j in js:
                    s&=pre[safe[j]]
                    if not s: break
                nxt.append(s)
            if nxt==safe: break
            safe=nxt
        self.safe=safe
        return all(safe)

    def close(self):
        n=self.n; full=(1<<n)-1; rel=self.rel
        while True:
            live=self.live
            if any(not z&live for z in self.top): return False
            co=[(a|b|1<<i)&live for i,(a,b) in enumerate(zip(*rel))]
            dead=0; changed=False
            for i in bits(live):
                can=co[i]
                for ds,nb in ((self.top,can),(self.req[i][0],rel[0][i]),(self.req[i][1],rel[1][i])):
                    for z in ds:
                        a=z&nb&can
                        if not a:
                            can=0; break
                        if a&(a-1)==0:
                            can&=co[a.bit_length()-1]
                    if not can: break
                if not can>>i&1: dead|=1<<i; continue
                for j in bits(co[i]&~can):
                    changed=True
                    for a in rel:
                        a[i]&=~(1<<j); a[j]&=~(1<<i)
            self.live&=~dead
            if changed or dead: continue
            if not self.game(): return False
            more={s>>n for s in self.safe if not s&full}-self.top
            if not more: return True
            self.top.update(more)

def refine(R,aut,deadline):
    if not R.close(): return 'root',0
    acts=[([R.index[pe(t,p)] for t in R.tr],[R.idx[tuple(sorted(p[u] for u in c))] for c in R.cs]) for p in aut]
    count=0
    while True:
        todo={min(a[i] for a,b in acts) for i in bits(R.live)}
        change=False
        while todo:
            if time.monotonic()>deadline: return 'budget',count
            i=None
            for s in sorted({z&R.live for z in R.top},key=lambda z:(z.bit_count(),z)):
                usable={min(a[j] for a,b in acts) for j in bits(s)}&todo
                if usable: i=min(usable); break
            if i is None: i=min(todo)
            todo.remove(i)
            if not R.live>>i&1: continue
            H=Bank(add(R.B,R.tr[i]),R.dp,R.allowed,R,i); count+=1
            upd=False
            if not H.close():
                R.live&=~U(1<<a[i] for a,b in acts); upd=True
            else:
                proj=[U(1<<H.old[k] for k in bits(H.live) if H.tr[k]>>R.n==e) for e in (0,1)]
                for e in (0,1):
                    for j in bits(R.live&R.rel[e][i]&~proj[e]):
                        for a,b in acts:
                            x,y=a[i],a[j]
                            if R.rel[e][x]>>y&1:
                                R.rel[e][x]&=~(1<<y); R.rel[e][y]&=~(1<<x); upd=True
                for h,c in enumerate(R.cs):
                    if H.safe[H.idx[c]]>>R.n&1: continue
                    for a,b in acts:
                        k=b[h]; f=1<<(R.n+a[i])
                        if R.safe[k]&f: R.safe[k]&=~f; upd=True
            if upd:
                change=True
                if not R.close(): return 'pinned',count
        if not change: return 'stable',count

start=time.monotonic(); total=Counter()
for ix,G in enumerate(nx.graph_atlas_g()):
    if len(G)!=5 or not nx.is_connected(G): continue
    D=[sum(1<<v for v in G[i]) for i in range(5)]
    dp=sorted(set(range(5))-set(nx.articulation_points(G)))
    pairs=list(C(dp,2))
    aut=[tuple(a[i] for i in range(5)) for a in nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
    sy={p:tuple(pairs.index(tuple(sorted((p[u],p[v])))) for u,v in pairs) for p in aut}
    can=[min(pe(z,a) for a in sy.values()) for z in range(1<<len(pairs))]
    raw={}
    for m in set(can):
        total['orbits']+=1
        B=D[:]
        for d in dp: B=add(B,1<<d)
        for k,(u,v) in enumerate(C(range(5,len(B)),2)):
            if m>>k&1: B[u]|=1<<v; B[v]|=1<<u
        if any(inner(B,s) in P6 for s in C(range(len(B)),6)): continue
        total['P6free']+=1
        H=Bank(B,dp)
        if not H.fixed4 and H.game(): raw[m]=B
    for m,B in sorted(raw.items()):
        allowed={j for j,k in enumerate(can) if k in raw and (k.bit_count(),k)<=(m.bit_count(),m)}
        sym=[p+tuple(5+dp.index(p[v]) for v in dp) for p in aut if pe(m,sy[p])==m]
        R=Bank(B,dp,allowed)
        status,pins=refine(R,sym,min(start+264,time.monotonic()+22))
        total[status]+=1; total['named representatives']+=pins
        print(ix,m,status,pins,'elapsed',round(time.monotonic()-start,1),flush=True)
    if time.monotonic()-start>263: break
print('SAT-free replay',dict(total))
```
