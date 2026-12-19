```python
from itertools import combinations as C, permutations, product
from functools import lru_cache
from collections import Counter, defaultdict
from pysat.solvers import Minisat22
import networkx as nx
import time

# Independent replay of the five-core reduction. Recompute the initial
# survivors instead of seeding them from a previous run. For each possible
# maximal private mask, pin representatives and project BOTH adjacency
# outcomes back. No assumptions about other five-sets are used.
def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b

def U(xs):
    a=0
    for x in xs: a|=x
    return a

def add(A,t):
    return [q|((t>>i&1)<<len(A)) for i,q in enumerate(A)]+[t]

def pe(t,p):
    return sum(1<<p[j] for j in bits(t))

def inner(A,S):
    return sum((A[u]>>v&1)<<i for i,(u,v) in enumerate(C(S,2)))

def comp(A,z):
    a=z&-z
    while True:
        b=a|(U(A[v] for v in bits(a))&z)
        if b==a: return a
        a=b

def components(A,z):
    out=[]
    while z:
        a=comp(A,z); out.append(a); z^=a
    return out

edges=list(C(range(6),2))
P6=set(); F={k:defaultdict(set) for k in (4,5)}
for es in C(range(15),5):
    A=[0]*6
    for j in es:
        u,v=edges[j]; A[u]|=1<<v; A[v]|=1<<u
    if sorted(x.bit_count() for x in A)!=[1,1,2,2,2,2] or comp(A,63)!=63: continue
    P6.add(sum(1<<j for j in es))
    for k in F:
        F[k][inner(A,range(k))].add(tuple(A[v]&((1<<k)-1) for v in range(k,6))
            +((A[4]>>5&1,) if k==4 else ()))
assert len(P6)==360

def partition(S,hit,full):
    g=[full]
    for v in S:
        g=[a&~hit[v] for a in g]+[a&hit[v] for a in g]
    return g

class Bank:
    def __init__(self,B,Dpriv,allow=None,parent=None,pin=None):
        self.B=B; self.n=n=len(B); self.allow=allow; self.dp=Dpriv
        full=(1<<n)-1
        if parent is None:
            tr=[t for t in range(1,1<<n) if t&31]
        else:
            tr=[t|(e<<(n-1)) for e in (0,1) for i,t in enumerate(parent.tr)
                if (parent.live&parent.rel[e][pin])>>i&1]
        def hits(tr):
            return [sum(1<<i for i,t in enumerate(tr) if t>>v&1) for v in range(n)]
        if parent is None:
            h=hits(tr); allT=(1<<len(tr))-1; live=allT
            for S in C(range(n),5):
                pat=F[5][inner(B,S)]
                if pat:
                    g=partition(S,h,allT)
                    for a, in pat: live&=~g[a]
            tr=[tr[i] for i in bits(live)]
        pg=[[v for v in range(5,n) if B[v]&31==1<<d] for d in Dpriv]
        colors={1<<d:i for i,d in enumerate(Dpriv)}
        if allow is not None:
            assert all(inner(B,S) in allow for S in product(*pg))
            def acceptable(t):
                p=colors.get(t&31)
                if p is None: return True
                A=add(B,t); g=pg[:]; g[p]=[n]
                return all(inner(A,S) in allow for S in product(*g))
            tr=[t for t in tr if acceptable(t)]
        self.tr=tr; self.index={t:i for i,t in enumerate(tr)}; h=self.h=hits(tr)
        nt=self.nt=len(tr); allT=self.live=(1<<nt)-1
        rel=self.rel=[[allT for t in tr] for _ in (0,1)]
        if parent:
            self.old=old=[parent.index[t&((1<<(n-1))-1)] for t in tr]
            copies=[0]*parent.nt
            for i,j in enumerate(old): copies[j]|=1<<i
            for e in (0,1):
                cache={}
                for i,j in enumerate(old):
                    v=parent.rel[e][j]
                    if v not in cache: cache[v]=U(copies[q] for q in bits(parent.live&~v))
                    rel[e][i]&=~cache[v]
        for S in C(range(n),4):
            if parent and n-1 not in S: continue
            pat=F[4][inner(B,S)]
            if pat:
                g=partition(S,h,allT)
                for a,b,e in pat:
                    if g[b]:
                        keep=~g[b]
                        for i in bits(g[a]): rel[e][i]&=keep
        if allow is not None:
            pr=[(i,colors[t&31]) for i,t in enumerate(tr) if t&31 in colors]
            for (i,p),(j,q) in C(pr,2):
                if p==q: continue
                g=pg[:]; g[p]=[n]; g[q]=[n+1]
                A=add(add(B,tr[i]),tr[j])
                for e in (0,1):
                    if e: A[n]|=1<<(n+1); A[n+1]|=1<<n
                    if any(inner(A,S) not in allow for S in product(*g)):
                        rel[e][i]&=~(1<<j); rel[e][j]&=~(1<<i)
        cl=self.cl=[a|1<<v for v,a in enumerate(B)]
        cs=self.cs=list(C(range(n),3)); idx=self.idx={c:i for i,c in enumerate(cs)}
        nb=[list(bits(q)) for q in cl]
        self.moves=[{idx[z] for p in product(*(nb[v] for v in c))
                     if (z:=tuple(sorted(p))) in idx} for c in cs]
        close=[a|(b<<n) for a,b in zip(cl,h)]
        self.safe=[(full|(allT<<n))&~U(close[v] for v in c) for c in cs]
        if parent:
            fib=[0]*len(parent.closed())
            for j in range(n-1): fib[j]=1<<j
            fib[n-1+pin]|=1<<(n-1)
            for i,j in enumerate(old): fib[n-1+j]|=1<<(n+i)
            for c,s in zip(parent.cs,parent.safe):
                self.safe[idx[c]]&=U(fib[v] for v in bits(s))
        self.top=set(); self.req=[(set(),set()) for _ in tr]
        self.fixed4=False
        for k in (2,3,4):
            for S in C(range(n),k):
                z=sum(1<<v for v in S); cc=components(B,z)
                miss=full&~U(cl[v] for v in S); avoid=allT&~U(h[v] for v in S)
                if not miss and (k==3 or k==4 and len(cc)==1):
                    self.top.add(avoid)
                    if k==4 and not avoid: self.fixed4=True
                if k==4 or allow is None: continue
                for i,t in enumerate(tr):
                    if not miss&~t and (k==2 or all(t&a for a in cc)):
                        self.req[i][0].add(avoid)
        if allow is not None:
            for u,v in permutations(range(n),2):
                if not B[u]&~cl[v]: self.top.add(h[u]&~h[v])
            for i,t in enumerate(tr):
                for v in range(n):
                    if not t&~cl[v]: self.req[i][1].add(allT&~h[v])
                    if not B[v]&~t: self.req[i][0].add(h[v])

    def closed(self):
        n=self.n
        return ([q|(h<<n) for q,h in zip(self.cl,self.h)]+
                [t|((a|1<<i)<<n) for i,(t,a) in enumerate(zip(self.tr,self.rel[1]))])

    def game(self):
        closed=self.closed(); n=self.n; full=(1<<n)-1
        safe=[s&(full|(self.live<<n)) for s in self.safe]
        while all(safe):
            pre={s:U(closed[v] for v in bits(s)) for s in set(safe)}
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
        n=self.n; full=(1<<n)-1; live=self.live
        with Minisat22() as sl:
            for i in range(self.nt):
                if not live>>i&1:
                    sl.add_clause([-i-1]); continue
                for j in bits(((1<<i)-1)&live&~(self.rel[0][i]|self.rel[1][i])):
                    sl.add_clause([-i-1,-j-1])
                ds={s&self.rel[e][i]&live for e in (0,1) for s in self.req[i][e]}
                keep=[]
                for s in sorted(ds,key=int.bit_count):
                    if s>>i&1 or any(a&s==a for a in keep): continue
                    keep.append(s)
                    sl.add_clause([-i-1]+[j+1 for j in bits(s)])
            seen=set()
            while True:
                for s in self.top-seen: sl.add_clause([i+1 for i in bits(s&live)])
                seen.update(self.top)
                if not sl.solve(): return False
                sup=0; todo=live
                while todo:
                    b=todo&-todo
                    if sl.solve(assumptions=[b.bit_length()]):
                        m=sum(1<<(j-1) for j in sl.get_model() if 0<j<=self.nt)
                        sup|=m; todo&=~m
                    else: todo^=b
                self.live=live=sup
                if not self.game(): return False
                self.top.update(s>>n for s in self.safe if not s&full)
                if self.top<=seen: return True

def audit(R,aut,deadline):
    if not R.close(): return 'root exclusion',0
    acts=[([R.index[pe(t,p)] for t in R.tr],
           [R.idx[tuple(sorted(p[v] for v in c))] for c in R.cs]) for p in aut]
    count=0; touched=True
    while touched:
        touched=False
        todo={min(a[i] for a,b in acts) for i in bits(R.live)}
        while todo:
            if time.monotonic()>deadline: return 'budget',count
            lists=sorted({s&R.live for s in R.top},key=lambda s:(s.bit_count(),s))
            i=None
            for s in lists:
                js={min(a[j] for a,b in acts) for j in bits(s)}&todo
                if js:
                    i=min(js); break
            if i is None: i=min(todo)
            todo.remove(i)
            if not R.live>>i&1: continue
            H=Bank(add(R.B,R.tr[i]),R.dp,R.allow,R,i); count+=1
            if not H.close():
                R.live&=~U(1<<a[i] for a,b in acts); touched=True
            else:
                proj=[U(1<<H.old[k] for k in bits(H.live) if H.tr[k]>>R.n==e) for e in (0,1)]
                for e in (0,1):
                    for j in bits(R.live&R.rel[e][i]&~proj[e]):
                        for a,b in acts:
                            x,y=a[i],a[j]
                            if R.rel[e][x]>>y&1:
                                R.rel[e][x]&=~(1<<y); R.rel[e][y]&=~(1<<x)
                                touched=True
                for h,c in enumerate(R.cs):
                    if H.safe[H.idx[c]]>>R.n&1: continue
                    for a,b in acts:
                        k=b[h]; f=1<<(R.n+a[i])
                        if R.safe[k]&f: R.safe[k]&=~f; touched=True
            if touched and not R.close(): return 'pin exclusion',count
    return 'stable',count

start=time.monotonic(); jobs=[]; total=Counter()
for ix,G in enumerate(nx.graph_atlas_g()):
    if len(G)!=5 or not nx.is_connected(G): continue
    D=[sum(1<<v for v in G[i]) for i in range(5)]
    priv=sorted(set(range(5))-set(nx.articulation_points(G)))
    pairs=list(C(priv,2))
    aut=[tuple(a[i] for i in range(5)) for a in nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
    syms={p:tuple(pairs.index(tuple(sorted((p[u],p[v])))) for u,v in pairs) for p in aut}
    canon=[min(pe(z,a) for a in syms.values()) for z in range(1<<len(pairs))]
    raw={}
    for m in set(canon):
        total['orbits']+=1
        B=D[:]
        for d in priv: B=add(B,1<<d)
        for k,(u,v) in enumerate(C(range(5,len(B)),2)):
            if m>>k&1: B[u]|=1<<v; B[v]|=1<<u
        if any(inner(B,S) in P6 for S in C(range(len(B)),6)): continue
        total['P6free']+=1
        H=Bank(B,priv)
        if not H.fixed4 and H.game(): raw[m]=B
    total['raw survivors']+=len(raw)
    for m,B in sorted(raw.items()):
        allow={i for i,k in enumerate(canon) if k in raw and (k.bit_count(),k)<=(m.bit_count(),m)}
        sym=[p+tuple(5+priv.index(p[d]) for d in priv) for p in aut if pe(m,syms[p])==m]
        jobs.append((ix,m,B,priv,allow,sym))
print('exhaustive first stage',dict(total),flush=True)
for ix,m,B,dp,allow,sym in jobs:
    if time.monotonic()-start>257: break
    R=Bank(B,dp,allow)
    status,probes=audit(R,sym,min(start+262,time.monotonic()+(15 if ix==52 else 9)))
    total[status]+=1
    print(ix,m,status,probes,'elapsed',round(time.monotonic()-start,1),flush=True)
print('totals',dict(total))
```
