```python
from itertools import combinations as C, permutations, product
from functools import lru_cache
from collections import defaultdict, Counter
import networkx as nx
import time
from pysat.solvers import Minisat22

prior={44:[0,1],46:[0,512],48:[0,1],49:[0,512],50:[0,2,266],
       51:[0,2,19,32,183,608,1023],52:[0,1,15,19,183,191,511,1023]}
jobs=[(44,1),(46,512),(48,1),(49,512),(50,2),(51,2),(51,32),
      (52,1),(52,1023),(52,0)]
def bits(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s^=b
def un(seq):
    z=0
    for a in seq: z|=a
    return z
def inner(B,S):
    return sum((B[u]>>v&1)<<j for j,(u,v) in enumerate(C(S,2)))
def add(B,t):
    n=len(B)
    return [q|((t>>i&1)<<n) for i,q in enumerate(B)]+[t]
def perm(s,p):
    return sum(1<<p[i] for i in bits(s))
P=list(C(range(5),2))
def scaffold(ix,m):
    G=nx.graph_atlas(ix)
    D=[sum(1<<j for j in G[i]) for i in range(5)]
    B=D[:]
    for v in range(5): B=add(B,1<<v)
    for j,(u,v) in enumerate(P):
        if m>>j&1:
            B[5+u]|=1<<(5+v); B[5+v]|=1<<(5+u)
    allow=set(); aut=[]
    for a in nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter():
        p=[P.index(tuple(sorted((a[u],a[v])))) for u,v in P]
        allow.update(perm(v,p) for v in prior[ix] if (v.bit_count(),v)<=(m.bit_count(),m))
        if perm(m,p)==m: aut.append([a[i] for i in range(5)]+[5+a[i] for i in range(5)])
    return B,allow,aut

T={h:defaultdict(set) for h in (4,5)}
for p in permutations(range(6)):
    if p[0]>p[-1]: continue
    for h in (4,5):
        S=range(h)
        key=sum(1<<j for j,(u,v) in enumerate(C(S,2)) if abs(p[u]-p[v])==1)
        vals=tuple(sum(1<<u for u in S if abs(p[u]-p[v])==1) for v in range(h,6))
        T[h][key].add(vals+((int(abs(p[4]-p[5])==1),) if h==4 else ()))

def groups(S,hits,allT):
    g=[allT]
    for v in S:
        b=hits[v]
        g=[a&~b for a in g]+[a&b for a in g]
    return g

class Bank:
    def __init__(self,B,allow,parent=None,pin=None):
        self.B=B; self.allow=allow; n=len(B); full=(1<<n)-1
        if parent is None:
            raw=[i for i in range(1,1<<n) if i&31]
        else:
            raw=[t|(e<<(n-1)) for e in (0,1) for j,t in enumerate(parent.tr)
                 if parent.live>>j&1 and parent.rel[e][pin]>>j&1]
        priv=[[u for u in range(5,n) if B[u]&31==1<<d] for d in range(5)]
        assert all(inner(B,S) in allow for S in product(*priv))
        tr=[]
        for t in raw:
            if (t&31).bit_count()==1:
                g=priv[:]; g[(t&31).bit_length()-1]=[n]
                A=add(B,t)
                if any(inner(A,S) not in allow for S in product(*g)): continue
            tr.append(t)
        def hits_for(tr):
            return [sum(1<<i for i,t in enumerate(tr) if t>>v&1) for v in range(n)]
        hits=hits_for(tr); allT=(1<<len(tr))-1; live=allT
        for S in C(range(n),5):
            if parent and n-1 not in S: continue
            pat=T[5][inner(B,S)]
            if pat:
                gs=groups(S,hits,allT)
                for (u,) in pat: live&=~gs[u]
        self.tr=tr=[tr[i] for i in bits(live)]
        self.index={t:i for i,t in enumerate(tr)}
        self.hits=hits=hits_for(tr); nt=len(tr); allT=(1<<nt)-1
        rel=[[allT for _ in tr] for _ in (0,1)]
        if parent:
            old=[parent.index[t&((1<<(n-1))-1)] for t in tr]
            copies=[0]*len(parent.tr)
            for i,j in enumerate(old): copies[j]|=1<<i
            for e in (0,1):
                cache={}
                for i,j in enumerate(old):
                    v=parent.rel[e][j]
                    if v not in cache: cache[v]=un(copies[k] for k in bits(parent.live&~v))
                    rel[e][i]&=~cache[v]
        for S in C(range(n),4):
            if parent and n-1 not in S: continue
            pat=T[4][inner(B,S)]
            if pat:
                gs=groups(S,hits,allT)
                for u,v,e in pat:
                    if gs[v]:
                        keep=~gs[v]
                        for i in bits(gs[u]): rel[e][i]&=keep
        pts=[(i,(t&31).bit_length()-1) for i,t in enumerate(tr) if (t&31).bit_count()==1]
        for (i,p),(j,q) in C(pts,2):
            if p==q: continue
            g=priv[:]; g[p]=[n]; g[q]=[n+1]
            A=add(add(B,tr[i]),tr[j])
            mask=1<<P.index(tuple(sorted((p,q))))
            masks=[inner(A,S) for S in product(*g)]
            for e in (0,1):
                if any((v|(mask if e else 0)) not in allow for v in masks):
                    rel[e][i]&=~(1<<j); rel[e][j]&=~(1<<i)
        self.rel=rel
        sl=self.sl=Minisat22()
        cl=[q|1<<v for v,q in enumerate(B)]
        cs=self.cs=list(C(range(n),3)); idx=self.idx={c:i for i,c in enumerate(cs)}
        sub=[]
        for k in (2,3,4):
            for S in C(range(n),k):
                z=sum(1<<v for v in S)
                b=un(cl[v] for v in S)
                avoid=allT&~un(hits[v] for v in S)
                reach=z&-z
                for _ in range(k-1): reach|=un(B[v] for v in bits(reach))&z
                if b==full and (k==3 or k==4 and reach==z):
                    sl.add_clause([i+1 for i in bits(avoid)])
                if k<4: sub.append((z,b,avoid,k))
        for u,v in permutations(range(n),2):
            if not B[u]&~cl[v]:
                sl.add_clause([i+1 for i in bits(hits[u]&~hits[v])])
        for i,t in enumerate(tr):
            for j in bits(((1<<i)-1)&~(rel[0][i]|rel[1][i])):
                sl.add_clause([-i-1,-j-1])
            demand=set()
            for u in range(n):
                if not t&~cl[u]: demand.add(rel[1][i]&~hits[u])
                if not B[u]&~t: demand.add(rel[0][i]&hits[u])
            for s,b,a,k in sub:
                if b|t!=full: continue
                if k==3:
                    seen=t&s
                    for _ in range(2): seen|=s&un(B[u] for u in bits(seen))
                    if seen!=s: continue
                demand.add(rel[0][i]&a)
            kept=[]
            for a in sorted(demand,key=int.bit_count):
                if a>>i&1 or any(b&a==b for b in kept): continue
                kept.append(a)
                sl.add_clause([-i-1]+[v+1 for v in bits(a)])
        live=self.support()
        self.closed=[q|(a<<n) for q,a in zip(cl,hits)]
        self.closed.extend(t|((a|1<<i)<<n) for i,(t,a) in enumerate(zip(tr,rel[1])))
        self.safe=[(full|(live<<n))&~un(self.closed[v] for v in c) for c in cs]
        self.moves=[]
        if all(self.safe) and self.feasible:
            self.moves=[{idx[z] for p in product(*(bits(cl[u]) for u in c))
                         if (z:=tuple(sorted(p))) in idx} for c in cs]
    def support(self):
        sl=self.sl; nt=len(self.tr)
        self.feasible=sl.solve()
        self.live=0
        if self.feasible:
            left=(1<<nt)-1
            while left:
                b=left&-left
                if sl.solve(assumptions=[b.bit_length()]):
                    s=sum(1<<(x-1) for x in sl.get_model() if 0<x<=nt)
                    self.live|=s; left&=~s
                else: left^=b
        return self.live
    def close(self):
        safe=self.safe
        while self.feasible and all(safe):
            pre={s:un(self.closed[v] for v in bits(s)) for s in set(safe)}
            new=[]
            for s,js in zip(safe,self.moves):
                for j in js:
                    s&=pre[safe[j]]
                    if not s: break
                new.append(s)
            if new==safe:
                self.safe=safe
                return True
            safe=new
        self.safe=[0]*len(safe)
        return False

def run(ix,m,limit):
    B,allow,aut=scaffold(ix,m); n=len(B); bb=(1<<n)-1
    R=Bank(B,allow)
    if not R.close():
        R.sl.delete()
        return 'initial capture',{}
    actions=[]
    for a in aut:
        pt=[R.index[perm(t,a)] for t in R.tr]
        pc=[R.idx[tuple(sorted(a[v] for v in c))] for c in R.cs]
        actions.append((pt,pc))
    tested=set(); counts=Counter()
    while R.close():
        live=R.live
        unmet=set()
        # If both ordinary witnesses and the robber's compulsory replies are
        # already supportable without the untested types, choose a still-live
        # robber type. Otherwise branch on a minimum opening/structural list.
        for s in R.safe:
            if not s&bb: unmet.add(s>>n)
        for u,v in permutations(range(n),2):
            if not B[u]&~(B[v]|1<<v): unmet.add(live&R.hits[u]&~R.hits[v])
        remain=live&~sum(1<<i for i in tested)
        choices=[s for s in unmet if s and not s&~remain]
        if choices:
            pool=min(choices,key=lambda z:(z.bit_count(),z))
        else:
            pool=un(s>>n for s in R.safe)&remain
        if not pool:
            R.sl.delete()
            return 'survives pin tests',dict(counts)
        if time.monotonic()>limit:
            R.sl.delete()
            return 'budget',dict(counts)
        # Prefer large symmetry orbits, then likely robber choices.
        i=max(bits(pool),key=lambda j:(len({p[j] for p,a in actions}),
                                        sum(s>>(n+j)&1 for s in R.safe),-j))
        orb={p[i] for p,a in actions}
        tested.update(orb); counts['probes']+=1; counts['types_probed']+=len(orb)
        H=Bank(add(B,R.tr[i]),allow,R,i)
        if H.feasible and all(H.safe):
            # A win in the parent game is a win even after the representative
            # is named. Transfer only to the 120 placements lying in old B.
            proj=list(range(n))+[n+i]+[n+R.index[t&bb] for t in H.tr]
            fib=[0]*len(R.closed)
            for x,y in enumerate(proj): fib[y]|=1<<x
            for c,s in zip(R.cs,R.safe):
                H.safe[H.idx[c]]&=un(fib[v] for v in bits(s))
        if not H.close():
            counts['globally_banned']+=len(orb)
            for j in orb: R.sl.add_clause([-j-1])
            live=R.support()
            for h in range(len(R.cs)): R.safe[h]&=bb|(live<<n)
        else:
            # At C the real robber of type i is the actual pinned vertex,
            # not an arbitrary vertex of some favorable type.
            for h,c in enumerate(R.cs):
                if not H.safe[H.idx[c]]>>n&1:
                    for p,a in actions:
                        f=1<<(n+p[i]); j=a[h]
                        if R.safe[j]&f: counts['state_deletions']+=1
                        R.safe[j]&=~f
        H.sl.delete()
    R.sl.delete()
    return 'capture or incompatible palette',dict(counts)

start=time.monotonic()
for ix,m in jobs:
    elapsed=time.monotonic()-start
    if elapsed>248: break
    ans=run(ix,m,min(start+258,time.monotonic()+26))
    print(ix,m,ans,'elapsed',round(time.monotonic()-start,1),flush=True)
```
