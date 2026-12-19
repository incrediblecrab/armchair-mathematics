```python
from itertools import combinations as comb, combinations_with_replacement as cwr, permutations, product
from functools import lru_cache, reduce
from operator import and_
from collections import Counter
from pysat.solvers import Solver
import time

# Independent replay: start with NO excluded seed, NO forbidden dominating
# four-set, and NO dominating-C6 lemma. Derive new forbidden dominating
# shapes only when one vacancy has exhausted all of its seed flags.
def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x-=b
def graph(n,E):
    g=[0]*n
    for v,w in E:
        g[v]|=1<<w
        g[w]|=1<<v
    return tuple(g)
def add(g,m):
    return tuple(a|((m>>i&1)<<len(g)) for i,a in enumerate(g))+(m,)
def code(g,S):
    return sum((g[i]>>j&1)<<k for k,(i,j) in enumerate(comb(S,2)))
E=list(comb(range(4),2))
def seed(a,b):
    return graph(8,[E[i] for i in bits(a)]+[(4+E[i][0],4+E[i][1]) for i in bits(b)]
                 +[(i,i+4) for i in range(4)])
@lru_cache(None)
def images(m):
    h=graph(4,[E[i] for i in bits(m)])
    return tuple(code(h,p) for p in permutations(range(4)))
P=set()
B4=[set() for _ in range(64)]
B5=[set() for _ in range(1024)]
for p in permutations(range(6)):
    if p[0]<p[-1]:
        g=graph(6,zip(p,p[1:]))
        P.add(code(g,range(6)))
        B5[code(g,range(5))].add(g[5]&31)
        if g[4]&32:B4[code(g,range(4))].add((g[4]&15,g[5]&15))
assert len(P)==360
shapes=(7,15,30,31,63)
flags={}
for a in shapes:
    for i in range(4):
        S=set()
        inc=sum(1<<j for j,e in enumerate(E) if i in e)
        for b in range(64):
            if b&inc!=inc:continue
            g=seed(a,b)
            if not any(code(g,J) in P for J in comb(range(8),6)):
                S.add(min(zip(images(a),images(b))))
        flags[a,i]=S
print("seed catalogue",len(set.union(*flags.values())),flush=True)
vac=[tuple(j for j in range(4) if j!=i) for i in range(4)]
R0=[(vac[i],4+i) for i in range(4)]

@lru_cache(None)
def planes(n):
    f=(1<<(1<<n))-1
    return [f//((1<<(1<<i))+1)<<(1<<i) for i in range(n)]
def groups(p,S,f):
    z=[f]
    for v in S:z=[a&~p[v] for a in z]+[a&p[v] for a in z]
    return z
@lru_cache(None)
def coords(n):
    C=list(cwr(range(n),3))
    return C,{c:i for i,c in enumerate(C)}
class Bag:
    def __init__(self,g,R):
        n=self.n=len(g)
        p=planes(n)
        f=(1<<(1<<n))-1
        ok=p[0]|p[1]|p[2]|p[3]
        for S in comb(range(n),5):
            d=B5[code(g,S)]
            if d:
                z=groups(p,S,f)
                for b in d:ok&=~z[b]
        self.m=list(bits(ok))
        out=((1<<len(self.m))-1)<<n
        self.F=out|((1<<n)-1)
        con=[sum(1<<(n+j) for j,m in enumerate(self.m) if m>>v&1) for v in range(n)]
        nb=self.nb=[a|1<<i|con[i] for i,a in enumerate(g)]+[b|out for b in self.m]
        for S in comb(range(n),4):
            d=B4[code(g,S)]
            if d:
                z=groups(con,S,out)
                cut=[0]*16
                for a,b in d:cut[a]|=z[b]
                for i,b in enumerate(cut):
                    if b:
                        for j in bits(z[i]):nb[j]&=~b
        for j in range(n,len(nb)):nb[j]|=1<<j
        self.C,self.ix=coords(n)
        step=[tuple(bits(a|1<<i)) for i,a in enumerate(g)]
        self.mv=[tuple({self.ix[tuple(sorted(d))] for d in product(*(step[v] for v in c))}) for c in self.C]
        T=[self.F&~(nb[a]|nb[b]|nb[c]) for a,b,c in self.C]
        self.req=[(self.ix[C],r) for C,r in R]
        self.live=False
        while 0 not in T and all(T[i]>>r&1 for i,r in self.req):
            ds={}
            for b in set(T):
                z=0
                for v in bits(b):
                    z|=nb[v]
                    if z==self.F:break
                ds[b]=z
            D=[ds[b] for b in T]
            U=[reduce(and_,map(D.__getitem__,ms),b) for b,ms in zip(T,self.mv)]
            if T==U:
                self.live=True
                break
            T=U
        self.T=T
    def static(self,g,banned):
        if not banned:return []
        out=set()
        for S in comb(range(self.n),4):
            if code(g,S) not in banned:continue
            b=self.F
            for v in S:b&=~self.nb[v]
            if not b&((1<<self.n)-1):out.add(b)
        return out

def replay(g,R,banned):
    n=len(g)
    M=Bag(g,R)
    if not M.live:return True,0,0
    idx={m:j for j,m in enumerate(M.m)}
    st={}
    nxt=len(idx)+1
    for i,b in enumerate(M.T):
        for v in bits(b):
            st[i,v]=nxt
            nxt+=1
    with Solver(name='g4') as sat:
        for i,r in M.req:sat.add_clause([st[i,r]])
        for (i,v),w in st.items():
            if v>=n:sat.add_clause([-w,v-n+1])
        for i,b in enumerate(M.T):sat.add_clause([st[i,v] for v in bits(b)])
        for (i,v),w in st.items():
            for j in M.mv[i]:
                if i!=j:sat.add_clause([-w]+[st[j,r] for r in bits(M.T[j]&M.nb[v])])
        for b in M.static(g,banned):sat.add_clause([v-n+1 for v in bits(b)])
        I=None
        count=0
        # Try the scarce reply/anticontact witnesses first.
        roles=list(M.static(g,banned))+[M.T[j]&M.nb[r] for i,r in M.req for j in M.mv[i]]
        order=sorted(range(len(idx)),key=lambda t:min([b.bit_count() for b in roles if b>>(n+t)&1]+[10000]))
        for t in order:
            m=M.m[t]
            count+=1
            H=add(g,m)
            A=Bag(H,R)
            guard=[-t-1]
            if not A.live:
                sat.add_clause(guard)
            else:
                proj=list(range(n))+[n+t]+[n+idx[b&((1<<n)-1)] for b in A.m]
                present=set(proj)
                for u in range(len(idx)):
                    if n+u not in present:sat.add_clause(guard+[-u-1])
                I=[A.ix[C] for C in M.C] if I is None else I
                for i,j in enumerate(I):
                    cover={proj[v] for v in bits(A.T[j])}
                    for v in bits(M.T[i]):
                        if v not in cover:sat.add_clause(guard+[-st[i,v]])
                    w=st.get((i,n+t))
                    if w is None:continue
                    if not A.T[j]>>n&1:sat.add_clause([-w]);continue
                    for h in M.mv[i]:
                        if h==i:continue
                        opts={st[h,proj[v]] for v in bits(A.T[I[h]]&A.nb[n]) if (h,proj[v]) in st}
                        sat.add_clause([-w]+list(opts))
                # Presence constraints: each opening, each reply to a required
                # state, and each required non-domination witness needs a lift.
                base=(1<<A.n)-1
                L=set()
                for b in list(A.T)+[A.T[j]&A.nb[r] for i,r in A.req for j in A.mv[i]]+list(A.static(H,banned)):
                    if not b&base:L.add(sum(1<<(proj[v]-n) for v in { } ) if False else
                                        sum(1<<z for z in {proj[v]-n for v in bits(b)}))
                keep=[]
                for b in sorted(L,key=lambda b:(b.bit_count(),b)):
                    if not any(k&b==k for k in keep):
                        keep.append(b)
                        sat.add_clause(guard+[j+1 for j in bits(b)])
            if count%8==0 and not sat.solve():return True,count,len(idx)
        return not sat.solve(),count,len(idx)

start=time.monotonic()
bad=set()
banned=set()
gone=set()
tried=set()
while time.monotonic()-start<258:
    for a in shapes:
        if a not in gone and any(not(flags[a,i]-bad) for i in range(4)):
            gone.add(a)
            banned.update(images(a))
            print("certified non-domination",a,"elapsed",round(time.monotonic()-start,1),flush=True)
    jobs=[]
    for a in shapes:
        if a in gone:continue
        for i in range(4):
            S=flags[a,i]-bad
            for k in S:
                if (k,frozenset(gone)) not in tried:
                    jobs.append((len(S),len(flags[a,i]),a,i,k))
    if not jobs:break
    _,_,a,i,k=min(jobs)
    tried.add((k,frozenset(gone)))
    z,c,t=replay(seed(*k),R0,banned)
    if z:bad.add(k)
    print("vacancy",a,i,"flag",k,"excluded" if z else "unresolved",c,"of",t,
          "elapsed",round(time.monotonic()-start,1),flush=True)
print("independent result: banned",sorted(gone),"individual exclusions",sorted(bad),
      "pending",{a:[sorted(flags[a,i]-bad) for i in range(4)] for a in shapes if a not in gone})
```
