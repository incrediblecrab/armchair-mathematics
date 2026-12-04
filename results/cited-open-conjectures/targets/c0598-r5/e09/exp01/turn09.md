```python
from itertools import combinations as cc, combinations_with_replacement as cr, permutations, product
from functools import reduce, lru_cache
from operator import and_
from collections import Counter
import time

def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x-=b

def graph(n,E):
    g=[0]*n
    for i,j in E:
        g[i]|=1<<j
        g[j]|=1<<i
    return tuple(g)

def add(g,m):
    return tuple(a|((m>>i&1)<<len(g)) for i,a in enumerate(g))+(m,)

def code(g,S):
    return sum((g[i]>>j&1)<<k for k,(i,j) in enumerate(cc(S,2)))

P=set()
B5=[set() for _ in range(1024)]
B4=[set() for _ in range(64)]
for p in permutations(range(6)):
    if p[0]<p[-1]:
        g=graph(6,zip(p,p[1:]))
        P.add(code(g,range(6)))
        B5[code(g,range(5))].add(g[5]&31)
        if g[4]&32:B4[code(g,range(4))].add((g[4]&15,g[5]&15))
assert len(P)==360

@lru_cache(None)
def planes(n):
    f=(1<<(1<<n))-1
    return [f//((1<<(1<<i))+1)<<(1<<i) for i in range(n)]

def groups(p,S,f):
    z=[f]
    for v in S:
        z=[a&~p[v] for a in z]+[a&p[v] for a in z]
    return z

@lru_cache(None)
def coords(n):
    C=list(cr(range(n),3))
    return C,{c:i for i,c in enumerate(C)}

class Model:
    def __init__(self,g):
        self.g=g
        n=self.n=len(g)
        p=planes(n)
        f=(1<<(1<<n))-1
        ok=p[0]|p[1]|p[2]|p[3]
        for S in cc(range(n),5):
            d=B5[code(g,S)]
            if d:
                z=groups(p,S,f)
                for i in d:ok&=~z[i]
        self.m=list(bits(ok))
        out=((1<<len(self.m))-1)<<n
        self.F=out|((1<<n)-1)
        con=[sum(1<<(n+j) for j,m in enumerate(self.m) if m>>v&1) for v in range(n)]
        nb=self.nb=[g[i]|1<<i|con[i] for i in range(n)]+[m|out for m in self.m]
        for S in cc(range(n),4):
            d=B4[code(g,S)]
            if not d:continue
            z=groups(con,S,out)
            cut=[0]*16
            for i,j in d:cut[i]|=z[j]
            for i,b in enumerate(cut):
                if b:
                    for j in bits(z[i]):nb[j]&=~b
        for j in range(n,len(nb)):nb[j]|=1<<j
        self.C,self.ix=coords(n)
        step=[tuple(bits(a|1<<i)) for i,a in enumerate(g)]
        self.mv=[tuple(sorted({self.ix[tuple(sorted(d))] for d in product(*(step[v] for v in c))})) for c in self.C]
        T=[self.F&~(nb[a]|nb[b]|nb[c]) for a,b,c in self.C]
        self.T=self.close(T)
    def close(self,T):
        while 0 not in T:
            ds={}
            for b in set(T):
                z=0
                for v in bits(b):
                    z|=self.nb[v]
                    if z==self.F:break
                ds[b]=z
            D=[ds[b] for b in T]
            U=[reduce(and_,map(D.__getitem__,ms),b) for b,ms in zip(T,self.mv)]
            if T==U:break
            T=U
        return T
    def obligations(self,T,R):
        targets={}
        named=(1<<self.n)-1
        for C,r in sorted(R):
            targets[C]=targets.get(C,0)|1<<r
            if not T[self.ix[C]]>>r&1:return None
        if 0 in T:return None
        L={}
        def put(j,b):
            C=self.C[j]
            if b&targets.get(C,0):return
            L[j,b]=(b.bit_count(),(b&named).bit_count(),C,b)
        for C,r in sorted(R):
            for j in self.mv[self.ix[C]]:put(j,T[j]&self.nb[r])
        for j,b in enumerate(T):put(j,b)
        return sorted(L.values())

def seed(s,h,t):
    A,B=tuple(range(s)),tuple(range(s,4))
    H=list(cc(A,2))+list(cc(B,2))
    E=list(cc((5,6,7),2))
    return graph(8,list(product(A,B))+[(i,4+i) for i in range(4)]+
                 [(4,i) for i in (5,6,7)]+[H[i] for i in bits(h)]+[E[i] for i in bits(t)])

R0=frozenset((tuple(j for j in range(4) if j!=i),4+i) for i in range(4))
prior=[(1,0,3),(1,0,7),(2,0,3),(2,0,7),(1,3,3),(1,3,5),(2,2,4),
       (2,0,5),(1,3,0),(2,2,0),(1,7,0),(1,3,7),(1,7,3),(2,2,7),
       (2,2,3),(1,7,7)]
# Check both shores even when the previous calculation used different labels.
def rooted_iso(g):
    return min(code(g,list(p)+[4+i for i in p])
               for p in permutations(range(4)) if p[0]==0)

def investigate(g,seconds):
    deadline=time.monotonic()+seconds
    stats=Counter()
    rootcode=rooted_iso(g)
    @lru_cache(120)
    def bag(G):
        stats["models"]+=1
        return Model(G)
    # Learned no-goods contain only positively required winning states.
    # Supersets of a refuted set on the same induced named graph are refuted.
    nogood={}
    def remember(G,R):
        l=nogood.setdefault(G,[])
        if not any(a<=R for a in l):
            l[:]=[a for a in l if not R<a]
            l.append(R)
    def known(G,R):
        return any(a<=R for a in nogood.get(G,()))
    def check(G,R,depth):
        if known(G,R):return True
        if time.monotonic()>=deadline:return False
        A=bag(G)
        req=R
        T=A.T[:]
        obs=A.obligations(T,req)
        if obs is None:
            if 0 in T:remember(G,frozenset())
            else:
                for C,r in req:
                    if not T[A.ix[C]]>>r&1:remember(G,frozenset({(C,r)}))
            return True
        if depth==0:return False
        tried=set()
        # If branch (C,r) fails, delete that state in the parent and propagate
        # through all other moves, not just the obligation which requested it.
        for sweep in range(18):
            if time.monotonic()>=deadline:return False
            obs=A.obligations(T,req)
            if obs is None:
                remember(G,R)
                return True
            if not obs:
                exact=A.close([b&((1<<A.n)-1) for b in A.T])
                if 0 not in exact:
                    assert not any(code(G,S) in P for S in cc(range(len(G)),6))
                    print("EXACT FINITE COUNTEREXAMPLE",G,"T sizes",
                          Counter(b.bit_count() for b in exact),flush=True)
                    raise SystemExit
                return False
            changed=False
            batch=[]
            # Multiple narrow obligations supply alternative forced moves.
            for width,oldcount,C,b in obs:
                todo=[v for v in bits(b) if (C,v) not in tried]
                if not todo:continue
                batch.append((width,len(todo),oldcount,C,todo))
                if len(batch)>=10:break
            if not batch:return False
            for width,_,_,C,todo in batch:
                if width>max(12,obs[0][0]+2):break
                for v in todo:
                    if time.monotonic()>=deadline:return False
                    tried.add((C,v))
                    new=v>=A.n
                    H=add(G,A.m[v-A.n]) if new else G
                    r=A.n if new else v
                    S=req|{(C,r)}
                    if known(H,S) or check(H,S,0):
                        T[A.ix[C]]&=~(1<<v)
                        stats["immediate cuts"]+=1
                        changed=True
                if changed:break
            if changed:
                T=A.close(T)
                continue
            # Recurse on a complete obligation. A cutoff returns only unknown.
            if depth>1:
                width,_,C,b=obs[0]
                for v in bits(b):
                    if time.monotonic()>=deadline:return False
                    new=v>=A.n
                    H=add(G,A.m[v-A.n]) if new else G
                    S=req|{(C,A.n if new else v)}
                    if check(H,S,depth-1):
                        T[A.ix[C]]&=~(1<<v)
                        changed=True
                        stats["recursive cuts"]+=1
                if changed:
                    T=A.close(T)
                    continue
            if not changed and all((C,v) in tried for _,_,C,b in obs[:10] for v in bits(b)):
                return False
        return False

    passed=[]
    for depth in (1,2,3,4,5):
        if time.monotonic()>=deadline:break
        if check(g,R0,depth):
            return "excluded",depth,dict(stats)
        passed.append(depth)
    return "unresolved",passed,dict(stats)

start=time.monotonic()
seen=set()
for label in prior:
    g=seed(*label)
    canon=rooted_iso(g)
    if canon in seen:continue
    seen.add(canon)
    ans=investigate(g,15)
    print(label,ans,"elapsed",round(time.monotonic()-start,1),flush=True)
```
