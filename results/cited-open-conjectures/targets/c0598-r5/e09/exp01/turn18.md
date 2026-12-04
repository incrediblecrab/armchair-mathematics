```python
from itertools import combinations as cc, combinations_with_replacement as cr, permutations, product
from functools import lru_cache, reduce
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
    for v,w in E:
        g[v]|=1<<w
        g[w]|=1<<v
    return tuple(g)
def add(g,m):
    return tuple(a|((m>>i&1)<<len(g)) for i,a in enumerate(g))+(m,)
def code(g,S):
    return sum((g[i]>>j&1)<<k for k,(i,j) in enumerate(cc(S,2)))
E=list(cc(range(4),2))
def seed(a,b):
    return graph(8,[E[i] for i in bits(a)]+[(4+E[i][0],4+E[i][1]) for i in bits(b)]
                 +[(i,4+i) for i in range(4)])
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
@lru_cache(None)
def images(m):
    h=graph(4,[E[j] for j in bits(m)])
    return tuple(code(h,p) for p in permutations(range(4)))
@lru_cache(None)
def canon(a,b):return min(zip(images(a),images(b)))
shapes=(7,15,30,31,63)
flags={}
for a in shapes:
    for i in range(4):
        inc=sum(1<<j for j,e in enumerate(E) if i in e)
        flags[a,i]={canon(a,b) for b in range(64) if b&inc==inc
                    and all(code(seed(a,b),S) not in P for S in cc(range(8),6))}
vac=[tuple(j for j in range(4) if j!=i) for i in range(4)]
R0=frozenset((vac[i],4+i) for i in range(4))
@lru_cache(None)
def planes(n):
    f=(1<<(1<<n))-1
    return [f//((1<<(1<<i))+1)<<(1<<i) for i in range(n)]
def groups(p,S,f):
    z=[f]
    for v in S:z=[b&~p[v] for b in z]+[b&p[v] for b in z]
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
                for b in d:ok&=~z[b]
        self.m=list(bits(ok))
        out=((1<<len(self.m))-1)<<n
        self.F=out|((1<<n)-1)
        con=[sum(1<<(n+j) for j,m in enumerate(self.m) if m>>v&1) for v in range(n)]
        nb=self.nb=[a|1<<i|con[i] for i,a in enumerate(g)]+[b|out for b in self.m]
        for S in cc(range(n),4):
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
        self.mv=[tuple(sorted({self.ix[tuple(sorted(d))] for d in product(*(step[v] for v in c))})) for c in self.C]
        self.T=self.close([self.F&~(nb[a]|nb[b]|nb[c]) for a,b,c in self.C],())
    def close(self,T,rr):
        while 0 not in T and all(T[i]>>r&1 for i,r in rr):
            cache={}
            for b in set(T):
                z=0
                for v in bits(b):
                    z|=self.nb[v]
                    if z==self.F:break
                cache[b]=z
            D=[cache[b] for b in T]
            U=[reduce(and_,map(D.__getitem__,ms),b) for b,ms in zip(T,self.mv)]
            if T==U:return T
            T=U
        return None
    def static(self):
        obs={}
        for d in (3,4):
            for S in cc(range(self.n),d):
                if d==4 and code(self.g,S) not in banned:continue
                b=self.F
                for v in S:b&=~self.nb[v]
                if not b&((1<<self.n)-1):obs.setdefault(b,S)
        return obs
@lru_cache(120)
def bag(g):return Model(g)
def forbidden(g,R):
    h=code(g,range(4))
    cells=[[r for C,r in R if C==v] for v in vac]
    for vs in product(*cells):
        t=code(g,vs)
        if canon(h,t) in bad:return True
    return False
def obligations(A,R,T,allow):
    need={}
    for c,r in R:
        i=A.ix[c]
        if not T[i]>>r&1:return None
        need[i]=need.get(i,0)|1<<r
    obs=set()
    for b,S in A.static().items():
        b&=allow
        obs.add((b.bit_count(),0,S,b))
    def put(j,b):
        if not b&need.get(j,0):obs.add((b.bit_count(),1,A.C[j],b))
    for c,r in R:
        for j in A.mv[A.ix[c]]:put(j,T[j]&A.nb[r])
    for j,b in enumerate(T):put(j,b)
    return sorted(obs)

def sieve(M,R):
    n=M.n
    T=M.T
    idx={m:n+j for j,m in enumerate(M.m)}
    alive=M.F
    kids={}
    req=[(M.ix[c],r) for c,r in R]
    for j,m in enumerate(M.m,n):
        A=Model(add(M.g,m))
        rr=[(A.ix[c],r) for c,r in R]
        st=tuple(A.static())
        if A.T is None or any(not A.T[i]>>r&1 for i,r in rr) or 0 in st:
            alive&=~(1<<j)
            continue
        fib=[1<<i if i<n else 0 for i in range(n+len(M.m))]
        fib[j]=1<<n
        for v,b in enumerate(A.m,n+1):fib[idx[b&((1<<n)-1)]]|=1<<v
        kids[j]=A,rr,st,fib,A.T
    I=[coords(n+1)[1][c] for c in M.C]
    def lift(x,fib):
        z=0
        for v in bits(x):z|=fib[v]
        return z
    for t in range(24):
        U=[b&alive for b in T]
        for j,(A,rr,st,fib,W) in kids.items():
            for i,k in enumerate(I):
                if not W[k]>>n&1:U[i]&=~(1<<j)
        T=M.close(U,req)
        if T is None or any(not b&alive for b in M.static()):
            return None,alive,t+1
        changed=False
        for j,(A,rr,st,fib,W) in list(kids.items()):
            X=lift(alive,fib)
            V=None
            if all(b&X for b in st):
                V=[b&X for b in W]
                cache={}
                for i,k in enumerate(I):
                    if T[i] not in cache:cache[T[i]]=lift(T[i],fib)
                    V[k]&=cache[T[i]]
                V=A.close(V,rr)
            if V is None:
                del kids[j]
                alive&=~(1<<j)
                changed=True
            elif V!=W:
                kids[j]=(A,rr,st,fib,V)
                changed=True
        if not changed:break
    return T,alive,t+1

def search(k,secs,usesieve):
    g=seed(*k)
    M=bag(g)
    if M.T is None:return "opening",0
    if usesieve:
        T,alive,rounds=sieve(M,R0)
        if T is None:return "lift",rounds
    else:T,alive=M.T,M.F
    stop=time.monotonic()+secs
    proved={}
    def dfs(G,R,d,fan):
        if time.monotonic()>stop:return False
        if any(s<=R for s in proved.get(G,())):return True
        def win():
            proved.setdefault(G,[]).append(R)
            return True
        if forbidden(G,R):return win()
        A=bag(G)
        W,allow=(T,alive) if G==g else (A.T,A.F)
        if W is None:return win()
        obs=obligations(A,R,W,allow)
        if obs is None or obs and not obs[0][0]:return win()
        if not d:return False
        pref=obs[:fan]
        for kind in (0,1):
            o=next((x for x in obs if x[1]==kind),None)
            if o is not None and o not in pref:pref=pref+[o]
        for w,kind,S,b in pref:
            if time.monotonic()>stop:return False
            if w>12:continue
            def descend(v):
                H=G if v<A.n else add(G,A.m[v-A.n])
                return dfs(H,R|{(S,min(v,A.n))} if kind else R,d-1,2)
            if all(descend(v) for v in bits(b)):return win()
        return False
    for d in range(1,7):
        if dfs(g,R0,d,10):return ("lift+tree" if usesieve else "tree"),d
        if time.monotonic()>stop:break
    return None

start=time.monotonic()
bad=set()
banned=set()
gone=set()
tried=set()
while time.monotonic()-start<246:
    for a in shapes:
        if a not in gone:
            i=next((j for j in range(4) if not flags[a,j]-bad),None)
            if i is not None:
                gone.add(a)
                banned.update(images(a))
                print("SHAPE EXCLUDED",a,"vacancy",i,"flags",sorted(flags[a,i]),flush=True)
    jobs=[]
    for a in shapes:
        if a in gone:continue
        for i in range(4):
            S=flags[a,i]-bad
            for k in S:
                for mode in (False,True):
                    if (k,frozenset(gone),mode) not in tried:
                        jobs.append((len(S),len(flags[a,i]),mode,a,i,k))
    if not jobs:break
    _,_,mode,a,i,k=min(jobs)
    tried.add((k,frozenset(gone),mode))
    z=search(k,3.8 if mode else 2.0,mode)
    if z:bad.add(k)
    print("test",k,"sieve",mode,"result",z,"sec",round(time.monotonic()-start,1),flush=True)
print("independent; NO input exclusions, NO dominating-C6 input",
      "gone",sorted(gone),"proved",sorted(bad),
      "missing",{a:[sorted(flags[a,i]-bad) for i in range(4)] for a in shapes if a not in gone})
```
