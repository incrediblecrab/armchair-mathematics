```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from time import monotonic
from pysat.solvers import Solver

def tri(a,b,c): return min((a,b,c),(b,c,a),(c,a,b))
def rot(F):
    S=[{} for _ in range(1+max(map(max,F)))]
    for a,b,c in F: S[a][b]=c; S[b][c]=a; S[c][a]=b
    R=[]
    for s in S:
        a=min(s); r=[a]
        while s[r[-1]]!=a: r.append(s[r[-1]])
        assert len(r)==len(s)
        R.append(r)
    return R
def root(R,v):
    def code(w,e):
        V=[v]; P=[w]; I={v:0}; out=bytearray()
        for i,u in enumerate(V):
            r=R[u]; j=r.index(P[i]); out.append(len(r))
            for l in range(len(r)):
                b=r[(j+e*l)%len(r)]
                if b not in I: I[b]=len(V); V.append(b); P.append(u)
                out.append(I[b])
        return bytes(out)
    d=min(len(R[w]) for w in R[v])
    return min(code(w,e) for w in R[v] if len(R[w])==d for e in (1,-1))
def expand(L):
    ans={}
    for F in L:
        R=rot(F); x=len(R)
        for v,r in enumerate(R):
            d=len(r)
            for t in range(1,(d-2)//2+1):
                for i in range(d if 2*t+2!=d else d//2):
                    q=[r[(i+j)%d] for j in range(t+2)]
                    H=(F-{tri(v,a,b) for a,b in zip(q,q[1:])})|{
                        tri(x,a,b) for a,b in zip(q,q[1:])}|{tri(v,q[0],x),tri(v,x,q[-1])}
                    T=rot(H); A=[(len(s),sorted(len(T[w]) for w in s)) for s in T]; m=min(A)
                    key=min(root(T,u) for u in range(len(T)) if A[u]==m)
                    ans.setdefault(key,H)
    return list(ans.values())
def disks(L):
    for F in L:
        R=rot(F); seen=set()
        for v,r in enumerate(R):
            key=root(R,v)
            if key in seen: continue
            seen.add(key); h=len(r)
            order=r+[a for a in range(len(R)) if a!=v and a not in r]
            N=tuple(tuple(order.index(b) for b in R[a] if b!=v) for a in order)
            assert all(len(A)>=3 for A in N)
            assert all(set(N[j])&set(range(h))=={(j+1)%h,(j-1)%h} for j in range(h))
            yield h,N

def norm(p):
    d={}
    return tuple(d.setdefault(c,len(d)) for c in p)
def rb(k,m): return int(f"{m:0{k}b}"[::-1],2)
def candidates(k):
    ps=[(0,)]
    for _ in range(1,k):
        ps=[p+(a,) for p in ps for a in range(min(4,max(p)+2))]
    f=(1<<k)-1
    priority={3:(0,1,2),4:(0,1,2,3),5:(0,1,2,0,1),6:(0,1,2,0,1,2),7:(0,1,2,3,0,1,2)}[k]
    ts=[]
    for p in ps:
        r=norm(p[::-1])
        if r<p: continue
        for m in range(1<<(k-1)):
            mr=rb(k,m)
            if p==r and min(mr,f^mr)<m: continue
            ts.append((p,m))
    def score(t):
        p,m=t
        return (p!=priority,sum(a==b for a,b in zip(p,p[2:])),p[0]==p[-1],
                sum(a==b for a,b in zip(p,p[1:])),abs(2*m.bit_count()-k),len(set(p)),p,m)
    return sorted(ts,key=score)

def X(v,c): return 1+4*v+c
@lru_cache(maxsize=256)
def cnf(N):
    C=[]; z=4*len(N)+1
    for v,A in enumerate(N):
        C.append([X(v,c) for c in range(4)])
        C.extend([-X(v,a),-X(v,b)] for a,b in combinations(range(4),2))
        for B in combinations(range(4),2):
            C.append([-(z+v)]+[X(u,c) for u in A for c in B])
    return C
class Port:
    def __init__(self,N,p,s):
        self.N=N; self.p=p; self.s=s; self.z=4*len(N)+1
        self.off=[u for u in range(len(N)) if u not in p]
        self.base=[self.z+u for u in self.off]; self.good={}; self.bad={}
    def query(self,p,m):
        if any(m&g==m for g in self.good.get(p,())): return True
        if any(m&b==b for b in self.bad.get(p,())): return False
        A=[X(v,c) for v,c in zip(self.p,p)]
        A+=self.base+[self.z+v for j,v in enumerate(self.p) if m>>j&1]
        if self.s.solve(assumptions=A):
            model=self.s.get_model()
            col=[next(c for c in range(4) if model[X(v,c)-1]>0) for v in range(len(self.N))]
            assert tuple(col[v] for v in self.p)==p
            sets=[{col[u] for u in adj} for adj in self.N]
            ok=[len(S)>=min(3,len(adj)) for S,adj in zip(sets,self.N)]
            assert all(ok[v] for v in self.off)
            g=sum(1<<j for j,v in enumerate(self.p) if ok[v]); assert m&g==m
            self.good.setdefault(p,[]).append(g)
            return True
        core=set(self.s.get_core() or [])
        b=sum(1<<j for j,v in enumerate(self.p) if self.z+v in core)
        assert m&b==b
        self.bad.setdefault(p,[]).append(b)
        return False
    def check(self,t):
        p,m=t; k=len(p); f=(1<<k)-1; r=norm(p[::-1]); mr=rb(k,m)
        return (self.query(p,m) and self.query(p,f^m) and
                self.query(r,mr) and self.query(r,f^mr))

start=monotonic()
L=[frozenset(f for i in range(4) for f in (tri(4,i,(i+1)%4),tri(5,(i+1)%4,i)))]
D=[]
for n,expect in enumerate((1,1,2,4,10,25,87,313,1357),6):
    if n>6: L=expand(L)
    assert len(L)==expect,(n,len(L))
    D.extend(disks(L))
    print("order",n,"total disks",len(D),"elapsed",round(monotonic()-start,1),flush=True)

for k in (7,6,5,4,3):
    ds=sorted((d for d,(h,N) in enumerate(D) if h>k),
              key=lambda d:(len(D[d][1])-D[d][0],D[d][0],d))
    ts=candidates(k); tested=0; reject=[]
    while ts:
        t=ts[0]; failed=False
        for d in ds:
            h,N=D[d]
            with Solver(name='g3',bootstrap_with=cnf(N)) as s:
                for i in range(h):
                    q=Port(N,tuple((i+j)%h for j in range(k)),s); tested+=1
                    if not q.check(t):
                        ts=[u for u in ts if q.check(u)]
                        reject.append((len(N),h,i,len(ts))); failed=True; break
            if failed: break
        if not failed: break
    ports=sum(D[d][0] for d in ds)
    print("k",k,"ports",ports,"examined",tested,"rejections",reject,
          "universal template",ts[0] if ts else None,"pairings certified by template",
          ports*(ports+1) if ts else 0,"elapsed",round(monotonic()-start,1),flush=True)
```
