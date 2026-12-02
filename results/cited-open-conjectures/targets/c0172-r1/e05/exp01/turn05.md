```python
from collections import Counter
from itertools import combinations
from functools import lru_cache
from time import monotonic
from pysat.solvers import Solver

def tri(a,b,c): return min((a,b,c),(b,c,a),(c,a,b))
def rotations(F):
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
        R=rotations(F); x=len(R)
        for v,r in enumerate(R):
            d=len(r)
            for t in range(1,(d-2)//2+1):
                for i in range(d if 2*t+2!=d else d//2):
                    q=[r[(i+j)%d] for j in range(t+2)]
                    H=(F-{tri(v,a,b) for a,b in zip(q,q[1:])})|{
                        tri(x,a,b) for a,b in zip(q,q[1:])}|{tri(v,q[0],x),tri(v,x,q[-1])}
                    T=rotations(H)
                    A=[(len(s),sorted(len(T[w]) for w in s)) for s in T]; m=min(A)
                    key=min(root(T,u) for u in range(len(T)) if A[u]==m)
                    ans.setdefault(key,H)
    return list(ans.values())

def norm(p):
    d={}
    return tuple(d.setdefault(c,len(d)) for c in p)
def var(v,c): return 1+4*v+c
def cnf(N):
    C=[]; z=4*len(N)+1
    for v,A in enumerate(N):
        C.append([var(v,c) for c in range(4)])
        C.extend([-var(v,a),-var(v,b)] for a,b in combinations(range(4),2))
        for B in combinations(range(4),5-min(3,len(A))):
            C.append([-(z+v)]+[var(u,c) for u in A for c in B])
    return C

start=monotonic()
L=[frozenset(f for i in range(4) for f in (tri(4,i,(i+1)%4),tri(5,(i+1)%4,i)))]
D=[]
for n,expect in enumerate((1,1,2,4,10,25,87,313,1257),6):
    if n>6: L=expand(L)
    assert len(L)==expect,(n,len(L))
    for F in L:
        R=rotations(F); roots=set()
        for v,r in enumerate(R):
            key=root(R,v)
            if key in roots: continue
            roots.add(key)
            order=r+[a for a in range(n) if a!=v and a not in r]
            N=tuple(tuple(sorted(order.index(b) for b in R[a] if b!=v)) for a in order)
            h=len(r)
            assert min(map(len,N))>=3 and all(set(N[j])&set(range(h))=={(j+1)%h,(j-1)%h} for j in range(h))
            D.append((h,N))
    print("order",n,"disks so far",len(D),"elapsed",round(monotonic()-start,1),flush=True)

# Look for a single complementary pair of path demands per path length:
# every port must admit BOTH roles in BOTH directions. If this succeeds,
# there is no need to store or cross-multiply the enormous full profile tables.
def reversebits(k,m): return int(f"{m:0{k}b}"[::-1],2)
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
            mr=reversebits(k,m)
            if p==r and min(mr,f^mr)<m: continue
            ts.append((p,m))
    def score(t):
        p,m=t
        return (p!=priority,sum(a==b for a,b in zip(p,p[2:])),p[0]==p[-1],
                sum(a==b for a,b in zip(p,p[1:])),abs(2*m.bit_count()-k),
                len(set(p)),p,m)
    return sorted(ts,key=score)

@lru_cache(maxsize=256)
def getcnf(d): return cnf(D[d][1])

class Oracle:
    def __init__(self,d,i,k):
        h,self.N=D[d]; self.p=tuple((i+j)%h for j in range(k))
        self.z=4*len(self.N)+1
        self.off=[u for u in range(len(self.N)) if u not in self.p]
        self.base=[self.z+u for u in self.off]
        self.s=Solver(name="g3",bootstrap_with=getcnf(d))
        self.good={}; self.bad={}
    def query(self,p,m):
        if any(m&g==m for g in self.good.get(p,())): return True
        if any(m&b==b for b in self.bad.get(p,())): return False
        A=[var(v,c) for v,c in zip(self.p,p)]
        A+=self.base+[self.z+v for j,v in enumerate(self.p) if m>>j&1]
        if self.s.solve(assumptions=A):
            model=self.s.get_model()
            col=[next(c for c in range(4) if model[var(v,c)-1]>0) for v in range(len(self.N))]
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
        p,m=t; k=len(p); f=(1<<k)-1; r=norm(p[::-1]); mr=reversebits(k,m)
        return (self.query(p,m) and self.query(p,f^m) and
                self.query(r,mr) and self.query(r,f^mr))

for k in range(3,8):
    ports=sorted(((d,i) for d,(h,N) in enumerate(D) if h>k for i in range(h)),
                 key=lambda di:(len(D[di[0]][1])-D[di[0]][0],D[di[0]][0],di))
    ts=candidates(k); tested=0; rejected_by=[]
    while ts:
        t=ts[0]
        for d,i in ports:
            q=Oracle(d,i,k); tested+=1
            if not q.check(t):
                ts=[s for s in ts if q.check(s)]
                rejected_by.append((d,i,len(ts)))
                q.s.delete()
                break
            q.s.delete()
        else: break
    print("k",k,"ports",len(ports),"port tests",tested,"rejection rounds",len(rejected_by),
          "universal (colors, role mask)",ts[0] if ts else None,
          "pairings certified by universal template",len(ports)*(len(ports)+1) if ts else 0,
          "elimination trace",rejected_by[:20],"elapsed",round(monotonic()-start,1),flush=True)
```
