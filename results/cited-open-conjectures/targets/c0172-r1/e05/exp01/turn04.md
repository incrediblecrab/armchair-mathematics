```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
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
def patterns(k):
    P=[(0,)]
    for i in range(1,k):
        P=[p+(a,) for p in P for a in range(min(4,max(p)+2)) if a not in p[-2:]]
    return sorted((p for p in P if norm(p[::-1])==p),
                  key=lambda p:(p[0]==p[-1],len(set(p)),p))
P={k:patterns(k) for k in range(3,8)}
print("Testing path patterns",P,flush=True)
def var(v,c): return 1+4*v+c
def cnf(N):
    C=[]; z=4*len(N)+1
    for v,A in enumerate(N):
        C.append([var(v,c) for c in range(4)])
        C.extend([-var(v,a),-var(v,b)] for a,b in combinations(range(4),2))
        d=min(3,len(A))
        for B in combinations(range(4),5-d):
            C.append([-(z+v)]+[var(u,c) for u in A for c in B])
    return C,z
D={}; U={}
for k in P:
    f=(1<<k)-1
    D[k]=[sum(1<<j for j in range(f+1) if j&m==j) for m in range(f+1)]
    U[k]=[sum(1<<j for j in range(f+1) if j&m==m) for m in range(f+1)]

def projected(s,N,z,p,pat):
    # Bit m of good: a genuine row meeting all demands in the subset m
    # (as well as all off-path demands). Use SAT cores only to skip supersets.
    k=len(p); f=(1<<k)-1
    base=[var(v,c) for v,c in zip(p,pat)]+[z+v for v in range(len(N)) if v not in p]
    good=bad=0; allsets=D[k][f]
    while unknown:=allsets & ~(good|bad):
        m=unknown.bit_length()-1
        if s.solve(assumptions=base+[z+v for i,v in enumerate(p) if m>>i&1]):
            model=s.get_model()
            col=[next(c for c in range(4) if model[var(v,c)-1]>0) for v in range(len(N))]
            assert tuple(col[v] for v in p)==pat
            seen=[{col[u] for u in A} for A in N]
            ok=[len(S)>=min(3,len(A)) for S,A in zip(seen,N)]
            assert all(ok[v] for v in range(len(N)) if v not in p)
            actual=sum(1<<i for i,v in enumerate(p) if ok[v])
            assert actual&m==m
            good|=D[k][actual]
        else:
            core=set(s.get_core() or [])
            c=sum(1<<i for i,v in enumerate(p) if z+v in core)
            assert c&m==c
            bad|=U[k][c]
    assert not good&bad
    return good

@lru_cache(None)
def dual(k,g,rev):
    f=(1<<k)-1
    return sum(1<<(f^(int(f"{m:0{k}b}"[::-1],2) if rev else m))
               for m in range(f+1) if g>>m&1)

start=monotonic()
L=[frozenset(f for i in range(4) for f in (tri(4,i,(i+1)%4),tri(5,(i+1)%4,i)))]
H=defaultdict(Counter); EX={}; nd=0
for n,expect in enumerate((1,1,2,4,10,25,87,313),6):
    if n>6: L=expand(L)
    assert len(L)==expect
    for F in L:
        R=rotations(F); roots=set()
        for v,r in enumerate(R):
            key=root(R,v)
            if key in roots: continue
            roots.add(key); nd+=1; h=len(r)
            order=r+[a for a in range(n) if a!=v and a not in r]
            N=[{order.index(b) for b in R[a] if b!=v} for a in order]
            assert min(map(len,N))>=3
            clauses,z=cnf(N)
            with Solver(name='g3',bootstrap_with=clauses) as s:
                for k in range(3,min(7,h-1)+1):
                    for i in range(h):
                        p=tuple((i+j)%h for j in range(k))
                        assert all(p[b] not in N[p[a]] for a in range(k) for b in range(a+2,k))
                        sig=tuple(projected(s,N,z,p,pat) for pat in P[k])
                        H[k][sig]+=1
                        if (k,sig) not in EX:
                            EX[k,sig]=(h,tuple(sorted(tuple(sorted(order.index(u) for u in f))
                                                        for f in F if v not in f)),p)
    print(n,"cumulative disks",nd,"seconds",round(monotonic()-start,1),flush=True)

for k,Hk in H.items():
    T=list(Hk); total=sum(Hk.values()); t=len(P[k])
    unresolved=[0,0]; first=None
    single=[[0]*t for _ in range(2)]
    for rev in (0,1):
        for j,b in enumerate(T):
            ds=[dual(k,g,rev) for g in b]
            for i in range(j+1):
                a=T[i]
                mult=Hk[a]*Hk[b] if i!=j else Hk[a]*(Hk[a]+1)//2
                hits=[bool(x&y) for x,y in zip(a,ds)]
                if not any(hits):
                    unresolved[rev]+=mult
                    if first is None: first=(rev,EX[k,a],EX[k,b])
                for l,hit in enumerate(hits):
                    if not hit: single[rev][l]+=mult
    print("path",k,"ports",total,"distinct projected tables",len(T),
          "oriented pairings",total*(total+1),"remaining by orientation",unresolved,
          "single-pattern unresolved (both orientations)",list(map(sum,zip(*single))),flush=True)
    if first: print("first requiring further test, NOT a counterexample:",first,flush=True)
```
