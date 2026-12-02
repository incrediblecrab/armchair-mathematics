```python
from collections import Counter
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

def X(v,c): return 1+4*v+c
def cnf(N):
    C=[]; z=4*len(N)+1
    for v,A in enumerate(N):
        C.append([X(v,c) for c in range(4)])
        C.extend([-X(v,a),-X(v,b)] for a,b in combinations(range(4),2))
        for a,b in combinations(range(4),2):
            C.append([-(z+v)]+[X(u,c) for u in A for c in (a,b)])
    return C
FULL=(1<<128)-1
down=[sum(1<<j for j in range(128) if j&m==j) for m in range(128)]
up=[sum(1<<j for j in range(128) if j&m==m) for m in range(128)]
def profile(s,N,path,pat,off):
    z=4*len(N)+1; base=[X(v,c) for v,c in zip(path,pat)]+[z+u for u in off]
    good=bad=0
    while unknown:=FULL&~(good|bad):
        m=unknown.bit_length()-1
        if s.solve(assumptions=base+[z+v for i,v in enumerate(path) if m>>i&1]):
            model=s.get_model()
            col=[next(c for c in range(4) if model[X(v,c)-1]>0) for v in range(len(N))]
            assert tuple(col[v] for v in path)==pat
            masks=[sum(1<<c for c in {col[u] for u in A}) for A in N]
            assert all(masks[v].bit_count()>=min(3,len(N[v])) for v in off)
            actual=sum(1<<i for i,v in enumerate(path) if masks[v].bit_count()>=3)
            assert m&actual==m
            good|=down[actual]
        else:
            core=set(s.get_core() or [])
            c=sum(1<<i for i,v in enumerate(path) if z+v in core)
            assert c&m==c
            bad|=up[c]
    assert not good&bad
    return good

reverse=[int(f"{m:07b}"[::-1],2) for m in range(128)]
@lru_cache(None)
def reflected(g): return sum(1<<reverse[m] for m in range(128) if g>>m&1)
@lru_cache(None)
def maximal(g): return tuple(m for m in range(128) if g>>m&1 and not g&(up[m]^(1<<m)))
pats=((0,1,2,3,0,1,2),(0,0,1,2,0,1,1))
def norm(x):
    d={}
    return tuple(d.setdefault(c,len(d)) for c in x)
assert all(norm(p[::-1])==p for p in pats)

def compare(H,examples):
    keys=list(H); w=[H[key] for key in keys]; K=len(keys); ALL=(1<<K)-1
    print("port signatures",K,"ports",sum(w),"oriented pairings",sum(w)*(sum(w)+1),flush=True)
    for rev in (False,True):
        bad=[0,0,0]; first=None
        shelves=[]
        for a in range(2):
            right=[reflected(t[a]) if rev else t[a] for t in keys]
            inverted=[sum(1<<j for j,g in enumerate(right) if g>>(127^m)&1) for m in range(128)]
            table={}
            for t in keys:
                if t[a] not in table:
                    bits=0
                    for m in maximal(t[a]): bits|=inverted[m]
                    table[t[a]]=bits
            shelves.append(table)
        # Exact weighted counts without iterating position pairs.
        def weight(i,mask):
            s=0
            while mask:
                b=mask&-mask; j=b.bit_length()-1; mask-=b
                s+=w[i]*w[j] if j!=i else w[i]*(w[i]+1)//2
            return s
        for i,t in enumerate(keys):
            suffix=ALL^((1<<i)-1)
            a=suffix&~shelves[0][t[0]]; b=suffix&~shelves[1][t[1]]
            bad[0]+=weight(i,a)
            # For speed only count failures of the first pattern and of their union.
            both=a&b; bad[2]+=weight(i,both)
            if both and first is None: first=(examples[t],examples[keys[(both&-both).bit_length()-1]])
        print("reverse",rev,"unresolved with first pattern",bad[0],
              "unresolved with both patterns",bad[2],"first unresolved (not a counterexample)",first,flush=True)

start=monotonic()
L=[frozenset(f for i in range(4) for f in (tri(4,i,(i+1)%4),tri(5,(i+1)%4,i)))]
D=Counter(); H=Counter(); E={}
for n,expect in enumerate((1,1,2,4,10,25,87,313,1357,6244,30926),6):
    if n>6: L=expand(L)
    assert len(L)==expect,(n,len(L))
    for F in L:
        R=rotations(F); classes={}
        # Only vertices with identical local invariants can be equivalent.
        for v,r in enumerate(R):
            marker=(len(r),tuple(sorted(len(R[w]) for w in r)))
            classes.setdefault(marker,[]).append(v)
        reps=[]
        for vs in classes.values():
            if len(vs)==1: reps.extend(vs); continue
            seen=set()
            for v in vs:
                key=root(R,v)
                if key not in seen: seen.add(key); reps.append(v)
        for v in reps:
            r=R[v]; h=len(r); D[n,h]+=1
            if h<8: continue
            order=r+[a for a in range(n) if a!=v and a not in r]
            inv={u:i for i,u in enumerate(order)}
            N=[tuple(inv[b] for b in R[a] if b!=v) for a in order]
            assert min(map(len,N))>=3 and all(set(N[j])&set(range(h))=={(j+1)%h,(j-1)%h} for j in range(h))
            with Solver(name='g3',bootstrap_with=cnf(N)) as s:
                for i in range(h):
                    path=tuple((i+j)%h for j in range(7)); off=[u for u in range(n-1) if u not in path]
                    t=tuple(profile(s,N,path,p,off) for p in pats)
                    H[t]+=1
                    if t not in E:
                        E[t]=(tuple(sorted(tuple(sorted(inv[u] for u in f)) for f in F if v not in f)),path)
    print("order",n,"total disks",sum(D.values()),"7-ports",sum(H.values()),
          "tables",len(H),"elapsed",round(monotonic()-start,1),flush=True)
    if n in (15,16): compare(H,E)
print("parent spheres",sum((1,1,2,4,10,25,87,313,1357,6244,30926)),
      "corpus disks and face-mask fingerprint",sum(D.values()),sum(c*(1<<(2*n-4-h)) for (n,h),c in D.items()),
      "all port counts",{k:sum(h*c for (n,h),c in D.items() if h>k) for k in range(3,8)},flush=True)
```
