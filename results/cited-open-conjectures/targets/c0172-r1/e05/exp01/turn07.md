```python
from collections import Counter
from itertools import combinations
from functools import lru_cache
from time import monotonic
import numpy as np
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
            h=len(r)
            if h<8: continue
            key=root(R,v)
            if key in seen: continue
            seen.add(key)
            order=r+[a for a in range(len(R)) if a!=v and a not in r]
            N=tuple(tuple(order.index(b) for b in R[a] if b!=v) for a in order)
            faces=tuple(sorted(tuple(sorted(order.index(u) for u in f)) for f in F if v not in f))
            assert all(len(A)>=3 for A in N)
            assert all(set(N[j])&set(range(h))=={(j+1)%h,(j-1)%h} for j in range(h))
            yield h,N,faces
def norm(p):
    d={}
    return tuple(d.setdefault(c,len(d)) for c in p)
def X(v,c): return 1+4*v+c
def cnf(N):
    C=[]; z=4*len(N)+1
    for v,A in enumerate(N):
        C.append([X(v,c) for c in range(4)])
        C.extend([-X(v,a),-X(v,b)] for a,b in combinations(range(4),2))
        for B in combinations(range(4),2):
            C.append([-(z+v)]+[X(u,c) for u in A for c in B])
    return C
down=[sum(1<<j for j in range(128) if j&m==j) for m in range(128)]
up=[sum(1<<j for j in range(128) if j&m==m) for m in range(128)]
def profile(s,N,path,pat):
    z=4*len(N)+1
    off=[u for u in range(len(N)) if u not in path]
    base=[X(v,c) for v,c in zip(path,pat)]+[z+u for u in off]
    good=bad=0
    while unknown:=down[-1]&~(good|bad):
        m=unknown.bit_length()-1
        if s.solve(assumptions=base+[z+v for i,v in enumerate(path) if m>>i&1]):
            model=s.get_model()
            col=[next(c for c in range(4) if model[X(v,c)-1]>0) for v in range(len(N))]
            assert tuple(col[v] for v in path)==pat
            ok=[len({col[u] for u in A})>=min(3,len(A)) for A in N]
            assert all(ok[v] for v in off)
            g=sum(1<<i for i,v in enumerate(path) if ok[v])
            assert g&m==m
            good|=down[g]
        else:
            core=set(s.get_core() or [])
            c=sum(1<<i for i,v in enumerate(path) if z+v in core)
            assert c&m==c
            bad|=up[c]
    assert not good&bad
    return good

def rev(m): return int(f"{m:07b}"[::-1],2)
@lru_cache(None)
def reflected(g): return sum(1<<rev(m) for m in range(128) if g>>m&1)
@lru_cache(None)
def maximal(g):
    return [m for m in range(128) if g>>m&1 and not g&(up[m]^(1<<m))]
def bits(vals):
    return int.from_bytes(np.packbits(np.asarray(vals,dtype=np.uint8),bitorder="little").tobytes(),"little")

start=monotonic()
L=[frozenset(f for i in range(4) for f in (tri(4,i,(i+1)%4),tri(5,(i+1)%4,i)))]
D=[]
for n,expect in enumerate((1,1,2,4,10,25,87,313,1357),6):
    if n>6: L=expand(L)
    assert len(L)==expect
    D.extend(disks(L))
ports=[(d,i) for d,(h,N,F) in enumerate(D) for i in range(h)]
q=len(ports)
assert q==8739
todo=[[(1<<q)-(1<<j) for j in range(q)] for _ in (0,1)]
P=[(0,)]
for _ in range(6):
    P=[p+(a,) for p in P for a in range(min(4,max(p)+2))]
P=[p for p in P if p<=norm(p[::-1])]
first=["0123012","0012011","0112001","0120122","0120120","0120310","0123120"]
P.sort(key=lambda p:(first.index(''.join(map(str,p))) if ''.join(map(str,p)) in first else 99,
                     sum(a==b for a,b in zip(p,p[2:])),p[0]==p[-1],
                     len(set(p)),sum(a==b for a,b in zip(p,p[1:])),p))
for pi,p in enumerate(P):
    r=norm(p[::-1]); G=[[],[]]
    for h,N,F in D:
        with Solver(name='g3',bootstrap_with=cnf(N)) as s:
            for i in range(h):
                path=tuple((i+j)%h for j in range(7))
                g=profile(s,N,path,p)
                G[0].append(g)
                G[1].append(reflected(g if p==r else profile(s,N,path,r)))
    for a in range(2):
        right=G[a]
        inverted=[bits([(g>>(127^m))&1 for g in right]) for m in range(128)]
        cover={}
        for i,g in enumerate(G[0]):
            if not todo[a][i]: continue
            if g not in cover:
                b=0
                for m in maximal(g): b|=inverted[m]
                cover[g]=b
            todo[a][i]&=~cover[g]
    remaining=[sum(b.bit_count() for b in t) for t in todo]
    print("pattern",p,"remaining by orientation",remaining,"elapsed",round(monotonic()-start,1),flush=True)
    if not sum(remaining) or pi>=15 or monotonic()-start>175: break

def glue(i,j,a):
    d,u=ports[i]; e,v=ports[j]
    h,N,F=D[d]; h2,M,H=D[e]
    P=tuple((u+l)%h for l in range(7))
    Q=tuple((v+l)%h2 for l in range(7))[::(-1 if a else 1)]
    ids=dict(zip(Q,P))
    for w in range(len(M)):
        if w not in ids: ids[w]=len(N)+len(ids)-7
    A=[set() for _ in range(len(N)+len(M)-7)]
    for w,B in enumerate(N): A[w].update(B)
    for w,B in enumerate(M): A[ids[w]].update(ids[t] for t in B)
    assert all(len(A[w])==len(N[w])+len(M[t])-(1 if l in (0,6) else 2)
               for l,(w,t) in enumerate(zip(P,Q)))
    z=4*len(A)+1
    with Solver(name="m22",bootstrap_with=cnf(A)) as s:
        if s.solve(assumptions=[z+w for w in range(len(A))]):
            model=s.get_model()
            col=[next(c for c in range(4) if model[X(v,c)-1]>0) for v in range(len(A))]
            assert all(len({col[u] for u in B})>=min(3,len(B)) for B in A)
            return True
    print("UNSAT candidate: left/right faces and identified paths",F,P,H,Q,flush=True)
    # Independent exact enumeration, symmetry-reduced and with safe pruning.
    C=[-1]*len(A)
    V=sorted(range(len(A)),key=lambda w:-sum(1/len(A[u]) for u in A[w]))
    def count(t,used):
        if t==len(A): return 1
        v=V[t]; ans=0
        for c in range(min(4,used+1)):
            C[v]=c
            if all(len({C[b] for b in A[u] if C[b]>=0})+sum(C[b]<0 for b in A[u])>=min(3,len(A[u])) for u in A[v]):
                ans+=count(t+1,max(used,c+1))
        C[v]=-1
        return ans
    exact=count(0,0)
    print("independent number of color-permutation orbits",exact,flush=True)
    assert exact==0
    return False

done=0
for a,t in enumerate(todo):
    for i,b in enumerate(t):
        while b:
            j=(b&-b).bit_length()-1
            if not glue(i,j,a): raise SystemExit
            b&=b-1; done+=1
            if done%10000==0:
                print("direct SAT witnesses",done,"elapsed",round(monotonic()-start,1),flush=True)
            if monotonic()-start>275:
                print("remaining unchecked",sum(remaining)-done,flush=True)
                raise SystemExit
print("7-vertex path pairings certified",q*(q+1),"of which direct fallback",done,flush=True)
```
