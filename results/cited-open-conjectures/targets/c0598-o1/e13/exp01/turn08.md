```python
from itertools import combinations, combinations_with_replacement, permutations, product
from functools import lru_cache
from collections import Counter
from time import monotonic
from pysat.solvers import Glucose4

def bits(z):
    while z:
        b=z&-z
        yield b.bit_length()-1
        z^=b

def adj(H):
    A=list(H)
    for j,z in enumerate(H):
        for i in bits(z): A[i]|=1<<j
    return A

def paths(A,k):
    P=[[(0,0,0)]]+[[] for _ in range(k)]
    def walk(v,x,m,ban,l):
        closed=ban|A[v]
        P[l].append((m,x,closed))
        if l<k:
            for w in bits(A[v]&~ban):
                walk(w,x,m|1<<w,closed|1<<w,l+1)
    for v in range(len(A)): walk(v,1<<v,1<<v,1<<v,1)
    return P

OM=[tuple(j for j in range(4) if j!=i) for i in range(4)]
D4=[tuple((s+h*j)%4 for j in range(4)) for s in range(4) for h in (1,-1)]
def seed(d,a,b,c=None):
    return (0,1,2+(d&1),5+(d&2),1,18,a,b)+(() if c is None else (c,))
def dg(H): return (H[2]&1)+(H[3]&2)
def col(H,i): return (H[i]&15).bit_length()-1

def roots():
    seen=set()
    for d in range(4):
        for n in (8,9):
            for e in range(4 if n==8 else 64):
                a=20+((e&1)<<5)
                H=(seed(d,a,56+((e&2)<<5)) if n==8 else
                   seed(d,a,24+((e&6)<<4),40+((e&8)<<1)+((e&48)<<2)))
                A=adj(H); pi=list(range(n))
                if n==8: pi[1],pi[3],pi[5],pi[7]=3,1,7,5
                else: pi[7],pi[8]=8,7
                alt=tuple(sum(1<<i for i in range(j) if A[pi[j]]>>pi[i]&1) for j in range(n))
                key=min(H,alt)
                if key not in seen:
                    seen.add(key)
                    if not paths(A,6)[6]: yield H

def templates(k):
    F={}
    for p in permutations(range(6)):
        if p[0]>p[-1]: continue
        def edge(i,j): return abs(p.index(i)-p.index(j))==1
        g=sum(1<<b for b,(i,j) in enumerate(combinations(range(k),2)) if edge(i,j))
        t=tuple(sum(1<<i for i in range(k) if edge(i,j)) for j in range(k,6))
        if k==4: t+=(int(edge(4,5)),)
        F.setdefault(g,set()).add(t)
    return F
F5,F4=templates(5),templates(4)

@lru_cache(40)
def arena(H):
    A=adj(H); n=len(H); U=(1<<(1<<n))-1
    cols=[U//((1<<(1<<i))+1)<<(1<<i) for i in range(n)]
    def groups(I,mask,cols):
        q=[mask]
        for i in I: q=[z&~cols[i] for z in q]+[z&cols[i] for z in q]
        return q
    def sig(I):
        return sum(1<<b for b,(i,j) in enumerate(combinations(I,2)) if A[i]>>j&1)
    legal=cols[0]|cols[1]|cols[2]|cols[3]
    for I in combinations(range(n),5):
        f=F5.get(sig(I))
        if f:
            q=groups(I,legal,cols)
            for x, in f: legal&=~q[x]
    T=list(bits(legal)); E=(1<<len(T))-1
    cols=[sum(1<<j for j,t in enumerate(T) if t>>i&1) for i in range(n)]
    D=[{},{}]
    for I in combinations(range(n),4):
        f=F4.get(sig(I))
        if f:
            q=groups(I,E,cols)
            for x,y,b in f:
                u,v=q[x],q[y]
                if u and v: D[b][u]=D[b].get(u,0)|v
    bad=[]
    for db in D:
        B=[0]*len(T)
        for u,v in db.items():
            for j in bits(u): B[j]|=v
        bad.append(B)
    h=[v|(1<<i) for i,v in enumerate(A)]
    N=[v|(z<<n) for v,z in zip(h,cols)]+[v|((E^z)<<n) for v,z in zip(T,bad[1])]
    C=list(combinations_with_replacement(range(n),3)); ix={c:j for j,c in enumerate(C)}
    step=[list(bits(z)) for z in h]
    M=[sorted({ix[tuple(sorted(d))] for d in product(step[i],step[j],step[k])}) for i,j,k in C]
    om=[ix[c] for c in OM]
    U=(1<<len(N))-1
    safe=[U&~(N[i]|N[j]|N[k]) for i,j,k in C]
    X=[a&b for a,b in zip(*bad)]
    return T,N,M,om,safe,X

def code(A,order):
    z=0
    for j,w in enumerate(order):
        for v in order[:j]: z=2*z+((A[w]>>v)&1)
    return z

def register(F,H):
    A=adj(H)
    for pi in D4:
        d=((A[pi[0]]>>pi[2])&1)+2*((A[pi[1]]>>pi[3])&1)
        L=[[v for v in range(4,len(H)) if col(H,v)==i] for i in pi]
        Q=F.setdefault(d,{}).setdefault(tuple(map(len,L)),set())
        for pp in product(*(permutations(l) for l in L)): Q.add(code(A,sum(pp,())))

def forbidden(F,H):
    A=adj(H)
    L=[[v for v in range(4,len(H)) if col(H,v)==i] for i in range(4)]
    for sig,Q in F.get(dg(H),{}).items():
        if any(len(l)<k for l,k in zip(L,sig)): continue
        for pp in product(*(combinations(l,k) for l,k in zip(L,sig))):
            if code(A,sum(pp,())) in Q: return True
    return False

def inspect(H,F,sat):
    n=len(H); low=(1<<n)-1
    T,N,M,om,safe,X=arena(H); U=(1<<len(N))-1
    req=[(om[col(H,v)],v) for v in range(4,n)]
    W=safe.copy()
    for j,t in enumerate(T):
        s=t&15
        if s.bit_count()==1 and forbidden(F,H+(t,)):
            W[om[s.bit_length()-1]]&=~(1<<(n+j))
    while True:
        if any(not W[c]>>v&1 for c,v in req): return "local",()
        dom={}
        for z in set(W):
            u=0
            for r in bits(z):
                u|=N[r]
                if u==U: break
            dom[z]=u
        D=[dom[z] for z in W]; new=[]
        for z,m in zip(W,M):
            for d in m:
                z &= D[d]
                if not z: break
            new.append(z)
        if W==new: break
        W=new
    # All winning private states of the completed graph coexist. In
    # particular there is one global palette, not one palette per move.
    # This cheaper SAT relaxation enforces replies only from known states.
    if sat:
        with Glucose4() as S:
            for i,z in enumerate(X):
                for j in bits(z & ~((1<<(i+1))-1)): S.add_clause([-(i+1),-(j+1)])
            seen=set()
            for c,r in req:
                for d in M[c]:
                    z=W[d]&N[r]
                    if z&low or z in seen: continue
                    seen.add(z)
                    S.add_clause([j+1 for j in bits(z>>n)])
            if not S.solve(): return "palette",()
    best=None
    for c,r in req:
        for d in om:
            z=W[d]&N[r]
            if z&low: continue
            opts=tuple(T[j] for j in bits(z>>n))
            if best is None or (len(opts),opts)<(len(best),best): best=opts
    return ("kernel",()) if best is None else ("split",best)

L=list(roots()); assert len(L)==154
# Import only the five individually printed equal-reply exclusions from
# turn 5. All nine-vertex exclusions used here are derived afresh.
F={}
for H in [seed(d,20,56) for d in range(4)]+[seed(2,52,56)]: register(F,H)

def trial(name,F,deadline):
    total=Counter()
    for depth in (0,1,2,3,4):
        counts=Counter()
        for H in L:
            if forbidden(F,H): counts["covered"]+=1; continue
            nodes=0
            def rec(K,d):
                nonlocal nodes
                if forbidden(F,K): return "excluded"
                if monotonic()>=deadline or nodes>=90: return "budget"
                nodes+=1
                st,opt=inspect(K,F,True); total[len(K),st]+=1
                if st=="kernel": return st
                if st=="split":
                    if d==0: return "depth"
                    for t in opt:
                        out=rec(K+(t,),d-1)
                        if out!="excluded": return out
                if len(K)<=10: register(F,K)
                return "excluded"
            counts[rec(H,depth)]+=1
        print(name,"depth",depth,dict(counts),flush=True)
        if monotonic()>=deadline or counts["covered"]==len(L): break
    living=[H for H in L if not forbidden(F,H)]
    print(name,"excluded",len(L)-len(living),"unresolved",len(living),
          "unresolved by diagonal/order",sorted(Counter((dg(H),len(H)) for H in living).items()))
    print(name,"inspections",sorted(total.items()))
    print(name,"unresolved roots (diagonal, suffix after rows 0..5)",
          [(dg(H),H[6:]) for H in living],flush=True)

start=monotonic()
trial("unconditional",F,start+120)
G={d:{sig:Q.copy() for sig,Q in B.items()} for d,B in F.items()}
for d in range(4): register(G,seed(d,52,120))
trial("conditional: no rainbow clique of winning privates",G,start+245)
```
