```python
from itertools import combinations, combinations_with_replacement, permutations, product
from collections import Counter
from functools import lru_cache
from time import monotonic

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

def p6(A):
    def go(v,m,d):
        return d==6 or any(go(w,m|A[v]|(1<<w),d+1) for w in bits(A[v]&~m))
    return any(go(i,1<<i,1) for i in range(len(A)))

D4=[tuple((s+j*k)%4 for j in range(4)) for s in range(4) for k in (1,-1)]
OM=[tuple(j for j in range(4) if j!=i) for i in range(4)]

def seed(d,a,b,c=None):
    return (0,1,2+(d&1),5+(d&2),1,18,a,b)+(() if c is None else (c,))

def seeds():
    seen=set()
    for d in range(4):
        for n in (8,9):
            for e in range(4 if n==8 else 64):
                H=seed(d,20+((e&1)<<5),56+((e&2)<<5)) if n==8 else \
                  seed(d,20+((e&1)<<5),24+((e&6)<<4),40+((e&8)<<1)+((e&48)<<2))
                a=adj(H); pi=list(range(n))
                if n==8: pi[1],pi[3],pi[5],pi[7]=3,1,7,5
                else: pi[7],pi[8]=8,7
                alt=tuple(sum(1<<i for i in range(j) if a[pi[j]]>>pi[i]&1) for j in range(n))
                key=min(H,alt)
                if key in seen: continue
                seen.add(key)
                if not p6(a): yield H

# The certified exclusions printed in turns 4 and 5, not their timeouts
# or feasible relaxations. Each bit in f indexes one diagonal pattern.
previous=[seed(d,20,56) for d in range(4)]+[seed(2,52,56)]
for a,b,c,f in [
    (20,24,40,14),(20,24,56,13),(20,24,104,4),(20,24,120,15),
    (20,56,56,11),(20,56,184,11),(20,120,40,4),(20,120,56,5),
    (20,120,104,7),(20,120,232,9),(52,24,56,12),(52,24,104,9),
    (52,24,120,7),(52,56,40,15),(52,56,104,10),(52,88,40,13),
    (52,88,56,15),(52,88,104,15),(52,88,120,15),(52,88,248,10),
    (52,120,40,15),(52,120,56,5),(52,120,104,3)]:
    previous.extend(seed(d,a,b,c) for d in bits(f))
assert len(previous)==67

def color(H,i):
    q=H[i]&15
    assert q.bit_count()==1
    return q.bit_length()-1

def diag(H):
    return (H[2]&1)+(H[3]&2)

def code(A,order):
    z=0
    for j,w in enumerate(order):
        for v in order[:j]: z=2*z+((A[w]>>v)&1)
    return z

# Store all re-rootings of an exclusion. The only required states in the
# pattern are (square minus color(v),v), independent of how v was reached.
def register(F,H):
    A=adj(H); added=0
    for pi in D4:
        d=((A[pi[0]]>>pi[2])&1)+2*((A[pi[1]]>>pi[3])&1)
        classes=[[v for v in range(4,len(H)) if color(H,v)==i] for i in pi]
        sig=tuple(map(len,classes)); dest=F.setdefault((d,sig),set())
        for pp in product(*(permutations(L) for L in classes)):
            k=code(A,sum(pp,()))
            if k not in dest: dest.add(k); added+=1
    return added

def forbidden(F,H,A=None):
    if A is None: A=adj(H)
    classes=[[v for v in range(4,len(H)) if color(H,v)==i] for i in range(4)]
    d=diag(H)
    for sig in [(1,1,1,1),(2,1,1,1),(1,2,1,1),(1,1,2,1),(1,1,1,2)]:
        Q=F.get((d,sig))
        if not Q or any(len(L)<k for L,k in zip(classes,sig)): continue
        for pp in product(*(combinations(L,k) for L,k in zip(classes,sig))):
            if code(A,sum(pp,())) in Q: return True
    return False

def templates(k):
    F={}
    for p in permutations(range(6)):
        if p[0]>p[-1] or (k==4 and abs(p.index(4)-p.index(5))!=1): continue
        def edge(i,j): return abs(p.index(i)-p.index(j))==1
        g=sum(1<<b for b,(i,j) in enumerate(combinations(range(k),2)) if edge(i,j))
        t=tuple(sum(1<<i for i in range(k) if edge(i,j)) for j in range(k,6))
        F.setdefault(g,set()).add(t)
    return F
F5,F4=templates(5),templates(4)

def arena(H):
    n=len(H); a=adj(H); raw=(1<<(1<<n))-1
    col=[raw//((1<<(1<<i))+1)<<(1<<i) for i in range(n)]
    def pat(I,U,col):
        q=[U]
        for i in I: q=[z&~col[i] for z in q]+[z&col[i] for z in q]
        return q
    def signature(I):
        return sum(1<<b for b,(i,j) in enumerate(combinations(I,2)) if a[i]>>j&1)
    legal=col[0]|col[1]|col[2]|col[3]
    for I in combinations(range(n),5):
        f=F5.get(signature(I))
        if f:
            q=pat(I,legal,col)
            for x, in f: legal&=~q[x]
    T=list(bits(legal)); E=(1<<len(T))-1
    col=[sum(1<<j for j,s in enumerate(T) if s>>i&1) for i in range(n)]
    bans={}
    for I in combinations(range(n),4):
        f=F4.get(signature(I))
        if f:
            q=pat(I,E,col)
            for x,y in f:
                u,v=q[x],q[y]
                if u and v: bans[u]=bans.get(u,0)|v
    bad=[0]*len(T)
    for u,v in bans.items():
        for j in bits(u): bad[j]|=v
    h=[v|(1<<i) for i,v in enumerate(a)]
    N=[v|(z<<n) for v,z in zip(h,col)]+[v|((E^z)<<n) for v,z in zip(T,bad)]
    C=list(combinations_with_replacement(range(n),3)); ix={c:j for j,c in enumerate(C)}
    step=[list(bits(z)) for z in h]
    M=[sorted({ix[tuple(sorted(d))] for d in product(step[i],step[j],step[k])}) for i,j,k in C]
    return a,T,N,C,[ix[c] for c in OM],M

def inspect(H,F):
    n=len(H); a,T,N,C,om,M=arena(H); U=(1<<len(N))-1
    W=[U&~(N[i]|N[j]|N[k]) for i,j,k in C]
    req=[(om[color(H,v)],v) for v in range(4,n)]
    # A private exterior type is not forbidden from existing merely because
    # it completes an excluded pattern: forbid ONLY its matching winning state.
    for j,t in enumerate(T):
        s=t&15
        if s.bit_count()==1 and forbidden(F,H+(t,)):
            W[om[s.bit_length()-1]]&=~(1<<(n+j))
    while True:
        if any(not W[c]>>v&1 for c,v in req): return "game",()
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
    # Seek a missing private reply. If there is a marked reply it is
    # already required to win that exact omission, so no child is needed.
    low=(1<<n)-1; best=None
    for c,v in req:
        for i,d in enumerate(om):
            z=N[v]&W[d]
            assert z
            if z&low: continue
            opts=tuple(T[j] for j in bits(z>>n))
            if best is None or (len(opts),opts)<(len(best),best): best=opts
    if best is None: return "private-kernel",()
    return "split",best

L=list(seeds()); assert len(L)==154
assert all(H in L for H in previous)
F={}
for H in previous: register(F,H)
end=monotonic()+240

def trial(name,F,deadline):
    found=set(); total=Counter()
    initial=sum(forbidden(F,H) for H in L)
    # Learned root obstructions are immediately available at all other
    # choices of the start, orientation, and private reply representatives.
    for lev in (0,1,2,3):
        count=Counter(); survivors=[]; finished=True
        for H in L:
            if forbidden(F,H): count["excluded-root"]+=1; continue
            nodes=0
            def rec(K,d):
                nonlocal nodes
                if monotonic()>deadline or nodes>=90: return "budget"
                nodes+=1
                if forbidden(F,K): return "closed"
                st,opt=inspect(K,F); total[len(K),st]+=1
                if st=="game": return "closed"
                if st=="private-kernel": return st
                if not d: return "depth"
                for t in opt:
                    s=rec(K+(t,),d-1)
                    if s!="closed": return s
                return "closed"
            if monotonic()>deadline: s="unvisited"; finished=False
            else: s=rec(H,lev)
            if s=="closed":
                register(F,H); found.add(H)
            else: survivors.append((H,s))
            count[s]+=1
        print(name,"private branching depth",lev,"root disposition",dict(count),flush=True)
        if not finished: break
    living=[H for H in L if not forbidden(F,H)]
    print(name,"initially excluded",initial,"finally excluded",len(L)-len(living),
          "still unresolved",len(living),"by diagonal and seed order",
          sorted(Counter((diag(H),len(H)) for H in living).items()))
    print(name,"recursive inspections",sorted(total.items()))
    print(name,"newly registered representatives",sorted(found))
    print(name,"unresolved order-eight representatives",[H for H in living if len(H)==8],flush=True)

trial("unconditional",F,min(end,monotonic()+120))
# Every real counterexample either contains a rainbow clique of four
# winning private vertices, or avoids it everywhere on this marked square.
# This second calculation is conditional, not an unconditional exclusion.
G={k:set(v) for k,v in F.items()}
for d in range(4): register(G,seed(d,52,120))
trial("conditional: no rainbow winning K4",G,end)
```
