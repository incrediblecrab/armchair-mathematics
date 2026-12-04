```python
from itertools import combinations
from collections import Counter
import numpy as np

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def kg(t):
    es = list(combinations(range(t),2))
    L = [(1<<i)|(1<<j) for i,j in es]
    A = [sum(1<<j for j,y in enumerate(L) if not x&y) for x in L]
    return es,L,A

def closure(A,S):
    while True:
        T = S
        for x in bits(S):
            for y in bits(S&A[x]):
                for z in bits(S&A[y]&~(A[x]|1<<x)):
                    T |= A[x]&~(A[y]|A[z]|1<<z)
        if T==S: return T
        S=T

# Finite local tests sufficient at arbitrary t. Any induced hole in KG(t,2)
# has order <=6, since an induced P6 cannot use more than twelve symbols.
def path_count(A,k):
    def grow(i,left,d):
        nxt=A[i]&left
        if d==k-1: return nxt.bit_count()
        return sum(grow(j,left&~A[i],d+1) for j in bits(nxt))
    return sum(grow(i,((1<<len(A))-1)^(1<<i),1) for i in range(len(A)))//2

es,L,A=kg(12)
print("induced P6 sets in KG(12,2)",path_count(A,6),flush=True)

# Enumerate hole patterns canonically up to ground-symbol relabeling,
# permitting two fresh symbols at each step. Test all three base closures.
def signature(p):
    return tuple(sorted(sum(1<<j for j,e in enumerate(p) if i in e)
                        for i in set().union(*map(set,p))))
def necklace(p):
    return min(signature(q[j:]+q[:j]) for q in (p,p[::-1]) for j in range(len(q)))
reps={}
seen=set()
def grow(p,t):
    sig=signature(p)
    if sig in seen: return
    seen.add(sig)
    for e in combinations(range(t+2),2):
        if t+1 in e and t not in e: continue
        if e in p or set(e)&set(p[-1]): continue
        if any(not (set(e)&set(f)) for f in p[1:-1]): continue
        q=p+(e,)
        if not (set(e)&set(p[0])):
            if len(q)>=4: reps[necklace(q)]=q
        elif len(q)<6:
            grow(q,max(t,1+max(e)))
grow(((0,1),(2,3)),4)
for sig,p in sorted(reps.items(),key=lambda kv:len(kv[1])):
    es,L,A=kg(len(sig))
    S=sum(1<<es.index(e) for e in p)
    T=closure(A,S)
    assert T==(1<<len(es))-1
    print("hole order",len(p),"representative",p,"symbols",len(sig),
          "closure size",T.bit_count(),flush=True)

# Propagation step: if all pairs on >=5 symbols are missed and ONE more
# missed pair is known, all pairs on their union are missed. To check a
# desired new pair, retain five old symbols containing its old endpoints
# and any old endpoints of the added pair. This needs at most seven symbols.
for t in (5,6,7):
    es,L,A=kg(t)
    old=31
    S=sum(1<<j for j,e in enumerate(L) if not e&~old)
    stats=Counter()
    for j,e in enumerate(L):
        want=sum(1<<i for i,f in enumerate(L) if not f&~(old|e))
        T=closure(A,S|(1<<j))
        assert T==want
        stats[(e&~old).bit_count(),T.bit_count()]+=1
    print("five-symbol core, ambient",t,"(fresh endpoints,closure size) counts",
          dict(stats),flush=True)

# Two universal obstructions for a component H=KG(t,2) of G-Q missed by
# BOTH anchors. For every w in Q, its opposite anchor sees w and misses H,
# hence the preceding P4-closure rule applies to vertices of H missed by w.
# If a nonempty contact misses a hole, its trace is consequently the set of
# pairs meeting some nonempty S, leaving >=5 symbols outside S.
def verify_obstruction(single):
    es,L,A=kg(7)
    n=len(es)
    def add(mask):
        j=len(A)
        for i in bits(mask): A[i]|=1<<j
        A.append(mask)
        return j
    a=add(0)
    b=add(1<<a)
    q=add((1<<a)|sum(1<<j for j,e in enumerate(L) if e&1))
    seq=[b,a,q,es.index((0,2)),es.index((3,4)),es.index((2,5))]
    if not single:
        A[q]|=1<<b
        A[b]|=1<<q
        p=add((1<<a)|(1<<b)|sum(1<<j for j,e in enumerate(L) if e&2))
        seq[0]=p
    assert all(bool(A[seq[i]]>>seq[j]&1)==(j==i+1)
               for i,j in combinations(range(6),2))
    return tuple(es[j] if j<n else ('a','b','q','p')[j-n] for j in seq)
print("exclusive anchor forbidden path",verify_obstruction(True),
      "nonadjacent distinct singleton-symbol contacts forbidden path",
      verify_obstruction(False),flush=True)

# Concrete distinction: a bad prescribed cross-edge versus the existential
# claim. Q is a clique with blind a,b and seven incidence contacts; use the
# biclique shores {a} | Q-{a}. Also test a contact/contact edge (permitted
# under another bipartition). Allow anchor relays, not just stationary cops.
es,L,A=kg(7)
n0=len(es)
a,b=n0,n0+1
for j in range(9): A.append(0)
n=len(A)
Q=list(range(n0,n))
for i,j in combinations(Q,2):
    A[i]|=1<<j
    A[j]|=1<<i
for j,e in enumerate(L):
    for i in bits(e):
        v=b+1+i
        A[v]|=1<<j
        A[j]|=1<<v
full=(1<<n)-1
N=[x|1<<j for j,x in enumerate(A)]
assert path_count(A,6)==0
ix=np.indices((n,n,n))
V=np.array(N,dtype=np.uint32)
safe=np.uint32(full)^ (V[ix[0]]|V[ix[1]]|V[ix[2]])
js=[list(bits(m)) for m in N]
def reach(m):
    z=0
    for j in bits(m): z|=N[j]
    return z
LUT=[np.array([reach((v<<j)&full) for v in range(256)],dtype=np.uint32)
     for j in range(0,n,8)]
def game(u,v,mode):
    au=(ix==u).any(axis=0)
    av=(ix==v).any(axis=0)
    ok={'both':au&av,'u':au,'v':av,'either':au|av,'free':np.ones_like(au)}[mode]
    T=np.where(ok,safe,np.uint32(0))
    rounds=0
    while True:
        R=np.zeros(T.shape,dtype=np.uint32)
        for i,K in enumerate(LUT): R|=K[(T>>(8*i))&255]
        R[~ok]=np.uint32(full)
        for axis in range(3):
            W=np.moveaxis(R,axis,0)
            R=np.moveaxis(np.stack([np.bitwise_and.reduce(W[s],axis=0) for s in js]),0,axis)
        U=T&R
        if np.array_equal(U,T): return T,rounds
        T=U
        rounds+=1
for u,v in ((a,b),(a,b+1),(b+1,b+2)):
    modes=('both','u','v','either','free')
    games={m:game(u,v,m) for m in modes}
    hist=Counter()
    for r in bits(full&~(N[u]|N[v])):
        qs=[q for q in Q if A[r]>>q&1]
        assert qs
        f=[]
        for m in ('both','choose','either','free'):
            def bad(q):
                def state(k): return int(games[k][0][u,v,q])
                B=state('u')&state('v') if m=='choose' else state(m)
                return bool(N[r]&B)
            f.append(all(bad(q) for q in qs))
        hist[tuple(f)]+=1
    print("marked edge",u,v,"fixed-point rounds", {m:g[1] for m,g in games.items()},
          "(both,choose permanent,switchable,free) failure flags -> robber count",
          dict(hist),flush=True)
```
