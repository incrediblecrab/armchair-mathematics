```python
from itertools import combinations, combinations_with_replacement, permutations
from collections import Counter
from functools import lru_cache
import numpy as np

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def add(A,m):
    return [s | (((m>>i)&1)<<len(A)) for i,s in enumerate(A)] + [m]

def rows(A,S):
    return tuple(sum(((A[i]>>v)&1)<<j for j,v in enumerate(S)) for i in S)

def proj(m,S):
    return sum(((m>>v)&1)<<j for j,v in enumerate(S))

F = [e for e in combinations(range(6),2) if e[0]//2 != e[1]//2]
H0 = [sum(1<<i for i,f in enumerate(F) if set(e).isdisjoint(f)) for e in F]
M = sum(1<<i for i,e in enumerate(F) if 0 in e)

# Attach a decoy arena to the permanent hard refuge H0 via the complete
# cut M x P. Every decoy vertex can be projected to the old gateway;
# both x,y belong to P. A robber must START in the touched component,
# not in the permanent refuge. Enumerate exactly which colored induced
# subgraphs of the decoy can create a P6 across this cut.
path = [(1<<(i-1) if i else 0)|(1<<(i+1) if i<5 else 0) for i in range(6)]
@lru_cache(None)
def embeds(A,color):
    def rec(i,used,seq):
        if i==len(A):
            return True
        pool = (M if color>>i&1 else 4095^M)&~used
        for j,t in enumerate(seq):
            pool &= H0[t] if A[i]>>j&1 else ~H0[t]
        return any(rec(i+1,used|(1<<t),seq+(t,)) for t in bits(pool))
    return rec(0,0,())

forbid = [set() for _ in range(7)]
for j in range(1,7):
    for right in combinations(range(6),j):
        left = tuple(i for i in range(6) if i not in right)
        if left:
            mat = [proj(path[i],right) for i in left]
            z = next(t for t in mat if t)
            if any(t not in (0,z) for t in mat):
                continue
            c = sum(1<<i for i,t in enumerate(mat) if t)
            if not embeds(rows(path,left),c):
                continue
        else:
            z = -1
        A = rows(path,right)
        for p in permutations(range(j)):
            forbid[j].add((rows(A,p),proj(z,p) if left else -1))

def legal(A,P):
    for j in range(1,min(6,len(A))+1):
        for S in combinations(range(len(A)),j):
            if (rows(A,S),proj(P,S) if j<6 else -1) in forbid[j]:
                return False
    return True

# Precompute forbidden extensions as projected mask patterns; the common
# signature table is independent of the current decoy.
table = {}
for j in range(1,7):
    for rr,p in forbid[j]:
        end = 1<<(j-1)
        old = tuple(s&(end-1) for s in rr[:-1])
        table.setdefault((old,p&(end-1) if j<6 else -1,
                          bool(p&end) if j<6 else None),set()).add(rr[-1])
@lru_cache(None)
def liftbad(d,S,p):
    return sum(1<<m for m in range(1<<d) if proj(m,S)==p)

def options(A,P,port):
    d = len(A)
    out = (1<<(1<<d))-1
    for j in range(1,min(6,d+1)+1):
        for S in combinations(range(d),j-1):
            b = table.get((rows(A,S),proj(P,S) if j<6 else -1,
                           port if j<6 else None),())
            for p in b:
                out &= ~liftbad(d,S,p)
    return out

def whole(A,P):
    G = H0[:]
    for i,s in enumerate(A):
        G = add(G,(M if P>>i&1 else 0)|((s&((1<<i)-1))<<12))
    return G

def induced(G,k):
    def rec(i,r,d):
        opts = r&G[i]
        if d==1:
            return opts.bit_count()
        return sum(rec(j,r&~G[i],d-1) for j in bits(opts))
    return sum(rec(i,((1<<len(G))-1)^(1<<i),k-1) for i in range(len(G)))//2

def comp(A,S,i):
    c = f = 1<<i
    while f:
        q = 0
        for j in bits(f):
            q |= A[j]
        f = q&S&~c
        c |= f
    return c

def game(G,H,k):
    n = len(G)
    C = [s|(1<<i) for i,s in enumerate(G)]
    N = np.array([s&H for s in C],dtype=np.uint32)
    W = np.full((n,)*k,H,dtype=np.uint32)
    for i in range(k):
        dims = [1]*k
        dims[i] = n
        W &= ~N.reshape(dims)
    tab = []
    for base in range(0,n,8):
        t = [0]*256
        for m in range(1,256):
            j = base+(m&-m).bit_length()-1
            t[m] = t[m&(m-1)] | (C[j]&H if j<n else 0)
        tab.append(np.array(t,dtype=np.uint32))
    ns = [list(bits(s)) for s in C]
    width = max(map(len,ns))
    moves = np.array([p+[p[0]]*(width-len(p)) for p in ns])
    idx = tuple(np.array(list(combinations_with_replacement(range(n),k))).T)
    hist = []
    while True:
        t = W[idx]
        hist.append((sum(int(s).bit_count() for s in t),int(np.count_nonzero(t))))
        V = np.zeros_like(W)
        for j,t in enumerate(tab):
            V |= t[(W>>(8*j))&255]
        for j in range(k):
            V = np.bitwise_and.reduce(np.take(V,moves,axis=j),axis=j+1)
        V &= W
        if np.array_equal(V,W):
            return W,hist
        W = V

# Decoy starts at x,y,v,p,q,r: p is x-only, q y-only, and the neutral
# r sees both p and q. Additional vertices have arbitrary adjacency to
# the decoy except v. Try up to two, retaining every legal intermediate.
x,y,v,p,q,r = range(6)
cnt = Counter()
reps = {}
def test(A,P,seq,level):
    G = whole(A,P)
    h = ((1<<len(G))-1) ^ (7<<12)
    if comp(G,h,0)!=h:
        return
    cnt[level,"connected"] += 1
    w,hist = game(G,h,2)
    assert w.all()
    D1 = comp(G,h&~G[12],17)
    D2 = comp(G,h&~G[13],17)
    for a,b,D in [(12,13,D1),(13,12,D2)]:
        if (G[a]&h).bit_count()<(G[b]&h).bit_count():
            continue
        assert D&G[b]&h
        hit = int(w[a,a])&D
        if hit:
            cnt[level,"touched"] += 1
            if level not in reps:
                T,hh = game(G,(1<<len(G))-1,3)
                reps[level]=(P,seq,A,a,hit,hist,hh,induced(G,5),induced(G,6))
                print("TOUCHED",level,reps[level],flush=True)
            break

def grow(A,P,seq,level):
    cnt[level,"legal"] += 1
    test(A,P,seq,level)
    if level==2:
        return
    for port in (False,True):
        for m in bits(options(A,P,port)):
            if m&4:
                continue
            grow(add(A,m),P|(int(port)<<len(A)),seq+(m,),level+1)

for chord in (0,1):
    A = [0,0]
    for m in (3,1,2|(chord<<3),24):
        A = add(A,m)
    for P0 in range(8):
        P = 3|(P0<<3)
        assert legal(A,P)==(induced(whole(A,P),6)==0)
        if legal(A,P):
            grow(A,P,(),0)
print("forbidden_labeled_cut_signatures",[len(f) for f in forbid[1:]],
      "census",dict(cnt),"representatives",reps,flush=True)
```
