```python
from itertools import combinations, combinations_with_replacement, product
from functools import lru_cache
from collections import Counter

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def add(A,m):
    return [s | (((m>>i)&1)<<len(A)) for i,s in enumerate(A)] + [m]

@lru_cache(None)
def bad5(rows):
    if any(s.bit_count()>2 for s in rows):
        return ()
    rem = 31
    ends = []
    while rem:
        f = c = rem & -rem
        while f:
            q = 0
            for i in bits(f):
                q |= rows[i]
            f = q & ~c
            c |= f
        e = [i for i in bits(c) if rows[i].bit_count()<=1]
        if not e:
            return ()
        ends.append(e)
        rem ^= c
    if len(ends)>2:
        return ()
    return tuple(sum(1<<j for j in p) for p in product(*ends))

@lru_cache(None)
def subsets(n,k):
    return tuple((S,sum(1<<i for i in S)) for S in combinations(range(n),k))

def project(m,S):
    return sum(((m>>v)&1)<<j for j,v in enumerate(S))

def clauses(A):
    out = []
    for S,U in subsets(len(A),5):
        d = [(A[i]&U).bit_count() for i in S]
        if max(d)>2 or sum(d) not in (6,8):
            continue
        rows = tuple(project(A[i],S) for i in S)
        for f in bad5(rows):
            out.append((U,sum(1<<S[j] for j in bits(f))))
    return out

def legal(m,cl):
    return all(m&u!=f for u,f in cl)

def bare():
    A = [12,12,3,3]
    for m in (3,12,48,15,3,12):
        A = add(A,m)
    return A

# All shared vertices, and only those, will be explicitly enumerated.
# The number and internal structure of neutral components are unbounded.
# Cops can use *all* named vertices, including one actual representative
# of each of the three necessary neutral types 15,3,12.
def relaxation(A, pairwise=False):
    n = len(A)
    cl = clauses(A)
    ext = []
    for inc in range(16):
        for old in ([0,128] if inc==15 else [0,256] if inc==3 else
                    [0,512] if inc==12 else [0]):
            for z in range(1<<(n-10)):
                m = inc|old|(z<<10)
                if legal(m,cl):
                    ext.append(m)
    h = ((1<<n)-1)^112
    active = h | (((1<<len(ext))-1)<<n)
    C = [s|(1<<i) for i,s in enumerate(A)]
    covers = C[:]
    R = [s&h for s in C]
    blocks = [0]*16
    for j,m in enumerate(ext):
        bit = 1<<(n+j)
        blocks[m&15] |= bit
        for i in bits(m):
            covers[i] |= bit
            R[i] |= bit
    for j,m in enumerate(ext):
        allowed = blocks[m&15]
        if pairwise:
            # New P6 using both unnamed vertices iff a forbidden signature
            # with the second adjacent to the first is present.
            c2 = [(u&~(1<<n),f&~(1<<n)) for u,f in clauses(add(A,m))
                  if f>>n&1]
            for i in bits(allowed>>n):
                if i!=j and not legal(ext[i],c2):
                    allowed &= ~(1<<(n+i))
        R.append((m&h)|allowed)
    ns = [tuple(bits(c)) for c in C]
    P = list(combinations_with_replacement(range(n),2))
    idx = {p:i for i,p in enumerate(P)}
    move = [{idx[min(u,w),max(u,w)] for u,w in product(ns[i],ns[j])}
            for i,j in P]
    W = [active&~(covers[i]|covers[j]) for i,j in P]
    root = idx[4,5]
    hist = []
    while True:
        hist.append((sum(row.bit_count() for row in W),
                     W[root].bit_count(), bool(W[root]&128)))
        if not W[root]&128:
            return False,hist
        @lru_cache(None)
        def dil(s):
            if not s:
                return 0
            b = s&-s
            return R[b.bit_length()-1]|dil(s^b)
        T = [dil(s) for s in W]
        V = W[:]
        for j,L in enumerate(move):
            for q in L:
                V[j] &= T[q]
                if not V[j]:
                    break
        if V==W:
            return True,hist
        W = V

B = bare()
bc = clauses(B)
shared = [48|i|(t<<7) for i in range(16) for t in range(8)
          if legal(48|i|(t<<7),bc)]
# In the fixed K2,2 cross pattern, both cops releasing to an opposite
# pair dominates all four exclusives and the whole starting component.
# A surviving reply must be a shared neighbor of the starting s.
def releases(ms):
    return all(any(m&128 and not m&((1<<a)|(1<<b)) for m in ms)
               for a,b in product((0,1),(2,3)))

perms = [(a,b,c,d,4,5,6,7,8,9) for a,b in ((0,1),(1,0))
         for c,d in ((2,3),(3,2))]
perms += [p[2:4]+p[:2]+(5,4,6,7,9,8) for p in perms]
def image(m,p):
    return sum(1<<p[j] for j in bits(m))
im = {m:[image(m,p) for p in perms] for m in shared}
def canon(ms):
    return min(tuple(sorted(im[m][j] for m in ms)) for j in range(8))

print("individually legal shared masks",len(shared),flush=True)
for nz in (1,2):
    cnt,death = Counter(),Counter()
    examples = []
    for ms in combinations_with_replacement(sorted(shared),nz):
        cnt["mask_multisets"] += 1
        if not releases(ms) or ms!=canon(ms):
            continue
        cnt["release_covering_orbits"] += 1
        for edge in range(1 if nz==1 else 2):
            A = add(B,ms[0])
            if nz==2:
                m = ms[1]|(edge<<10)
                if not legal(m,clauses(A)):
                    continue
                A = add(A,m)
            cnt["legal_named_cores"] += 1
            keep,hist = relaxation(A)
            if keep:
                cnt["coarse_survivors"] += 1
                keep,hist = relaxation(A,True)
            if keep:
                cnt["pairwise_survivors"] += 1
                if len(examples)<6:
                    examples.append((ms,edge,hist))
            else:
                death[len(hist)-1] += 1
    print("shared_count",nz,dict(cnt),"root_deletion_rounds",dict(death),
          "relaxed_survivors",examples,flush=True)
```
