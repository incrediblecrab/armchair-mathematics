```python
from itertools import combinations
from collections import Counter

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def add(A,m):
    return [s | ((1 << len(A)) if m >> i & 1 else 0) for i,s in enumerate(A)] + [m]

def path(A,k):
    F = (1 << len(A))-1
    def grow(v,left,p):
        if len(p)==k:
            return p
        for z in bits(A[v]&left):
            q=grow(z,left&~A[v],p+(z,))
            if q:
                return q
    for v in range(len(A)):
        q=grow(v,F^(1<<v),(v,))
        if q:
            return q

# Can the simultaneous all-first-guards witness be turned into a prime
# counterexample by extending it while preserving its triangle-free
# residual-hole evasion mechanism? Test *all* contacts to its core.
steps=(1,2,4,8,15)
A=[sum(1<<(v^s) for s in steps) for v in range(16)]
F=(1<<16)-1
assert not path(A,6)
ind=[False]*(F+1)
ind[0]=True
hist=Counter()
legal=[]
pendant=[]
for m in range(1,F+1):
    b=m&-m
    ind[m]=ind[m^b] and not (A[b.bit_length()-1]&m)
    if not ind[m]:
        continue
    H=add(A,m)
    if path(H,6):
        hist["P6",m.bit_count()]+=1
        continue
    legal.append(m)
    hist["core-neighborhood clone" if m in A else "other legal",m.bit_count()]+=1
    if not path(add(H,1<<16),6):
        pendant.append(m)
print("independent nonempty boundary masks classified by size:",sorted(hist.items()))
print("legal masks, legal nonclone masks, masks allowing a pendant outside the core:",
      len(legal),[m for m in legal if m not in A],pendant)

# Every pair of core-neighborhood clones, including two of the same
# type. Check both choices of the mutual edge, with the old core fixed.
pair_hist=Counter()
for i in range(16):
    for j in range(i,16):
        for e in (0,1):
            H=add(add(A,A[i]),A[j]|(e<<16))
            tri=bool(e and A[i]&A[j])
            p=path(H,6) if not tri else None
            expected=bool(A[i]>>j&1)
            pair_hist[e==expected,"triangle" if tri else "P6" if p else "legal"]+=1
print("clone-pair edge matches quotient, outcome:",sorted(pair_hist.items()))

# Full one-mobile-cop game on a specific four-cycle for each pair of
# parked guards; the mobile cop can use every ambient vertex.
doubled=[0,1,2,3,4,6,7,8,9,11,12]
proj=list(range(16))+doubled
n=len(proj)
G=[sum(1<<j for j,y in enumerate(proj) if A[x]>>y&1) for x in proj]
N=[s|1<<i for i,s in enumerate(G)]
full=(1<<n)-1
def core(v):
    x=proj[v]
    return sum(1<<j for j,y in enumerate(proj) if y!=x and not (A[x]>>y&1))
def square(T):
    for a,c in combinations(bits(T),2):
        if G[a]>>c&1:
            continue
        for b,d in combinations(bits(T&G[a]&G[c]),2):
            if not G[b]>>d&1:
                return (1<<a)|(1<<b)|(1<<c)|(1<<d)
def one(R):
    D=[R&~s for s in N]
    hist=[]
    while True:
        hist.append((sum(x.bit_count() for x in D),sum(bool(x) for x in D)))
        E=[]
        for t in D:
            z=0
            for y in bits(t):
                z|=N[y]
            E.append(z)
        nxt=D[:]
        for c in range(n):
            for q in bits(N[c]):
                nxt[c]&=E[q]
        if D==nxt:
            return hist
        D=nxt

cache={}
records=Counter()
for v in range(n):
    for u in range(n):
        Q=square(core(v)&~N[u])
        assert Q
        if Q not in cache:
            cache[Q]=one(Q)
        hist=cache[Q]
        records[len(hist),hist[-1][1]]+=1
print("ordered guard pairs by (fixed-point history length, mobile openings with evasion):",
      sorted(records.items()),"distinct selected C4 sets:",len(cache))
print("range of final certified states on one selected C4:",
      min(h[-1][0] for h in cache.values()),max(h[-1][0] for h in cache.values()))

# Independent check of the minimality reduction: in a hard K, every
# contacting w must start a w-x-y-z induced path into K. Otherwise each
# connected component of K-N[w] has a contact in K complete to it.
# Verify the dichotomy on EVERY labeled six-vertex connected K and every
# nonempty boundary mask by the exact implication across each residual edge.
from itertools import combinations as pairs
total=tail=cleared=0
ed=list(pairs(range(6),2))
for code in range(1<<len(ed)):
    B=[0]*6
    for i in bits(code):
        x,y=ed[i]
        B[x]|=1<<y
        B[y]|=1<<x
    def comp(T):
        seen=T&-T
        todo=seen
        while todo:
            b=todo&-todo
            todo^=b
            z=B[b.bit_length()-1]&T&~seen
            todo|=z
            seen|=z
        return seen
    if comp(63)!=63:
        continue
    for S in range(1,64):
        total+=1
        T=63^S
        if any(B[y]&T&~B[x] for x in bits(S) for y in bits(B[x]&T)):
            tail+=1
            continue
        cleared+=1
        while T:
            C=comp(T)
            assert any(B[x]&C==C for x in bits(S))
            T^=C
print("six-vertex K and w: total, induced tail, every residual component covered:",
      total,tail,cleared)
```
