```python
from itertools import product
from functools import lru_cache
from time import monotonic

# Unbounded core order: test the same centered-disk hypothesis when the
# vertices strictly inside the rim induce a tree. Cut across a core edge.
# Its two incident faces have distinct rim corners a,b. Each side becomes
# a patch with terminals a,b,h, where h is its core endpoint. Construct a
# patch by concatenating rim fan edges and child subtrees around h.
start = monotonic()
C = range(4)
cap = tuple(15 if m.bit_count() >= 3 else m for m in range(16))
def maximal(rows):
    groups = {}
    for a,b,A,B,H in rows:
        groups.setdefault((a,b),set()).add((cap[A],cap[B],cap[H]))
    out = []
    for (a,b),group in groups.items():
        best = []
        for A,B,H in sorted(group,key=lambda s:-sum(x.bit_count() for x in s)):
            if not any((A|X,B|Y,H|Z)==(X,Y,Z) for X,Y,Z in best):
                best.append((A,B,H))
                out.append((a,b,A,B,H))
    return frozenset(out)

def edge(mark):
    return maximal((a,b,15 if mark else 8|(1<<b),
                    15 if mark else 8|(1<<a),15 if mark else (1<<a)|(1<<b))
                   for a,b in product(C,repeat=2) if not mark or len({3,a,b})==3)

@lru_cache(None)
def join(T,S):
    right = [[] for _ in C]
    for x,b,Y,B,I in S: right[x].append((b,Y,B,I))
    return maximal((a,b,A,B,H|I) for a,x,A,X,H in T
                   for b,Y,B,I in right[x] if cap[X|Y]==15)

perm = [[x if c==3 else 3 if c==x else c for c in C] for x in C]
mp = [[sum(1<<p[c] for c in C if m&(1<<c)) for m in range(16)] for p in perm]

@lru_cache(None)
def bubble(T,left,right):
    # Old hub has color x; new hub has color 3. The added faces are
    # (new,old,a) and (new,old,b). Their only other new edge is new-old.
    out = []
    for x in C:
        p,m = perm[x],mp[x]
        for i,j,A,B,H in T:
            a,b = p[i],p[j]
            if left and len({3,x,a})<3 or right and len({3,x,b})<3: continue
            if not left and not right and cap[m[H]|8]!=15: continue
            out.append((a,b,15 if left else m[A]|8,15 if right else m[B]|8,
                        15 if left or right else (1<<x)|(1<<a)|(1<<b)))
    return maximal(out)

@lru_cache(None)
def grouped(T):
    d = {}
    for a,b,A,B,H in T: d.setdefault((a,b),[]).append((A,B,H))
    return d

@lru_cache(None)
def covers(T,S):
    d = grouped(T)
    return all(any((X|A,Y|B,Z|H)==(X,Y,Z) for X,Y,Z in d.get((a,b),()))
               for a,b,A,B,H in S)

@lru_cache(None)
def closes(T,S):
    # S is already bubbled onto hub h of T. Glue a,b,h and union all
    # neighbor-color sets before checking any terminal.
    d = grouped(T)
    return any(cap[X|A]==cap[Y|B]==cap[Z|H]==15 for a,b,A,B,H in S
               for X,Y,Z in d.get((a,b),()))

raw = [(edge(False),"0"),(edge(True),"1")]
basis = []
def offer(T,desc):
    if any(covers(T,S) for S,_ in basis): return
    # If T is weaker, every discarded representative is still covered.
    basis[:] = [(S,s) for S,s in basis if not covers(S,T)]
    basis.append((T,desc))
    if len(basis)%25==0:
        print("basis size",len(basis),"new row count",len(T),
              "elapsed",round(monotonic()-start,1),flush=True)

for T,s in raw:
    for S,t in raw: offer(join(T,S),s+t)
done = set()
while True:
    before = frozenset(T for T,s in basis)
    allpieces = raw+basis[:]
    for T,s in basis[:]:
        for l,r in product(range(2),repeat=2):
            key = ("b",T,l,r)
            if key not in done:
                done.add(key)
                offer(bubble(T,l,r),("B",l,r,s))
    for T,s in allpieces:
        for S,t in allpieces:
            key = ("j",T,S)
            if key not in done:
                done.add(key)
                offer(join(T,S),("J",s,t))
        if monotonic()-start>215: break
    print("basis round: representatives",len(basis),"operations",len(done),
          "elapsed",round(monotonic()-start,2),flush=True)
    if frozenset(T for T,s in basis)==before or monotonic()-start>215: break
if monotonic()-start>215:
    print("partial closure only")
else:
    bad = []
    for T,s in basis:
        for S,t in basis:
            for l,r in product(range(2),repeat=2):
                if not closes(T,bubble(S,l,r)): bad.append((s,t,l,r))
    print("basis (construction, maximal rows)",[(s,len(T)) for T,s in basis])
    seeds = sum(not any(covers(join(T,S),Q) for Q,_ in basis)
                for T,_ in raw for S,_ in raw)
    gapsJ = sum(not any(covers(join(T,S),Q) for Q,_ in basis)
                for T,_ in raw+basis for S,_ in raw+basis)
    gapsB = sum(not any(covers(bubble(T,l,r),Q) for Q,_ in basis)
                for T,_ in basis for l,r in product(range(2),repeat=2))
    print("length-two seed gaps, ordered join gaps, bubble gaps",seeds,gapsJ,gapsB)
    print("ordered two-sided root tests",4*len(basis)**2,"failed",len(bad),
          "first failures",bad[:3])
```
