```python
from itertools import product
from collections import Counter
from functools import lru_cache

def edge(u,v):
    return tuple(sorted((u,v)))
E = ({edge(i,(i+1)%5) for i in range(5)}
     | {edge(5+i,5+(i+2)%5) for i in range(5)}
     | {(i,i+5) for i in (1,3,4)})
letters = [(None,0)] + [(e,t) for e in sorted(E) for t in (1,-1)]
def join(x,y):
    return all(a//2 != b//2 or a%2 == b%2 == 0
               for a,b in ((x//4,y//4),(x%4,y%4)))
def swap(x):
    return 4*(x%4)+x//4

# A[a][h][x] is a destination mask; h=D/2. The input x is
# the preceding tile's right port, before adding the joining edges.
A = []
for e,t in letters:
    F = E if not t else (E-{e}) | {(u,10) for u in e}
    n = 10+bool(t)
    nbr = [[v for v in range(n) if edge(u,v) in F] for u in range(n)]
    tab = {}
    for c in product((-1,1), repeat=n):
        u = [sum(c[i]==c[j] for j in nbr[i]) for i in range(n)]
        if max(u)>1:
            continue
        def p(i):
            return 2*int(c[i]>0)+u[i]
        L,R = 4*p(0)+p(5), 4*p(2)+p(7)
        for s in ((-1,1) if t else (0,)):
            if t and c[10]==s and u[10]:
                continue
            d = sum(c)+t*s
            assert d%2==0
            row = tab.setdefault(d//2,[0]*16)
            for x in range(16):
                if join(x,L):
                    row[x] |= 1<<R
    A.append(tab)

@lru_cache(None)
def move(a,h,m):
    r = 0
    while m:
        b = m&-m
        r |= A[a][h][b.bit_length()-1]
        m ^= b
    return r
def advance(P,a):
    Q = {}
    for h,m in P.items():
        for j in A[a]:
            v = move(a,j,m)
            if v:
                Q[h+j] = Q.get(h+j,0)|v
    return Q
def minimal(S):
    out=[]
    for m in sorted(set(S),key=lambda m:(m.bit_count(),m)):
        if not any((s&m)==s for s in out):
            out.append(m)
    return sorted(out)
def fmt(ms):
    return [f"{m:04x}" for m in ms]

F=[1]
for n in (1,2,3):
    F=minimal(move(a,0,m) for a in range(27) for m in F)
    print("length",n,"minimal zero-only reachable masks starting at state 0:",fmt(F))
    if n==2:
        invariant=tuple(F)
assert tuple(F)==invariant and all(m&1 for m in F)

# Independent short-block certificate. Histograms use exact target weights,
# holding both the starting and ending state at 0 (hence twist-compatible).
prefixes=[{0:1}]
for n in (1,2,3):
    hist=Counter()
    nxt=[]
    for P,a in product(prefixes,range(27)):
        Q=advance(P,a)
        hist[tuple(2*h for h in (-1,0,1) if Q.get(h,0)&1)] += 1
        if n<3:
            nxt.append(Q)
    print("all ordered blocks length",n,"fixed-0 target histogram",sorted(hist.items()))
    prefixes=nxt

# Starting from the invariant zero-prefix masks, can unrestricted suffixes
# of length 1 or 2 always reach a nonzero target as well?
for ell in (1,2):
    hist=Counter()
    for m in invariant:
        for w in product(range(27),repeat=ell):
            Q={0:m}
            for a in w:
                Q=advance(Q,a)
            hist[tuple(2*h for h in (-1,0,1) if Q.get(h,0)&1)] += 1
    print("invariant prefix + suffix length",ell,"fixed-0 target histogram",sorted(hist.items()))

def spectrum(w):
    ds=set()
    for x in range(16):
        Q={0:1<<x}
        for a in w:
            Q=advance(Q,a)
        ds.update(2*h for h,m in Q.items() if m&(1<<swap(x)))
    return sorted(ds)

# Compare identical subdivision positions with admissible changes of sign.
for signs in ("++++","+++-","+++++","++++-","+++-+","++-+-"):
    w=[letters.index(((1,6),1 if s=='+' else -1)) for s in signs]
    print("spoke 1, word",signs,"full twisted D:",spectrum(w))
```
