```python
from collections import Counter
from itertools import combinations, combinations_with_replacement
from math import gcd, lcm
from random import Random

# Close the 13 lines from turn 9 without computing runner-up clique sizes.
# For C of size 7, a binary basis on each C+t implies alpha <= 128:
# color a hole by the XOR of its columns. Compatible holes lie in one
# window, where two different subsets have different colors. The star
# attains 128. A basis on each complementary B+t gives the dual code.
lines = [
    ("0000011",5,"0123410"), ("0000011",5,"0123420"),
    ("0000111",4,"0123120"), ("0000111",5,"0123120"),
    ("0000111",5,"0123130"), ("0001112",3,"0121200"),
    ("0011112",4,"0112300"), ("0011112",4,"0112301"),
    ("0011223",2,"0110010"), ("0011233",2,"0110001"),
    ("0123456",1,"0000000"), ("0123457",1,"0000000"),
    ("0123567",1,"0000000"),
]
trip = list(combinations_with_replacement(range(7),3))

def aff(n,C):
    return min(tuple(sorted(a*(j-i)%n for j in C)) for i in C
               for a in range(1,n) if gcd(n,a)==1)

def rank(xs):
    piv = {}
    for x in xs:
        while x and x.bit_length() in piv:
            x ^= piv[x.bit_length()]
        if x:
            piv[x.bit_length()] = x
    return len(piv)

def code(n,C):
    W = tuple(sorted(C if n>=14 else set(range(n))-set(C)))
    d = len(W)
    if d == 0:
        return ()
    Q = 1<<d
    windows = [tuple((i+t)%n for i in W) for t in range(n)]
    inc = [[t for t,w in enumerate(windows) if i in w] for i in range(n)]
    rng = Random(n + sum(1<<c for c in C))
    fixed = dict(zip(W,(1<<j for j in range(d))))
    free = sorted(set(range(n))-set(W))
    init = []
    for w in windows:
        h = {0}
        for i in w:
            if i in fixed:
                h |= {x^fixed[i] for x in h}
        init.append(h)
    for _ in range(160):
        spans = [h.copy() for h in init]
        col = [fixed.get(i,0) for i in range(n)]
        rng.shuffle(free)
        for i in free:
            bad = set.union(*(spans[t] for t in inc[i]))
            avail = [x for x in range(1,Q) if x not in bad]
            if not avail:
                break
            col[i] = v = rng.choice(avail)
            for t in inc[i]:
                h = spans[t]
                h |= {v^x for x in h}
        else:
            assert all(rank(col[i] for i in w)==d for w in windows)
            return tuple(col)
    return None

cache = {}
sigcounts = []
unresolved = set()
for num,(xx,D,ff) in enumerate(lines,1):
    X,F = tuple(map(int,xx)),tuple(map(int,ff))
    slope = [sum(X[i] for i in t) for t in trip]
    ks = {abs(x-y) for x,y in combinations(slope,2) if x!=y}
    assert max(ks)<23 and gcd(23,D)==1

    # Every exceptional ternary equality implies D*k*y=0. Parameter
    # 1/23 realizes the generic pattern; the extra denominators simply
    # allow the same exact signature to use a smaller representative.
    den = {D*k for k in ks} | set(range(1,24))
    params = {(a//gcd(a,q),q//gcd(a,q)) for q in den for a in range(q)}
    reps = {}
    for a,q in params:
        n = lcm(D,q)
        C = tuple((f*(n//D)+a*x*(n//q))%n for x,f in zip(X,F))
        g = gcd(n,*C)
        n,C = n//g,tuple(c//g for c in C)
        if len(set(C))!=7:
            continue
        labels = {}
        sig = bytes(labels.setdefault((C[i]+C[j]+C[k])%n,len(labels))
                    for i,j,k in trip)
        if sig not in reps or (n,C)<reps[sig]:
            reps[sig] = (n,C)
    sigcounts.append(len(reps))
    for n,C in reps.values():
        tag = (n,aff(n,C))
        if tag in cache:
            continue
        cols = code(*tag)
        if cols is not None:
            cache[tag] = "independently rank-verified"
        elif n<=22 and min(n-7,7)>=4:
            cache[tag] = "exact turns 1-2"
        else:
            cache[tag] = "unresolved"
            unresolved.add(tag)
    print("line",num,"labeled_ternary_types",len(reps),"representative_orders",
          sorted({n for n,C in reps.values()}),"cumulative_affine_reps",len(cache),
          flush=True)

print("line_type_counts",sigcounts,"affine_reps_by_certificate",dict(Counter(cache.values())),
      "unresolved",sorted(unresolved),
      "ALL_13_LINES_ALPHA_128_OPT_SURPLUS_0" if not unresolved else "NOT_CLOSED",
      flush=True)
```
