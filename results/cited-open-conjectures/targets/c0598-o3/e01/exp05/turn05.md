```python
from functools import lru_cache, reduce
from itertools import product
from operator import or_
from random import Random
from time import monotonic

# Independent, unquotiented check of the two sharp P6-free cases.
for d in (4, 5):
    n = 2**d
    moves = [[y for y in range(n) if (x ^ y).bit_count() in (0, 1, 4)]
             for x in range(n)]
    masks = [sum(1 << y for y in row) for row in moves]
    W = [[(1 << x) | (1 << y) for y in range(n)] for x in range(n)]
    layers = []
    while True:
        layers.append(sum(v.bit_count() for row in W for v in row))
        R = [[(1 << x) | (1 << y) |
              sum(1 << r for r in range(n) if not (masks[r] & ~W[x][y]))
              for y in range(n)] for x in range(n)]
        T = [[reduce(or_, (R[a][y] for a in moves[x])) for y in range(n)]
             for x in range(n)]
        V = [[reduce(or_, (T[x][b] for b in moves[y])) for y in range(n)]
             for x in range(n)]
        if W == V:
            break
        W = V
    E = set()
    for x,y in product(range(n), repeat=2):
        if not W[x][y] & 1:  # translate the robber to the zero word
            cols = [2*((x>>i)&1) + ((y>>i)&1) for i in range(d)]
            E.add(tuple(cols.count(a) for a in range(4)))
    assert all(v.bit_count() < n for row in W for v in row)
    print("sharp binary width",d,"raw ordered two-cop attractor sizes",layers,
          "escape histograms [00,01,10,11]",sorted(E),flush=True)

# Extend the complete verdict through k=24. For 13<=k<=24, a P24,
# or a dominating set of size g together with a P_(g+2) when g>10,
# suffices. A timed-out path search is never taken as an absence proof.
K = 24
rng = Random(260103)
began = monotonic()

def bits(s):
    while s:
        x = s & -s
        yield x.bit_length()-1
        s ^= x

def arena(w,q,A,B):
    # A: forbidden distance across parities (also the allowed step).
    # B: forbidden distance at equal index parity.
    n = q**w
    U = (1<<n)-1
    eq = []
    for j in range(w):
        run = q**(w-1-j)
        base = ((1<<run)-1) * (U // ((1<<(q*run))-1))
        eq.append([base << (a*run) for a in range(q)])
    @lru_cache(4096)
    def near(i):
        D = [U]
        for j in reversed(range(w)):
            i,a = divmod(i,q)
            e = eq[j][a]
            D = [(x&e) | (y&~e) for x,y in zip(D+[0],[0]+D)]
        u = sum(D[t] for t in A)
        return u, u if A==B else sum(D[t] for t in B if t<=w)
    return n,U,near

def search(w,q,A,B=None,seconds=3):
    if B is None:
        B = A
    n,U,near = arena(w,q,A,B)
    limit = min(monotonic()+seconds, began+245)
    best = (0,)
    def rec(path,F):
        nonlocal best, budget
        budget -= 1
        if len(path)>len(best):
            best = path
        if len(path)==K:
            return True
        i = path[-1]
        p = len(path)%2
        cross,same = near(i)
        cand = cross & F[p]
        if not cand:
            return False
        rest = list(F)
        rest[p] &= ~(cross | (1<<i))
        rest[1-p] &= ~(same | (1<<i))
        vs = list(bits(cand))
        if len(vs)>12:
            vs = rng.sample(vs,12)
        rng.shuffle(vs)
        if rng.randrange(4):
            vs.sort(key=lambda v:(near(v)[0] & rest[1-p]).bit_count(),
                    reverse=rng.randrange(5)==0)
        for v in vs:
            if rec(path+(v,),rest):
                return True
            if budget<=0:
                break
        return False

    while monotonic()<limit:
        budget = 120
        if rec((0,),(U,U)):
            break
    def digits(i):
        out = []
        for _ in range(w):
            i,a = divmod(i,q)
            out.append(a)
        return tuple(reversed(out))
    words = [digits(i) for i in best]
    for j,y in enumerate(words):
        for i,x in enumerate(words[:j]):
            h = sum(a!=b for a,b in zip(x,y))
            assert h>0 and ((h in (A if (j-i)%2 else B)) == (j-i==1))
    near.cache_clear()
    return words

def show(words):
    return " ".join("".join(format(a,"x") for a in x) for x in words)

def dom(w,q,A,target):
    n,U,near = arena(w,q,A,A)
    closed = [near(i)[0] | (1<<i) for i in range(n)]
    near.cache_clear()
    best = None
    for _ in range(60):
        S,rem = [],U
        while rem and len(S)<target:
            gains = [(rem&x).bit_count() for x in closed]
            z = max(gains)
            i = rng.choice([j for j,v in enumerate(gains) if v==z])
            S.append(i)
            rem &= ~closed[i]
        if not rem:
            assert reduce(or_,(closed[i] for i in S))==U
            best = S
            break
        if monotonic()>began+248:
            break
    return best

unit = search(6,2,(1,),seconds=10)
print("binary unit width 6",len(unit),show(unit),flush=True)
# For s>6 pad this unit-distance path; for exact-half d>=7 append
# d-1 alternating marker bits and d-5 constant bits. Odd gaps then
# have distance d-1+h, even gaps have distance h<=6.
print("unit path covers {1,s} at s>=7 and exact-half at d>=7 up to",len(unit),flush=True)

for s in range(2,7):
    frontier = []
    holes = []
    def test(d,q):
        A = (1,s)
        if q**d>18000 or monotonic()>began+240:
            holes.append((d,q,"not searched"))
            return False
        path = search(d,q,A,seconds=3)
        if len(path)==K:
            frontier.append((d,q))
            print("P24 (s,d,q)",(s,d,q),show(path),flush=True)
            return True
        g = dom(d,q,A,max(10,len(path)-2))
        if g is None:
            holes.append((d,q,"path lower bound",len(path)))
        else:
            print("covered point (s,d,q)",(s,d,q),"P",len(path),show(path),
                  "dominating base-q vertex indices",g,flush=True)
        return False

    # At d<=4 all alphabets already have c<=4 except possibly s=d=4,
    # q>=6, where five distinct constant words dominate. Binary d<=6
    # already has c<=4 from the preceding exact game computation.
    for d in range(7,12):
        if test(d,2):
            break
    binary_threshold = min((d for d,q in frontier if q==2),default=None)
    end = binary_threshold if binary_threshold else 12
    if not binary_threshold:
        holes.append(("no binary threshold",))
    for d in range(max(5,s),end):
        upper = min((qq for dd,qq in frontier if dd<=d),default=13)
        # q>=13 already has P24 on two active coordinates for s>=3
        # (a rook staircase), or on three for s=2 (aab staircase).
        for q in range(3,upper):
            if test(d,q):
                break
            if q**d>18000:
                if q+1<upper:
                    holes.append((d,"unsearched q interval",q+1,upper-1))
                break
    print("s",s,"P24 frontier",frontier,"uncovered",holes,flush=True)

# First try d=2 directly. At larger d lift a base path on 2b
# coordinates by appending d-b alternating bits and d-b zeros.
# Cross-parity distances increase by d-b; same-parity distances do not.
for d in range(2,7):
    for q in range(3,13):
        if monotonic()>began+245:
            print("exact-half time limit at",d,q,flush=True)
            break
        longest = []
        found = False
        for b in range(2,min(d,4)+1):
            if q**(2*b)>18000:
                continue
            path = search(2*b,q,(b,),(d,),seconds=3)
            if len(path)>len(longest):
                longest = path
            if len(path)==K:
                print("exact-half P24 d,q>=,base",d,q,b,show(path),flush=True)
                found = True
                break
        if found:
            break
        if d==2 and q==3:
            print("exact-half d=2 q=3: known exact c=3",flush=True)
        elif q**(2*d)<=18000:
            g = dom(2*d,q,(d,),max(10,len(longest)-2))
            print("exact-half point",d,q,"lifted path",show(longest),
                  "dominating set or None",g,flush=True)
        else:
            print("exact-half uncovered point",d,q,"path lower bound",len(longest),flush=True)
print("elapsed",round(monotonic()-began),flush=True)
```
