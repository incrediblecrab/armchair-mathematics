```python
from itertools import product
from collections import Counter, defaultdict
from functools import lru_cache

# A disconnected instance necessarily splits 2+2 rows: no single odd
# row can be perfectly matched internally. Contract the two row traces
# in each component and convolve their exact signed supports.
@lru_cache(None)
def rowwords(n):
    return tuple(sorted((x for x in product((0,1), repeat=n)
                         if all(not (x[i-1] == x[i] == x[(i+1)%n]) for i in range(n))),
                        key=lambda x: (sum(a == b for a,b in zip(x,x[1:]+x[:1])), x)))

def pair_search(n):
    C = tuple(range(n))
    xs = rowwords(n)
    W = len(xs)
    ALL = (1 << W**2)-1
    block = (1 << W)-1
    repeat = ALL//block
    def lift(s, ts):
        if s == 0:
            return sum(block << (W*t) for t in ts)
        return sum(1 << t for t in ts)*repeat
    ds = [2*sum(x)-n for x in xs]
    us = [tuple(x[i] in (x[i-1], x[(i+1)%n]) for i in C) for x in xs]
    weight = defaultdict(int)
    for d in set(ds):
        for e in set(ds):
            if d+e >= 0:
                weight[d+e] |= (lift(0,(t for t in range(W) if ds[t]==d)) &
                                lift(1,(t for t in range(W) if ds[t]==e)))
    weight = sorted(weight.items())
    spin = [[lift(s,(t for t in range(W) if xs[t][i])) for i in C] for s in (0,1)]
    busy = [[lift(s,(t for t in range(W) if us[t][i])) for i in C] for s in (0,1)]
    good = {(i,j):(spin[0][i]^spin[1][j]) | (ALL ^ (busy[0][i]|busy[1][j]))
            for i in C for j in C if (i-j)%n in (0,1,2,n-2,n-1)}

    profiles = []
    def tile(free, E):
        if free:
            i = min(free)
            rest = free-{i}
            tile(rest,E)
            for j in {(i-2)%n,(i+2)%n} & rest:
                tile(rest-{j}, E+((i,j),))
        else:
            ports = tuple(sorted(set(C)-{i for ij in E for i in ij}))
            ts = [t for t,x in enumerate(xs) if all(x[i]!=x[j] or not (us[t][i] or us[t][j])
                                                    for i,j in E)]
            profiles.append((E,ports,lift(0,ts),lift(1,ts)))
    tile(set(C),())
    seen = set()
    hist = Counter()
    nozero = []
    for A,U,ga,_ in profiles:
        if n == 5:
            mass = 1  # Retain actual labeled exceptional templates.
        else:
            if A in seen: continue
            orbit = {tuple(sorted(tuple(sorted(((a+s*i)%n,(a+s*j)%n))) for i,j in A))
                     for a in C for s in (-1,1)}
            seen.update(orbit)
            mass = len(orbit)
        for B,V,_,gb in profiles:
            if len(U)!=len(V): continue
            opts = {i: tuple(j for j in V if (i,j) in good) for i in U}
            I = sorted(U,key=lambda i:len(opts[i]))
            cross = []
            def visit(p, free, g):
                if p == len(I):
                    pos = tuple(d for d,m in weight if g & m)
                    hist[pos] += mass
                    if n == 5 and 0 not in pos:
                        nozero.append(A+tuple((n+i,n+j) for i,j in B)+tuple(cross))
                    return
                i = I[p]
                for j in opts[i]:
                    if free & (1<<j):
                        cross.append((i,n+j))
                        visit(p+1,free^(1<<j),g & good[i,j])
                        cross.pop()
            visit(0,sum(1<<j for j in V),ga & gb)
    full = Counter()
    for ps,a in hist.items():
        P = set(ps) | {-d for d in ps}
        for qs,b in hist.items():
            Q = set(qs) | {-d for d in qs}
            full[tuple(sorted({p+q for p in P for q in Q}))] += 3*a*b
    opt = Counter()
    for sup,m in full.items(): opt[min(map(abs,sup),default=999)] += m
    print("n",n,"one labeled row-pair by exact nonnegative support",dict(sorted(hist.items())),
          "all disconnected four-row matchings by min |D|",dict(opt),flush=True)
    return hist,nozero,opt

h,exceptions,opt5 = pair_search(5)
assert sum(opt5.values()) == 3*sum(h.values())**2
print("n=5 disconnected nonbisections vs previously exhaustive all-graph total:",
      opt5[2],6600,flush=True)
for n in (7,9):
    pair_search(n)

# Extend the n=5 experiment to *all* matchings of period five, for every
# odd multiple of five. Each base edge has a unique displacement in [-2,2].
# A balanced base coloring repeats. For the only potentially problematic
# row pairs, find balanced closed transfer walks of lengths 10 and 15 at
# the SAME four-column state, so they concatenate for all 15+10k.
def lifted(M,n):
    assert n%5 == 0
    E = []
    for a,b in M:
        r,i = divmod(a,5)
        s,j = divmod(b,5)
        delta = (j-i+2)%5-2
        for k in range(i,n,5):
            E.append((r*n+k,s*n+(k+delta)%n))
    assert sorted(v for e in E for v in e) == list(range(2*n))
    return E

def verify(M,x,y):
    n = len(x)
    z = x+y
    edges = lifted(M,n)+[(r*n+i,r*n+(i+1)%n) for r in (0,1) for i in range(n)]
    same = [0]*(2*n)
    for a,b in edges:
        if z[a]==z[b]:
            same[a] += 1
            same[b] += 1
    return sum(z)==n and max(same)<=1

def loops(M,n,states=None):
    W = rowwords(n)
    E = lifted(M,n)
    U = {x:tuple(x[i] in (x[i-1],x[(i+1)%n]) for i in range(n)) for x in W}
    def internal(x,r):
        return all(x[i%n]!=x[j%n] or not (U[x][i%n] or U[x][j%n])
                   for i,j in E if i//n==j//n==r)
    X = [x for x in W if internal(x,0)]
    Y = defaultdict(list)
    for y in W:
        if internal(y,1): Y[sum(y)].append(y)
    cross = [(i,j-n) for i,j in E if i<n<=j]
    out = {}
    for x in X:
        for y in Y[n-sum(x)]:
            st = (x[:4],y[:4])
            if st in out or (states is not None and st not in states): continue
            if all(x[i]!=y[j] or not (U[x][i] or U[y][j]) for i,j in cross):
                assert verify(M,x,y)
                out[st] = (x,y)
                if states is not None: return out
    return out

proved = 0
example = None
for M in exceptions:
    ten = loops(M,10)
    fifteen = loops(M,15,ten)
    if not fifteen:
        print("no shared 10/15 balanced state found for",M,flush=True)
        continue
    st, (x,y) = next(iter(fifteen.items()))
    a,b = ten[st]
    assert verify(M,x+a,y+b) and verify(M,x+a+a,y+b+b)
    proved += 1
    if all((i,5+(2*i)%5) in M for i in range(5)):
        example = tuple(''.join(map(str,w)) for w in (a,b,x,y))
print("nonbalanced two-row base templates:",len(exceptions),
      "with common-state balanced 10/15 loops:",proved,
      "exactly Petersen permutations:",
      {tuple(sorted(M)) for M in exceptions} ==
      {tuple((i,5+(s*i+a)%5) for i in range(5)) for s in (-2,2) for a in range(5)})
print("seam certificate for row-0 column i matched to row-1 column i+delta,"
      " delta=(2*(i%5)-(i%5)+2)%5-2: (two length-10 rows, two length-15 rows)",example)
if opt5[2]==6600 and not any(k>2 for k in opt5) and proved==len(exceptions):
    print("All 222306075 period-five templates certified: for EVERY n=15+10k, k>=0,"
          " their four-row lifts have a strict bisection.")
```
