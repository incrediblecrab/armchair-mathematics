```python
from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations
from math import comb
from shutil import which

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def edge(A, u, v):
    A[u] |= 1 << v
    A[v] |= 1 << u

def p4(A, V):
    for u in bits(V):
        for v in bits(A[u] & V & ~((2 << u) - 1)):
            a = A[u] & V & ~(1 << v)
            b = A[v] & V & ~(1 << u)
            if a and b and (a | b).bit_count() >= 2:
                return True
    return False

def target(A):
    for C in combinations(range(len(A)), 4):
        if all(A[u] >> v & 1 for u, v in combinations(C, 2)):
            a, b, c, d = C
            if p4(A, A[a] & A[b] & A[c] & A[d]):
                return True
    return False

# h denotes the star of order h (including an isolate); -3 denotes K3.
def types(n, cutoff):
    T = [1, 2, 3, -3] + list(range(4, cutoff + 1))
    def rec(rem, start, prefix):
        if not rem:
            yield prefix
        for j in range(start, len(T)):
            if abs(T[j]) <= rem:
                yield from rec(rem - abs(T[j]), j, prefix + (T[j],))
    return list(rec(n, 0, ()))

def plain(parts):
    A = [0] * sum(map(abs, parts))
    i = 0
    for h in parts:
        for j in range(1, abs(h)):
            edge(A, i, i+j)
        if h == -3:
            edge(A, i+1, i+2)
        i += abs(h)
    return A

def failed(A, test):
    assert not test(A)
    out = []
    for u, v in combinations(range(len(A)), 2):
        if not A[u] >> v & 1:
            edge(A, u, v)
            if not test(A):
                out.append((u, v))
            A[u] ^= 1 << v
            A[v] ^= 1 << u
    return out

bench = []
for parts in types(13, 13):
    A = plain(parts)
    e = sum(a.bit_count() for a in A)//2
    if e <= 8 and not failed(A, lambda B: p4(B, (1 << 13)-1)):
        bench.append((e, parts))
print("P4-saturated link types of order 13 with <=8 edges:", bench)
A = [0]*4 + [a << 4 for a in plain((-3,2,2,2,2,2))]
for u in range(4):
    for v in range(u+1,17):
        edge(A,u,v)
print("join positive control: edges, missing, unrepaired:",
      sum(a.bit_count() for a in A)//2, comb(17,2)-66, len(failed(A,target)))

def cores(r):
    # X is labelled. Sort the four C labels and quotient by permutations of X.
    full = (1 << r)-1
    xp = list(combinations(range(r), 2))
    maps = []
    for pi in permutations(range(r)):
        f = [sum(1 << pi[i] for i in bits(m)) for m in range(1 << r)]
        g = [sum(1 << xp.index(tuple(sorted((pi[xp[i][0]],pi[xp[i][1]]))))
                 for i in bits(m)) for m in range(1 << len(xp))]
        maps.append((f,g))
    for c in combinations_with_replacement(range(full), 4):
        if any(all(m >> i & 1 for m in c) for i in range(r)):
            continue
        for z in range(1 << len(xp)):
            if any((tuple(sorted(f[m] for m in c)),g[z]) < (c,z) for f,g in maps):
                continue
            B = [0]*(4+r)
            for u,v in combinations(range(4),2):
                edge(B,u,v)
            for u,m in enumerate(c):
                for i in bits(m):
                    edge(B,u,4+i)
            for j in bits(z):
                u,v = xp[j]
                edge(B,4+u,4+v)
            yield B, sum(m.bit_count() for m in c)+z.bit_count()

def decorations(r,h,l):
    M = range(1 << r)
    n = abs(h)
    base = plain((h,))
    if h in (1,2,-3):
        it = combinations_with_replacement(M, n)
    else:
        it = ((a,)+t for a in M for t in combinations_with_replacement(M,n-1))
    for lab in it:
        if n == l and any(base[v].bit_count()==l-1 and lab[v]==(1<<r)-1
                          for v in range(n)):
            continue
        cost = sum(a.bit_count() for a in lab) + sum(a.bit_count() for a in base)//2
        # For a missing xv, any common clique lies inside the core plus this
        # component. Index the possible 0,1,2 link vertices of that clique.
        demands = []
        for v,m in enumerate(lab):
            for x in bits(((1<<r)-1)^m):
                nb = [w for w in bits(base[v]) if lab[w] >> x & 1]
                singles = tuple({m & lab[w] for w in nb})
                doubles = tuple({m & lab[w] & lab[y] for w,y in combinations(nb,2)
                                 if base[w] >> y & 1})
                demands.append((x,m,singles,doubles))
        yield cost, demands

for r,cutoff in [(2,11),(3,3)]:
    l = 13-r
    parts_list = types(l,cutoff)
    hs = sorted(set(h for P in parts_list for h in P))
    opts = {h:list(decorations(r,h,l)) for h in hs}
    lower = dict.fromkeys(parts_list, 1000)
    ncores = total = 0
    for B,xcost in cores(r):
        ncores += 1
        cap = 65-6-4*l-xcost
        full = (1<<len(B))-1
        omega = [0]*(full+1)
        for mask in range(1,full+1):
            v = (mask & -mask).bit_length()-1
            rest = mask ^ (1<<v)
            omega[mask] = max(omega[rest], 1+omega[rest & B[v]])
        W = [[omega[B[4+x] & (15 | (s<<4))] for s in range(1<<r)]
             for x in range(r)]
        local = {}
        multiplicities = Counter()
        cache = {}
        for h in hs:
            best = {}
            for cost,demands in opts[h]:
                if cost > cap:
                    continue
                multiplicities[abs(h),cost] += 1
                holes = 0
                for d in demands:
                    if d not in cache:
                        x,m,S,D = d
                        w = W[x]
                        cache[d] = (w[m] < 4 and all(w[s]<3 for s in S)
                                    and all(w[s]<2 for s in D))
                    holes += cache[d]
                best[cost] = min(best.get(cost,1000),holes)
            local[h] = best
        # Min-plus convolution: independent choices of decorated components.
        prefix = {():{0:0}}
        def dp(P):
            if P not in prefix:
                out = {}
                for i,a in dp(P[:-1]).items():
                    for j,b in local[P[-1]].items():
                        if i+j <= cap and a+b < out.get(i+j,1000):
                            out[i+j] = a+b
                prefix[P] = out
            return prefix[P]
        for P in parts_list:
            lower[P] = min(lower[P], min(dp(P).values(),default=1000))
        # Count multisets of decorations without quotienting by the residual
        # stabilizer of X. These counts measure the raw search size.
        ways = {(0,0):1}
        for (h,c),q in multiplicities.items():
            nex = ways.copy()
            for (v,e),cnt in ways.items():
                maxj = (l-v)//h
                if c:
                    maxj = min(maxj,(cap-e)//c)
                for j in range(1,maxj+1):
                    key = (v+j*h,e+j*c)
                    nex[key] = nex.get(key,0)+cnt*comb(q+j-1,j)
            ways = nex
        total += sum(cnt for (v,e),cnt in ways.items() if v==l)
    print("exceptions, core orbits, link types, budget-feasible decorated hosts:",
          r,ncores,len(parts_list),total)
    print("exact minimum number of X-L nonedges failing the common-K4 test,"
          " grouped by minimum (a lower bound on actual unrepaired pairs):")
    for d in sorted(set(lower.values())):
        print(d, ":", " ".join(",".join("T" if h==-3 else str(h) for h in P)
                                 for P in parts_list if lower[P]==d))
print("native compiler for full repair-score search:", which("c++") or which("g++"))
```
