```python
from functools import cache, lru_cache
from math import comb
from time import monotonic

# Finish the missing case at n=97: BOTH profiles have at least two
# positive steps, with no restriction on widths, caps, or gaps.
start = monotonic()
a = 48
P = 32
n = 97

@cache
def T(d, k):
    return sum(comb(d, j) for j in range(max(k, 0), d+1))

def kat(d):
    if d < 16:
        return 0
    free = (d-16) % 2
    return (1 << free)*T(d-free, (d-free+16)//2)

B = max(kat(d)*kat(n-d) for d in range(n+1))

def profile(m, hs):
    return tuple(sum((k >= h) - (m-k >= h) for h in hs) for k in range(m+1))

def direct(f, g):
    D, zx, hs = f
    A, zy, js = g
    F, G = profile(D+zx, hs), profile(A+zy, js)
    return sum(comb(A,i)*comb(D,j)*T(a-A,P-i-F[j+zx*e])
               * T(a-D,P-D+j-G[A-i+zy*(1-e)])
               for e in (0,1) for i in range(A+1) for j in range(D+1))

seed = (48, 1, (48,49))
best = direct(seed,seed)
witness = (seed,seed)
print("B, initial attained N-B:", B, best-B, flush=True)

W = 99
offset = 1 << n
mask = (1 << W)-1

@cache
def packed(A,z,e,u):
    m = A+z
    cumulative = [0]
    for k in range(A+1):
        cumulative.append(cumulative[-1]+comb(A,k)*T(a-A,P-u-A+k))
    def le(k):
        return cumulative[min(A+1,max(0,k+1))]
    pos = neg = 0
    for h in range(m,(m+1)//2,-1):
        pos = (pos << W) + cumulative[-1]-le(h-1-z*(1-e))
        neg = (neg << W) + le(m-h-z*(1-e))
    return pos,neg

@cache
def hist(A,z):
    return tuple(tuple(tuple(packed(A,z,e,u)[side] for u in range(-24,25))
                       for side in (0,1)) for e in (0,1))

@cache
def unit(K):
    return sum(offset << (W*j) for j in range(K))

@cache
def marked(d,y):
    return tuple((k,comb(d,k)*comb(a-d,y-d+k))
                 for k in range(d+1) if 0 <= y-d+k <= a-d)

@lru_cache(maxsize=384)
def distribution(d,z,F):
    rows = []
    base = 0
    for e in (0,1):
        for y in range(a+1):
            row = {}
            for k,c in marked(d,y):
                u = F[k+z*e]
                row[u] = row.get(u,0)+c
            if y >= P:
                base += sum(c*T(a,P-u) for u,c in row.items())
            rows.append(tuple((u+24,c) for u,c in row.items()))
    return rows,base

def response(A,z,data,trace=False):
    rows,base = data
    m = A+z
    K = m//2
    H = hist(A,z)
    prev = [0]*(K+1)
    if trace:
        paths = [()]*(K+1)
    optimum = -1
    for i in range(1,K+1):
        digits = unit(K)
        for e,(pos,neg) in enumerate(H):
            digits += sum(c*pos[u] for u,c in rows[e*49+P-i])
            if P+i-1 <= a:
                digits -= sum(c*neg[u] for u,c in rows[e*49+P+i-1])
        digits >>= W*(i-1)
        curr = [0]*(K+1)
        if trace:
            newpaths = [()]*(K+1)
        for t in range(i,K+1):
            score = prev[t-1]+(digits & mask)-offset
            digits >>= W
            if t == i or score > curr[t-1]:
                curr[t] = score
                if trace:
                    newpaths[t] = paths[t-1]+((m+1)//2+t,)
            else:
                curr[t] = curr[t-1]
                if trace:
                    newpaths[t] = newpaths[t-1]
        prev = curr
        if trace:
            paths = newpaths
        if i >= 2 and base+curr[K] > optimum:
            optimum = base+curr[K]
            if trace:
                winning = paths[K]
    return (optimum,winning) if trace else optimum

widths = sorted(((d,z) for d in range(49) for z in (0,1) if d+z >= 4),
                key=lambda w:(sum(w),w),reverse=True)
def count(w):
    K = sum(w)//2
    return (1 << K)-1-K

total = sum(map(count,widths))**2
covered = bound_calls = exact_calls = 0

class Budget(Exception):
    pass
class Win(Exception):
    pass

def search(d,z,A,zy,hs,mult):
    global best,witness,covered,bound_calls,exact_calls
    if monotonic()-start > 268:
        raise Budget
    m = d+z
    last = hs[-1] if hs else (m+1)//2
    room = m-last
    need = max(0,2-len(hs))
    if room < need:
        return
    ways = (1 << room)-sum(comb(room,i) for i in range(need))
    scale = mult*count((A,zy))
    F = profile(m,hs)
    # Any continuation can earn at most ALL remaining positive steps.
    # It must incur at least the reflected penalties of the `need`
    # latest possible steps. This pointwise upper envelope need not
    # itself be valid; it is used only to prune, never as a witness.
    U = tuple(F[k]+max(0,k-last)-max(0,need-k) for k in range(m+1))
    data = distribution(d,z,U)
    bound_calls += 1
    ub = response(A,zy,data)
    if ub <= best:
        covered += ways*scale
        return

    if ways == 1 or len(hs) >= 2:
        actual = hs+tuple(range(last+1,m+1)) if ways == 1 else hs
        trueF = profile(m,actual)
        realdata = distribution(d,z,trueF)
        exact_calls += 1
        val = ub if trueF == U else response(A,zy,realdata)
        if val > best:
            val2,js = response(A,zy,realdata,True)
            f,g = (d,z,actual),(A,zy,js)
            assert direct(f,g) == val == val2
            best,witness = val,(f,g)
            print("Improved feasible N, N-B, gates:",best,best-B,witness,flush=True)
            if best > B:
                raise Win
        covered += scale
        if ways == 1:
            return

    for nxt in range(m-max(0,need-1),last,-1):
        search(d,z,A,zy,hs+(nxt,),mult)

try:
    # Take the narrower width first; complementing and exchanging blocks
    # accounts for the opposite orientation. Same-width pairs are ordered.
    for i,(d,z) in enumerate(widths):
        for j in range(i+1):
            A,zy = widths[j]
            search(d,z,A,zy,(),1 if i == j else 2)
    assert covered == total
    print("EXHAUSTIVE for both caps >=2.")
except Budget:
    print("PARTIAL: time budget.")
except Win:
    print("COUNTEREXAMPLE.")
print("Certified ordered representations / total:",covered,total)
print("Envelope optimizations, exact fallback optimizations:",bound_calls,exact_calls)
print("Best attained N, N-B, gates:",best,best-B,witness)
```
