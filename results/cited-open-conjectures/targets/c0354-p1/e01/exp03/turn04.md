```python
from functools import cache
from math import comb
from time import monotonic

# Keep (n,p,q) fixed, but no longer assume the private split is optimal.
# Certify whether ANY unequal split can improve even the previously
# attained best count with two multilevel gates on the balanced split.
n, p, q = 97, 16, 16
start = monotonic()

@cache
def T(d,k):
    return sum(comb(d,j) for j in range(max(k,0),d+1))

def kat(d,t):
    if d < t:
        return 0
    z = (d-t)%2
    return (1 << z)*T(d-z,(d-z+t)//2)

B = max(kat(d,p)*kat(n-d,q) for d in range(n+1))
target = B-227671411523388
W = n+2
offset = 1 << n
mask = (1 << W)-1

def profile(m,hs):
    return tuple(sum((k >= h)-(m-k >= h) for h in hs) for k in range(m+1))

def widths(v):
    # Keep one canonical representation of the identically zero function.
    return [(0,0)]+[(d,z) for d in range(v,-1,-1) for z in (1,0) if d+z>=2]

def num(w):
    return (1 << (sum(w)//2))-1 if w != (0,0) else 1

class Stop(Exception):
    pass

def split(a,b):
    P,Q = (a+p)//2,(b+q)//2
    wx,wy = widths(b),widths(a)
    total = sum(map(num,wx))*sum(map(num,wy))
    covered = opts = 0
    best_found = 2*T(a,P)*T(b,Q)
    assert best_found <= target

    @cache
    def mark(d,y):
        return tuple((k,comb(d,k)*comb(b-d,y-d+k))
                     for k in range(d+1) if 0<=y-d+k<=b-d)

    @cache
    def hist(A,z,e,u):
        # Counts of allowed X for each pair of reflected gate thresholds.
        m = A+z
        t = [0]
        for k in range(A+1):
            t.append(t[-1]+comb(A,k)*T(a-A,P-u-A+k))
        sh = z*(1-e)
        pos = neg = 0
        for h in range(m,(m+1)//2,-1):
            pos = (pos << W) + t[-1]-t[min(A+1,max(0,h-sh))]
            neg = (neg << W) + t[min(A+1,max(0,m-h-sh+1))]
        return pos,neg

    @cache
    def ones(K):
        return sum(offset << (W*j) for j in range(K))

    def distribution(d,z,F):
        rows = []
        base = 0
        for e in (0,1):
            for y in range(b+1):
                row = {}
                for k,c in mark(d,y):
                    u = F[k+z*e]
                    row[u] = row.get(u,0)+c
                rows.append(tuple(row.items()))
                if y>=Q:
                    base += sum(c*T(a,P-u) for u,c in row.items())
        return rows,base,tuple(set(F))

    def response(w,data,trace=False):
        nonlocal opts
        opts += 1
        rows,base,us = data
        A,z = w
        if w == (0,0):
            return (base,()) if trace else base
        m = A+z
        K = m//2
        # The zero gate is represented separately. Caps > Q may be
        # discarded: deleting their last threshold loses no sets, since
        # the corresponding added Y level has negative cardinality.
        H = [{u:hist(A,z,e,u) for u in us} for e in (0,1)]
        prev = [0]*(K+1)
        if trace:
            paths = [()]*(K+1)
        opt = -1
        for i in range(1,min(K,Q)+1):
            digits = ones(K)
            for e,hist_e in enumerate(H):
                digits += sum(c*hist_e[u][0] for u,c in rows[e*(b+1)+Q-i])
                if Q+i-1 <= b:
                    digits -= sum(c*hist_e[u][1] for u,c in rows[e*(b+1)+Q+i-1])
            digits >>= W*(i-1)
            cur = [0]*(K+1)
            if trace:
                newpaths = [()]*(K+1)
            for t in range(i,K+1):
                v = prev[t-1]+(digits & mask)-offset
                digits >>= W
                if t==i or v>cur[t-1]:
                    cur[t] = v
                    if trace:
                        newpaths[t] = paths[t-1]+((m+1)//2+t,)
                else:
                    cur[t] = cur[t-1]
                    if trace:
                        newpaths[t] = newpaths[t-1]
            prev = cur
            if trace:
                paths = newpaths
            if base+cur[K]>opt:
                opt = base+cur[K]
                if trace:
                    win = paths[K]
        return (opt,win) if trace else opt

    def direct(d,z,hs,A,zy,js):
        f,g = profile(d+z,hs),profile(A+zy,js)
        return sum(comb(A,i)*comb(d,j)*T(a-A,P-i-f[j+z*e])
                   *T(b-d,Q-d+j-g[A-i+zy*(1-e)])
                   for i in range(A+1) for j in range(d+1) for e in (0,1))

    def tree(d,z,hs,active):
        nonlocal covered,best_found
        if monotonic()-start > 268:
            raise TimeoutError
        m = d+z
        last = hs[-1] if hs else (m+1)//2
        need = int(not hs and (d,z)!=(0,0))
        ways = (1 << (m-last))-need
        F = profile(m,hs)
        U = tuple(u+max(0,k-last)-max(0,need-k) for k,u in enumerate(F))
        data = distribution(d,z,U)
        live = []
        for w in active:
            if response(w,data) <= target:
                covered += ways*num(w)
            else:
                live.append(w)
        if not live:
            return
        if not need:
            exact = data if U==F else distribution(d,z,F)
            for w in live:
                N = response(w,exact)
                best_found = max(best_found,N)
                if N>target:
                    N2,js = response(w,exact,True)
                    assert N2==N==direct(d,z,hs,*w,js)
                    print("ABOVE TARGET",a,b,(d,z,hs),(*w,js),N,N-B,flush=True)
                    raise Stop
                covered += num(w)
        for t in range(m,last,-1):
            tree(d,z,hs+(t,),live)

    try:
        for d,z in wx:
            tree(d,z,(),wy)
    except TimeoutError:
        print("PARTIAL split",a,b,"certified",covered,"of",total,"ordered pairs",flush=True)
        raise
    assert covered==total
    print("CERTIFIED",a,b,"all",total,"ordered pairs have N-B <=",target-B,
          "; ungated N-B",2*T(a,P)*T(b,Q)-B,"; DP calls",opts,flush=True)
    hist.cache_clear()
    return total

print("B, target:",B,target,flush=True)
done = 0
try:
    # Block exchange plus complementation covers the reverse split.
    for b in (46,16,44,18,42,20,40,22,38,24,36,26,34,28,32,30):
        done += split(n-1-b,b)
    print("ALL unequal private splits certified.")
except TimeoutError:
    print("Time budget.")
except Stop:
    print("Inspect the printed exact witness against B itself.")
print("Completed split representation count before block exchange:",done)
```
