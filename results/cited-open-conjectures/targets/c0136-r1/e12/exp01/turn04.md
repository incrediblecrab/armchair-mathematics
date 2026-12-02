```python
from collections import Counter
from functools import lru_cache
from math import comb, isqrt
from time import monotonic

def mink(g):
    z = 1
    for p in range(2, 2*g+2):
        if any(p % j == 0 for j in range(2, isqrt(p)+1)):
            continue
        d = p-1
        while d <= 2*g:
            z *= p**(2*g//d)
            d *= p
    return z

T = [mink(g) for g in range(52)]
R = [[T[g]//(T[h]*T[g-h]) for h in range(g+1)] for g in range(52)]
step = [0]+[T[g]//T[g-1] for g in range(1,52)]
C = [[comb(m,i) for i in range(m+1)] for m in range(150)]

def strip5(x):
    k = 0
    while x % 5 == 0:
        k += 1
        x //= 5
    return k,x

t,tu = strip5(T[51])
inv = pow(tu,-1,125)
def sig(x):
    if not x:
        return None,0
    v,u = strip5(x)
    return t-v, u*inv%125

def families(r,w,lo=3):
    if r == 0:
        if w == 0:
            yield ()
        return
    if r == 1:
        if w+1 >= lo:
            yield (w+1,)
        return
    for d in range(lo,w//r+2):
        for A in families(r-1,w-d+1,d):
            yield (d,)+A

@lru_cache(None)
def weights(q,g,m,wa):
    i0 = (q-wa)%3
    return i0, [C[m][i]*R[g][(i+wa+3-q)//3]
                for i in range(i0,m+1,3)]

def separating(q,g,m,parts):
    total = 0
    for wa,k,L,U in parts:
        i,coefs = weights(q,g,m,wa)
        s = 0
        for c in coefs:
            s += L[i]*U[m-i]*c
            i += 3
        total += k*s
    return total

hist = [Counter() for _ in range(4)]
maxima = [None]*4
edge = Counter()
triggers = []
small = {}
states = 0

def fill(A,w,prev):
    global states
    r = len(A)
    v = [0]*(150-w)
    states += len(v)
    lower = []
    for d,k in Counter(A).items():
        j = A.index(d)
        if d == 3:
            lower.append((k,small[A[:j]+A[j+1:]],1))
        else:
            B = A[:j]+(d-1,)+A[j+1:]
            lower.append((k,(prev if r==3 else small)[B],0))

    # Hold the first exceptional marking on the right, and double by
    # symmetry. Identical exceptional markings remain labelled.
    masks = Counter()
    for mask in range(0,1<<r,2 if r else 1):
        B = tuple(d for j,d in enumerate(A) if mask>>j&1)
        D = tuple(d for j,d in enumerate(A) if not (mask>>j&1))
        masks[B,D] += 2 if r else 1
    parts = [(sum(d-1 for d in B),k,v if B==A else small[B],
              v if D==A else small[D]) for (B,D),k in masks.items()]

    # v[m] = T_{2g} <tau_0^q tau_2^m prod_A tau_d>.
    # Dimension fixes q in {1,2,3}; smaller exceptional weight and
    # smaller m in this same family have already been computed.
    for m in range(len(v)):
        W = w+m
        q = (W-1)%3+1
        g = (W+3-q)//3
        if W == 0:
            v[m] = 1
            continue
        # For q=1, string-reduce the genus-(g-1), four-zero KdV term.
        h,z = (g-1,4) if q==1 else (g,q)
        n = z+m+r
        x = m*(2*h+n-4)*v[m-1] if m else 0
        for k,L,j in lower:
            x += k*L[m+j]
        if q == 1:
            num = step[g]*x+6*separating(2,g,m,parts)
            x,rem = divmod(num,12*(2*g-1+m+r))
            assert rem == 0
        v[m] = x

    control = A == (125,)
    if control or all(d%5 in (1,2) for d in A):
        m = 149-w
        H = step[51]*v[m]
        S = separating(1,51,m,parts)
        e,u = sig(H+S)
        if control:
            assert sig(H) == (25,57)
            print("unfiltered control m=25,A=(125,): H,S,H+S",
                  sig(H),sig(S),(e,u),flush=True)
        else:
            hist[r][max(0,e)] += 1
            if maxima[r] is None or e>maxima[r][0]:
                maxima[r] = (e,m,A,u,sig(H),sig(S))
            eh,es = sig(H)[0],sig(S)[0]
            if eh>=24 or (es is not None and es>=24):
                edge[r,eh,es,e] += 1
            if e>=25:
                triggers.append((m,A,e,u))
                print("TRIGGER",triggers[-1],flush=True)
    return v

start = monotonic()
for r in range(4):
    prev = {}
    for w in range(2*r,150):
        weights.cache_clear()
        current = {}
        for A in families(r,w):
            v = fill(A,w,prev)
            if r==3:
                current[A] = v
            else:
                small[A] = v
        prev = current
        if r==3 and w%30==0:
            print("three-exception weight",w,"seconds",round(monotonic()-start,1),flush=True)
    print("r",r,"exponent counts",sorted(hist[r].items()),
          "max (e,m,A,unit mod 125,Hsig,Ssig)",maxima[r],flush=True)

assert [sum(h.values()) for h in hist] == [1,58,826,5270]
assert [hist[r][24] for r in range(3)] == [0,1,34]
print("near threshold (r,eH,eS,eSum):count",sorted(edge.items(),key=str))
print("states",states,"seconds",round(monotonic()-start,1),"triggers",len(triggers),triggers[:25])
```
