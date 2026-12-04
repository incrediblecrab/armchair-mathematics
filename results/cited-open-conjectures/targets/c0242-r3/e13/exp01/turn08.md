```python
from math import comb, isqrt
from fractions import Fraction
import numpy as np

n, m = 8281, 8278

def primes(lo, hi):
    return [p for p in range(lo, hi+1)
            if all(p % d for d in range(2, isqrt(p)+1))]

def band(p):
    a, r = divmod(m, p)
    assert a < p and r+3 < p
    return {j*p+i for j in range(a+1) for i in range(r+4)}

def runs(xs):
    ans = []
    for k in sorted(xs):
        if ans and k == ans[-1][1]+1:
            ans[-1] = (ans[-1][0], k)
        else:
            ans.append((k, k))
    return ans

known = set(range(1371)) | set(range(3491, 4791)) | set(range(6911, n+1))
states = [frozenset()]
target = set(range(3310, n-3310+1))

rep = 0x0001000100010001
def pack(v):
    return sum(int(z) << (16*i) for i,z in enumerate(v))

def add(x, y, p):
    z = x+y
    flags = ((z+np.uint64((32768-p)*rep)) & np.uint64(32768*rep)) >> np.uint64(15)
    return z-flags*np.uint64(p)

def subs(keys, p):
    a = np.empty(1 << len(keys), dtype=np.uint64)
    a[0] = 0
    for i,c in enumerate(keys):
        d = 1 << i
        a[d:2*d] = add(a[:d], np.uint64(c), p)
    return a

def buckets(A, B, p):
    ac = (A & np.uint64(65535)).astype(np.int32)
    bc = (B & np.uint64(65535)).astype(np.int32)
    ix = np.argsort(bc, kind="stable").astype(np.int32)
    starts = np.searchsorted(bc[ix], np.arange(p+1)).astype(np.int32)
    ar = np.arange(len(A), dtype=np.int32)
    B = B[ix]
    def get(e):
        v = (e-ac) % p
        begin = starts[v]
        counts = starts[v+1]-begin
        ends = counts.cumsum(dtype=np.int32)
        ai = np.repeat(ar, counts)
        bi = np.arange(len(ai), dtype=np.int32)+(begin+counts-ends)[ai]
        return add(A[ai], B[bi], p), ai.astype(np.int64)+len(A)*ix[bi].astype(np.int64)
    return get

def matches(lk, rk):
    if not len(lk) or not len(rk):
        return
    lp, rp = np.argsort(lk), np.argsort(rk)
    sl, sr = lk[lp], rk[rp]
    pos = np.searchsorted(sl, sr)
    for i in np.flatnonzero(sl[np.minimum(pos, len(sl)-1)] == sr):
        j = int(pos[i])
        while j < len(sl) and sl[j] == sr[i]:
            yield int(lp[j]), int(rp[i])
            j += 1

def join(p, B):
    global known, states
    a,r = divmod(m, p)
    low = [1]
    for i in range(1,r+1):
        low.append(-low[-1]*(r+1-i)*pow(i,-1,p) % p)
    high = [(-1)**j*comb(a,j) % p for j in range(a+1)]
    def coeff(i):
        j,v = divmod(i,p)
        return high[j]*low[v] % p if 0 <= j <= a and v <= r else 0
    ids = sorted(B-known)
    cols = {k:tuple(coeff(k-t) for t in range(4))
            for k in set(ids).union(*(st & B for st in states))}
    g = (len(states)-1).bit_length()
    nl = min(len(ids), (len(ids)+g)//2)
    nr = len(ids)-nl
    pos = [pack(cols[k]) for k in ids[:nl]]
    neg = [pack(tuple(-v % p for v in cols[k])) for k in ids[nl:]]
    off = np.array([pack(tuple(-sum(cols[k][t] for k in st & B) % p
                               for t in range(4))) for st in states], dtype=np.uint64)
    out = []
    def record(ll, rr):
        stid, rm = divmod(int(rr), 1 << nr)
        mask = int(ll) | (rm << nl)
        st = states[stid] | frozenset(k for i,k in enumerate(ids) if mask >> i & 1)
        assert all(sum(cols[k][t] for k in st & B) % p == 0 for t in range(4))
        out.append(st)
    if len(ids)+g <= 40:
        L = subs(pos,p)
        R = add(off[:,None], subs(neg,p)[None,:], p).ravel()
        for i,j in matches(L,R):
            record(i,j)
    else:
        u,v = nl//2, min(nr,(nr+g)//2)
        left = buckets(subs(pos[:u],p), subs(pos[u:],p), p)
        right = buckets(subs(neg[:v],p),
                        add(off[:,None],subs(neg[v:],p)[None,:],p).ravel(), p)
        lc = rc = 0
        for e in range(p):
            lk,li = left(e)
            rk,ri = right(e)
            lc += len(lk)
            rc += len(rk)
            for i,j in matches(lk,rk):
                record(li[i],ri[j])
        assert lc == 1 << nl and rc == len(states)*(1 << nr)
    assert frozenset() in out and len(set(out)) == len(out)
    print(p, "new", len(ids), "input", len(states), "matches", len(out), flush=True)
    states, known = out, known | B

pool = {p:band(p) for p in primes(3307,3490)+primes(6615,6910)}
while not (target <= known and all(st.isdisjoint(target) for st in states)):
    if not pool:
        break
    p = min(pool,key=lambda s:(len(pool[s]-known),-s))
    if len(pool[p]-known)+(len(states)-1).bit_length() > 50:
        print("next costs:", sorted((len(B-known),s) for s,B in pool.items())[:12])
        break
    join(p,pool.pop(p))

possible = (set(range(n+1))-known) | set().union(*states)
folded = {min(k,n-k) for k in possible}
print("assigned:", runs(known), "surviving labels:", len(states))
print("possible folded indices:", runs(folded))
print("target not excluded:", runs(folded & set(range(3310,4141))))
if len(states) <= 16:
    print("labeled supports on assigned indices:", [sorted(st) for st in states])

if folded and max(folded) <= 3309:
    T = max(folded)
    a = n-2*T
    b = Fraction(T*(a+3),(n-T+1)*a)
    Q = Fraction(2,3)
    assert b < Q and Q/2 + Q**4/(1-Q**2)**2 == Fraction(73,75)
    # Exact worst opposing mass without using any holes below T.
    # Each normalized summand increases with t: the binomial ratio increases,
    # and both factors 1+j/(a+2), 1+2j/a increase as a decreases.
    def P(x):
        return (x+a)*(x*x-(a+4)**2)
    w = comb(n,T)
    leading = w*abs(P(a))
    assert leading > 0 and P(-a) == 0
    opposing = 0
    for j in range(1,T+1):
        w, rem = divmod(w*(T-j+1), n-T+j)
        assert rem == 0
        x = a+2*j
        left = (-1)**j * P(x)
        right = -(-1)**j * P(-x)
        assert left*right >= 0
        if left*P(a) < 0:
            assert j == 1 or (j >= 4 and j % 2 == 0)
            opposing += w*(abs(left)+abs(right))
    assert 75*opposing < 73*leading
    print("cubic closes: T =", T, "b(T) =", b,
          "floor(10^9 * exact opposing/leading at T) =", 10**9*opposing//leading,
          "uniform rational bound = 73/75 < 1")
```
