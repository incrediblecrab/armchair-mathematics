```python
from math import comb, factorial, isqrt
from time import monotonic

# Batch the same single sums by coefficient extraction. Write w=y+y^-1-2
# and G=n! Laguerre_n(-w)=sum_t binom(n,t)^2 (n-t)! w^t.
# Since [y^k] w^t/(1-y^-1)=(-1)^(t-k) binom(2t-1,t-k)
# for 1<=k<=t, P[n,k]=sum_{j>=k} [y^j]G whenever 2k>n.
# With v=y-y^-1 and D=y*d/dy, the Laguerre ODE becomes
# v D^2 G+(v^2+2) D G-n v(w+4)G=0. Extract [y^(k+2)].
def counts(n, lo, hi):
    assert n//2 < lo <= hi <= n
    g1, g2, g3, g4 = 1, 0, 0, 0
    p = 1
    values = [p] if hi == n else []
    for k in range(n-1, lo-1, -1):
        num = ((k+1)**2-2*n)*g1 + (2*n-(k+3)**2)*g3 + (k+4+n)*g4
        g, rem = divmod(num, n-k)
        assert rem == 0
        p += g
        if k <= hi:
            assert p > 0
            values.append(p)
        g1, g2, g3, g4 = g, g1, g2, g3
    return values[::-1]

checked = 0
for n in range(1, 81):
    lo = n//2+1
    weights = [comb(n,t)**2*factorial(n-t) for t in range(n+1)]
    for k, p in enumerate(counts(n,lo,n), lo):
        exact = sum((-1)**(t-k)*weights[t]*comb(2*t-1,t-k)
                    for t in range(k,n+1))
        assert p == exact
        checked += 1
print("Laguerre extraction vs direct single sum:", checked, flush=True)

def ceildiv(a,b):
    return -(-a//b)

def search(n):
    R = (n-1).bit_length()+2
    c = 2*n - (isqrt(8*n*n)+1)//2
    w, bits = 12, 512
    while True:
        S = 1 << bits
        base = c-w-R-1
        exact = counts(n,base,c+w+R+1)
        # Each exact integer lies in [l,h]*2^e. This avoids enormous
        # products merely to round a ratio to a few hundred bits.
        top = []
        for a in exact:
            e = max(0,a.bit_length()-bits-40)
            l = a >> e
            top.append((l,l+int(e>0),e))
        U = []
        for (a,A,i),(b,B,j),(d,D,k) in zip(top,top[1:],top[2:]):
            shift = bits+i+k-2*j
            up, down = max(shift,0), max(-shift,0)
            U.append((((a*d)<<up)//((B*B)<<down),
                      ceildiv((A*D)<<up,(b*b)<<down)))
        history, previous = [], None
        falling = True
        for r in range(R+1):
            first = base+1+r
            if max(h for l,h in U) >= S:
                bad = next((i for i,(l,h) in enumerate(U) if l>S),None)
                if bad is None:
                    bits *= 2
                    break
                k = first+bad
                print("Strict negative ratio certificate:", n,k,r+1,U[bad],bits,
                      flush=True)
                values = exact[k-r-1-base:k+r+2-base]
                for _ in range(r):
                    values = [b*b-a*d for a,b,d in zip(values,values[1:],values[2:])]
                a,b,d = values
                z = b*b-a*d
                assert z < 0
                print("Exact three-predecessor rebuild:", [x.bit_length() for x in values],
                      "negative magnitude bits:", (-z).bit_length(), flush=True)
                return False
            start = c-w-first
            band = U[start:start+2*w+1]
            peak = max(range(len(band)),key=lambda i:band[i][0])
            l,h = band[peak]
            if max(band[0][1],band[-1][1]) >= l:
                w *= 2
                break
            if any(H>=l for i,(L,H) in enumerate(band) if i!=peak):
                bits *= 2
                break
            if previous is not None:
                falling &= all(H<L0 for (L,H),(L0,H0) in zip(band,previous))
            previous = band
            history.append((c-w+peak,l,h))
            if r < R:
                U = [(b*b*(S-A)*(S-D)//(S*(S-b)**2),
                      ceildiv(B*B*(S-a)*(S-d),S*(S-B)**2))
                     for (a,A),(b,B),(d,D) in zip(U,U[1:],U[2:])]
        else:
            stop = next((r for r,(k,l,h) in enumerate(history) if 3*h <= S),None)
            assert all(3*l>S for k,l,h in history[:stop])
            moves = [(r,k) for r,(k,l,h) in enumerate(history)
                     if r==0 or k!=history[r-1][0]]
            def box(r, places):
                k,l,h = history[r]
                return (k,l*10**places//S,ceildiv(h*10**places,S))
            print("n,band,R,first<=1/3,all sites falling,peak moves:",
                  n,(c-w,c+w),R,stop,falling,moves,flush=True)
            print("  (peak,lower,upper) at 0,prestop,stop /10^12; last /10^30:",
                  box(0,12), None if stop is None else box(stop-1,12),
                  None if stop is None else box(stop,12),box(R,30),flush=True)
            return True

start = monotonic()
last = None
for m in range(14,20):
    if last is not None and monotonic()-start + 5.5*last > 265:
        print("Ended after complete triples at m =", m-1, flush=True)
        break
    before = monotonic()
    for delta in (-1,0,1):
        if not search(2**m+delta):
            raise SystemExit
    last = monotonic()-before
    print("Completed m =", m, "seconds:", round(last,2), flush=True)
```
