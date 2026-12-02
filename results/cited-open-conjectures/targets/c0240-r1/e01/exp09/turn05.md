```python
from math import comb
from collections import Counter
import sympy as sp

# Induction certificates for V(L,t) = sum_{i<=t} binom(L,i), q=k+2.
# Going from (L,t) to (L+q,t+1), the only newly accepted old sets
# have size t+1 and no new points. Every old t-set with exactly two
# new points is lost. For L=t*q+c, c<=q-1, their number suffices.
q, t, c, u = sp.symbols("q t c u", integer=True)
print("binomial-ratio slack:", sp.expand((q-1)*(t+1) - (t*q+c-t)))
P = 2*q*q+q+1  # V(2q,2)
print("base q=4:", P.subs(q,4), 2**6,
      "quadratic doubling slack:", sp.factor(2*P-P.subs(q,q+1)))
print("window slack q*floor(m/2)-(k-1+m), m=2u+2 or 2u+3:",
      [sp.expand(q*(u+1)-(q-3+m)) for m in (2*u+2,2*u+3)])

def V(L,t):
    v = total = 1
    for i in range(1,min(L,t)+1):
        v = v*(L-i+1)//i
        total += v
    return total

stats = Counter()
for n in [*range(3,61),127,257,513,1024]:
    full = (1<<n)-1
    def rot(x,i):
        return ((x<<i)&full) | (x>>(n-i))
    ks = range(2,n) if n<=60 else sorted({2,3,7,17,n//4,n//2,n-11,n-3,n-1})
    for k in ks:
        q = k+2
        j = (n+q-1)//q
        bound = 1<<(n-k)
        # One word per (n,k), optimal simultaneously at every outside
        # cap: put as many zeros as possible in the earliest gaps.
        x = zleft = 0
        zleft = n-2*j
        p = 0
        starts = []
        for i in range(j):
            g = min(k,zleft)
            zleft -= g
            p += g
            starts.append(p)
            x |= 1<<p
            p += 2
        assert p==n and zleft==0
        union = x | (x<<1)
        # For spacing use evenly spread doublets instead.
        even = sum(1<<(i*n//j) for i in range(j))
        even_union = even | (even<<1)
        if j>=3:
            assert V(n,j-1)<=bound  # handles all total caps 2<=r<j
            stats["total-cap maxima checked"] += 1

        anchored = False
        for s in range(j):
            W = starts[s]
            assert W==2*s+min(n-2*j,(s+1)*k)
            # If L<=W, the word already fits. Otherwise the largest
            # family occurs at L=W+1 and r=n, by inclusion.
            L = W+1
            m = n-L
            Nmax = (1<<m)*V(L,s)
            stats["outside-cap maxima checked"] += 1
            if Nmax>bound:
                assert s==1 and m in (0,1)
                anchored |= m==1

        for a in range(1,k//2+1):
            B = ((1<<(k+1))-1) ^ (1<<a)
            Ts = [rot(B,i) for i in range(n)]
            assert all((T&union) and (T&even_union) for T in Ts)
            stats["target splits, both explicit words verified"] += 1
            if n+1>bound or anchored:
                Cs = [full^T for T in Ts if not T&1]
            if n+1>bound:
                # Any allowed singleton interval of length >=bound
                # contains a translated copy of these two omissions.
                covered = 0
                for C in Cs:
                    covered |= C
                offsets = ((1<<bound)-1) & ~covered
                assert offsets
                pair = 1 | (offsets & -offsets)
                assert all(T&pair for T in Ts)
                stats["explicit singleton witnesses"] += 1
            if anchored:
                # Rotate the one-point inside region to {0}.
                for i in range(1,n):
                    choices = [C for C in Cs if (C>>i)&1]
                    if len(choices)<=1:
                        D = 1 | (1<<i)
                        E = 0 if not choices else (full^choices[0]) & -(full^choices[0])
                        assert all(T&(D|E) for T in Ts)
                        break
                else:
                    raise AssertionError((n,k,a))
                stats["explicit anchored witnesses"] += 1
print(dict(stats))
```
