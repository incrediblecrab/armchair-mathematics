```python
from collections import deque
from functools import lru_cache
from math import isqrt, prod
from sympy import factorint

# Extend the primorial search to infinite prime-power families:
# D=(p_1 ... p_{k-1}) p_k^e, for every e>=1 and 4<=k<=14.
P = (5,7,11,13,17,19,23,29,31,37,41,43,47,53)
CAP = 64  # seek even L-B <= 64

def B(m):
    b = 3*m-1-m%2
    return 1+(b*b-1)//24

@lru_cache(None)
def factors(n):
    return tuple((int(p),int(e)) for p,e in factorint(n).items())

def certificate(D,m,r):
    N,q,a = B(m)-1,24*D,r*r
    def hits(q,a):
        return [(i,isqrt(a+i*q)) for i in range(N)
                if isqrt(a+i*q)**2 == a+i*q]
    c,b = hits(q,a),hits(24,1)
    assert len(c)>=m and len(b)==m-1
    print("COUNTEREXAMPLE:",dict(N=N,q=q,a=a,candidate=c,benchmark=b),flush=True)

def search(k,e):
    ps = P[:k]
    powers = list(ps[:-1])+[ps[-1]**e]
    D,q = prod(powers),24*prod(powers)
    # A product T of s exact prime powers gives at most 2^s root
    # residues modulo 2T, and at most 2^(s+1) modulo 6T.
    periods = []
    T,H = 1,1
    for v in [1]+powers[::-1]:
        T *= v
        if v!=1:
            H *= 2
        periods.extend(((2*T,H),(6*T,2*H)))
    # With t=floor((m-1)/H)>=1, z-r>=ht and m<=2Ht.
    # Since B(m)-1<3m^2/8, this test excludes every m>H.
    M = min(H for h,H in periods if h*h >= D*(36*H*H+24*CAP))
    bins = []
    lo,hi = 5,8
    while lo<=M:
        ms = [m for m in range(lo,min(hi,M)+1)
              if all((h*((m-1)//H))**2 < q*(B(m)-1+CAP) for h,H in periods)]
        if ms:
            v = min(ms)//2
            # At least v distinct adjacent-pair starts have index gap <=J:
            # otherwise the total span is >=m-1+(m-v)*J.
            J = max((B(m)-1+CAP-(m-1))//(m-v)+1 for m in ms)
            assert all(m-1+(m-v)*J > B(m)-1+CAP for m in ms)
            bins.append((ms,v,J))
        lo,hi = hi+1,2*hi
    if not bins:
        return None,0,0,0

    maxJ = max(J for _,_,J in bins)
    bits = (2*D*maxJ**2).bit_length()
    mask = (1<<bits)-1
    keys = []
    done = windows = 0
    best = None
    for ms,v,J in bins:
        for j in range(done+1,J+1):
            # For a pair of index gap j write the roots as |g-f|,g+f,
            # with fg=6Dj. Choose the odd factor f to remove symmetry.
            # At primes dividing 6D the entire power must go to one side.
            ex = dict(factors(j))
            fs = [1]
            for p,b in [(3,1)]+[(p,e if p==ps[-1] else 1) for p in ps]:
                power = p**(b+ex.pop(p,0))
                fs += [a*power for a in fs]
            ex.pop(2,None)
            for p,b in ex.items():
                fs = [a*p**i for i in range(b+1) for a in fs]
            nprod = 6*D*j
            for f in fs:
                r = nprod//f-f
                n,res = divmod(r*r,q)
                assert n<=mask
                keys.append((res<<bits)|n)
        done = max(done,J)
        keys.sort()
        recent = deque(maxlen=v)
        prev = -1
        S = B(max(ms))-1+CAP
        for key in keys:
            if key==prev:
                continue
            prev = key
            recent.append(key)
            if len(recent)<v or key-recent[0]>S or key>>bits!=recent[0]>>bits:
                continue
            windows += 1
            # Any qualifying block containing these v starts lies in this
            # exact index window. A qualifying block must contain at least
            # one such consecutive v-tuple in the sorted short-pair list.
            res = key>>bits
            left,right = max(0,(key&mask)-S),(recent[0]&mask)+S
            hits = []
            for n in range(left,right+1):
                y = res+q*n
                x = isqrt(y)
                if x*x==y:
                    hits.append((n,x))
            for m in ms:
                for (i,r),(j,z) in zip(hits,hits[m-1:]):
                    g = 1+j-i-B(m)
                    if g<0:
                        certificate(D,m,r)
                        raise SystemExit
                    if g<=CAP:
                        w = (g,D,m,r,z)
                        if best is None or w<best:
                            best = w
    return best,len(keys),windows,max(max(ms) for ms,_,_ in bins)

total_cases = total_pairs = total_windows = 0
for k in range(4,len(P)+1):
    p,A = P[k-1],prod(P[:k-1])
    e,power = 1,p
    best = None
    pairs = windows = max_m = 0
    # For p^e >= (36+6*CAP)A the period (2p^e,2) excludes all
    # m>2 by the same uniform inequality, including every later exponent.
    while power < (36+6*CAP)*A:
        w,n,t,m = search(k,e)
        if w is not None and (best is None or w<best):
            best = w
        pairs += n
        windows += t
        max_m = max(max_m,m)
        e,power = e+1,power*p
    print("k,p,first exponent excluded by tail,max residual m,short pairs,exact windows,"
          "minimum (gap,D,m,r,z) or None if >64:",
          k,p,e,max_m,pairs,windows,best,flush=True)
    total_cases += e-1
    total_pairs += pairs
    total_windows += windows
print("TOTAL finite exponents, short pairs, exact windows:",
      total_cases,total_pairs,total_windows,flush=True)
```
