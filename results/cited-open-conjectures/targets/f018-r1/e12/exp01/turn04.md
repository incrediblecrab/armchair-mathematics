```python
from collections import Counter, defaultdict
from functools import cache
from itertools import product
from math import comb, factorial, prod
from fractions import Fraction

@cache
def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

# Audit both identities used to turn the signed two-copy fibers into
# nonnegative binomial-basis polynomials, including out-of-support loads.
newton = pairs = 0
for H in range(7):
    for parity in (0,1):
        for k in range(H+1):
            for v in range(18):
                polynomial = sum(C(v,r)*factorial(k)*C(r,k)*factorial(H-k)*
                                 C(k+parity+H,H-r) for r in range(H+1))
                assert polynomial*C(2*v+parity,v) == (
                    prod(v+parity+i for i in range(1,H+1))*C(2*v+parity,v-k))
                newton += 1
for N in range(19):
    for parity,k in product(range(2),range(7)):
        for b in range(-14,N+3):
            # Two subsets of sizes b and b+2k+parity. Classify them by
            # their intersection size I and their union size U.
            rhs = 0
            for v in range(N+1):
                I = b+k-v
                U = b+k+v+parity
                rhs += C(N,U)*C(U,I)*C(2*v+parity,v-k)
            assert rhs == C(N,b)*C(N,b+2*k+parity)
            pairs += 1
print("Newton identity / paired-binomial identity checks:",newton,pairs)

T = ((0,2),(2,4),(0,4),(4,6),(0,6),(6,8))
S = ((1,3),(3,5),(5,7),(1,7),(3,7),(1,8))
zero = (0,)*6

@cache
def arc(a,b):
    if b==a+1 or (a,b)==(0,8):
        return {zero:1}
    if (a,b) in T:
        return {tuple(int(t==(a,b)) for t in T):1}
    q,(c,d) = next((q,t) for q,t in enumerate(T)
                   if a<t[0]<b<t[1] or t[0]<a<t[1]<b)
    P = Counter()
    for u,v in ((c,d),(d,c)):
        for e,w in arc(*sorted((a,u))).items():
            for g,z in arc(*sorted((b,v))).items():
                P[tuple(x+y-int(i==q) for i,(x,y) in enumerate(zip(e,g)))] += w*z
    return dict(P)

def direct(power):
    P = {0:1}
    polys = [arc(*s) for s in S]
    lo = [tuple(min(e[i] for e in f) for i in range(6)) for f in polys]
    span = [sum(k*(max(e[i] for e in f)-l[i]) for k,f,l in zip(power,polys,lo))
            for i in range(6)]
    radix = max(span)+2
    unit = [radix**i for i in range(6)]
    shift = [sum(k*l[i] for k,l in zip(power,lo)) for i in range(6)]
    for k,f,l in zip(power,polys,lo):
        F = [(sum(u*(x-y) for u,x,y in zip(unit,e,l)),w) for e,w in f.items()]
        for _ in range(k):
            Q = defaultdict(int)
            for e,w in P.items():
                for g,z in F:
                    Q[e+g] += w*z
            P = Q
    for e,w in P.items():
        yield tuple(s+e//u%radix for s,u in zip(shift,unit)),w

@cache
def marked(power,alpha,gamma):
    A,m,n,B,D,F = power
    delta = n+4-gamma
    sizes = (m+n-gamma,A+B+F-alpha,B+D+n-delta)
    Q = Counter()
    for j in range(5):
        for b in range(5-j):
            for c in range(5-j-b):
                f = 4-j-b-c
                Z = C(m,j)*C(B,b)*C(D,c)*C(F,f)
                if not Z: continue
                for lb,lc,lf in product(range(b+1),range(c+1),range(f+1)):
                    l = lb+lc+lf
                    g = j+l
                    for h in range(j+c+1):
                        Z1 = Z*C(b,lb)*C(c,lc)*C(f,lf)*C(j+c,h)
                        Z1 *= C(n,gamma-g)*C(A,alpha-4+h)
                        if not Z1: continue
                        deltaW = (l,j+c-h,f-lf)
                        start = (-g,-j-c,0)
                        # This time keep the nonnegative pools separate,
                        # exactly as in the two-copy basis certificate.
                        widths = tuple(dw+min(0,s) for dw,s in zip(deltaW,sizes))
                        assert min(widths)>=0
                        for V in product(*(range(W+1) for W in widths)):
                            E = tuple(a+v for a,v in zip(start,V))
                            Q[E] += Z1*prod(C(W,v) for W,v in zip(widths,V))
    return sizes,list(Q.items())

def layerentry(power,loads,i):
    A,m,n,B,D,F = power
    alpha,beta,gamma,delta,eps = loads
    s,Q = marked(power,alpha,gamma)
    t = (i-gamma,i+beta-m-n-D,i+eps-m-n)
    return sum(w*prod(C(max(0,N),b-e) for N,b,e in zip(s,t,E)) for E,w in Q)

# Include an isolated double -2 control and one with all six powers positive.
for power in ((2,0,2,0,4,0),(2,1,2,1,4,1)):
    A,m,n,B,D,F = power
    offset = (-A-B-F,-A-m-n-D,A,-m-n,0,-n-B-D)
    rows = defaultdict(dict)
    for x,w in direct(power):
        alpha,bx,cx,gamma,ex,delta = tuple(a-b for a,b in zip(x,offset))
        if gamma+delta!=n+4: continue
        pools = (m+n-gamma,A+B+F-alpha,B+D+n-delta)
        if min(pools)>=0: continue
        beta = delta-alpha-cx
        loads = (alpha,beta,gamma,delta,ex+gamma+delta)
        rows[loads][bx-beta] = w
    checked = 0
    hist = Counter()
    both2 = []
    for loads,row in rows.items():
        alpha,beta,gamma,delta,eps = loads
        d = tuple(max(0,-s) for s in marked(power,alpha,gamma)[0])
        assert all(0<=i<=m+n for i in row)
        seq = [layerentry(power,loads,i) for i in range(m+n+1)]
        assert seq==[row.get(i,0) for i in range(m+n+1)]
        checked += len(seq)
        for i in range(1,m+n):
            L,M,R = seq[i-1:i+2]
            if not L*R: continue
            center = tuple(a+b for a,b in zip(offset,
                      (alpha,i+beta,-alpha-beta+delta,gamma,eps-gamma-delta,delta)))
            assert M*M >= L*R,(power,center,L,M,R)
            hist[d] += 1
            if d==(2,2,0):
                both2.append((Fraction(M*M,L*R),center,(L,M,R),loads,i))
    print("powers",power,"independently matched entries",checked,
          "positive-endpoint triples by deficit",sorted(hist.items()),
          "least ratio with both deficits 2",min(both2) if both2 else None,flush=True)
```
