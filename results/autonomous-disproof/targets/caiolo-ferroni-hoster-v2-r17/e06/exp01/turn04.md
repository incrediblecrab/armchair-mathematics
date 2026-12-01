```python
from math import comb
from fractions import Fraction as F
import numpy as np

# P[n,k] counts permutations ending in k, with stable ascents, by
# q^inv t^asc. Q additionally forbids an ascent at the last position.
# Store q-exponent inv+asc, so the polynomials below already use t=q*z.
def extend(P, Q, n):
    m, N = n//2, n*(n-1)//2+n//2
    oldm, oldN = P[0].shape
    U = np.zeros((n,m+1,N+1), dtype=object)
    V = np.zeros_like(U)
    suffix, prefix = sum(P), np.zeros_like(Q[0])
    for k in range(1,n+1):
        shift = n-k
        V[k-1,:oldm,shift:shift+oldN] = suffix
        U[k-1] = V[k-1]
        l = min(m,oldm)
        if l < oldm:
            assert not np.any(prefix[l:])
        if np.any(prefix):
            U[k-1,1:l+1,shift+1:shift+1+oldN] += prefix[:l]
        if k<n:
            suffix = suffix-P[k-1]
            prefix = prefix+Q[k-1]
    return U,V

def strip(p):
    p = list(p)
    while p and not p[-1]: p.pop()
    return p

def ev(p,x):
    v = 0
    for c in reversed(p): v = v*x+c
    return v

def at(P,q):
    return [strip([ev(row,q) for row in W]) for W in P]

def limit(P):
    out = []
    for W in P:
        d = max(i for i in range(W.shape[1]) if any(W[:,i]))
        out.append(strip(W[:,d]))
    return out

def signs_poly(V,s):
    a,b = s.as_integer_ratio()
    return [sum(c*a**i*b**(len(p)-1-i) for i,c in enumerate(p)) for p in V]

def separators(V,m):
    left,right = [-float('inf')]*(m-1),[0.]*(m-1)
    for p in V:
        if len(p) not in (m,m+1): return None
        den = max(p)
        rr = np.roots([float(F(c,den)) for c in reversed(p)])
        if any(abs(z.imag)>1e-6 for z in rr): return None
        rr = [-float('inf')]*(m+1-len(p))+sorted(z.real for z in rr)
        left = [max(a,b) for a,b in zip(left,rr[:-1])]
        right = [min(a,b) for a,b in zip(right,rr[1:])]
    S = []
    for j,(a,b) in enumerate(zip(left,right)):
        if not a<b: return None
        mid = F(float((a+b)/2))
        for den in (16,64,256,2**14,2**30):
            s = mid.limit_denominator(den)
            if a<float(s)<b and all(x*(-1)**(m-1-j)>0 for x in signs_poly(V,s)):
                S.append(s)
                break
        else: return None
    return tuple(S)

def signed_rows(P,S):
    m = P.shape[1]-1
    out = []
    for j,s in enumerate(S):
        a,b = s.as_integer_ratio()
        v = np.array([(-1)**(m-1-j)*a**i*b**(m-i) for i in range(m+1)],dtype=object)
        for W in P:
            p = strip(v@W)
            if not p: return None
            first = next(i for i,x in enumerate(p) if x)
            out.append(p[first:])
    return out

# Lower bound for p(q)/q^deg on lo<=q<=hi: use 1/hi for every
# positive inverse-power contribution and 1/lo for every negative one.
def positive_on(rows,lo,hi):
    if rows is None: return False
    for p in rows:
        d = len(p)-1
        if hi is None:
            if p[-1]<=0: return False
            bound = p[-1]*lo**d + ev([min(0,c) for c in p[:-1]],lo)
        elif lo==hi:
            bound = ev(p,lo)
        else:
            bound = (lo**d*ev([max(0,c) for c in p],hi)
                    +hi**d*ev([min(0,c) for c in p],lo))
        if bound<=0: return False
    return True

def gaussian(q,d,i):
    v = 1
    for j in range(1,i+1):
        v = v*(q**(d-j+1)-1)//(q**j-1)
    return v

def vertices_from_basis(P,q,n,h):
    polys = at(P,q)
    L = q**(h*n)
    out = []
    for a,b in ((0,0),(L,0),(0,L)):
        U = gaussian(q,2*h,n)-a*gaussian(q,h,n)-b*gaussian(q,h-1,n)
        W = [U + a*gaussian(q,h-k,n-k)+b*gaussian(q,h-1-k,n-k)
               - gaussian(q,2*h-k,n-k) for k in range(1,n+1)]
        assert min(W)>0
        out.append(tuple(sum(w*p[j] for w,p in zip(W,polys) if j<len(p))//q**j
                         for j in range(n//2+1)))
    return out

P = Q = np.ones((1,1,1), dtype=object)
for n in range(2,21):
    P,Q = extend(P,Q,n)
    if n<4: continue
    r,m = n+1,n//2
    if n==4:
        V = vertices_from_basis(P,2,4,6)
        assert V==[(887041543168,2610361320096,472970528668),
                   (354465598464,846740374176,112528820124),
                   (869861673984,2545399939744,457871034268)]
    S = separators(limit(P),m)
    if S is None:
        print("r",r,"unresolved limiting basis",flush=True)
        continue
    rows = signed_rows(P,S)
    T = 2
    while T<2**16 and not positive_on(rows,T,None): T *= 2
    if not positive_on(rows,T,None):
        print("r",r,"unresolved tail",flush=True)
        continue
    lo,hi = 1,T
    while lo+1<hi:
        mid = (lo+hi)//2
        if positive_on(rows,mid,None): hi = mid
        else: lo = mid
    T = hi
    intervals,bad = [],[]
    def cover(l,h):
        if l>h: return
        S = separators(at(P,(l+h)//2),m)
        if S is not None and positive_on(signed_rows(P,S),l,h):
            intervals.append((l,h,S))
        elif l==h:
            bad.append(l)
        else:
            k = (l+h)//2
            cover(l,k)
            cover(k+1,h)
    cover(2,T-1)
    print("r",r,"tail q>=",T,"finite certified intervals",len(intervals),
          "unresolved",bad,
          ("tail separators "+str(tuple(map(str,S)))) if n in (4,5,15,20) else "",
          flush=True)
```
