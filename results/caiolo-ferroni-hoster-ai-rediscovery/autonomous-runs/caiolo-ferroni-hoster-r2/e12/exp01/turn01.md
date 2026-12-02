```python
from math import comb, gcd, sqrt, isfinite
from functools import cache, reduce
from fractions import Fraction
from time import monotonic
import numpy as np

# Pack integer gamma polynomials by evaluation at T. Only decode mixed
# differences at the end. At interpolation nodes there are <2^46 elements,
# hence <2^(46*17) maximal flags; mixed differences cost <2^32 more.
T = 1 << 864
S = [1, 1]
for e in range(2, 18):
    S.append(S[-1] - T*S[-2])
K = [0] + [(-1)**(e+1)*S[e] for e in range(1, 18)]    # F step
L = [0] + [(-1)**(e+1)*S[e-1] for e in range(1, 18)]  # H* final step

def unpack(v, d):
    out = []
    for _ in range(d+1):
        c = (v + T//2) % T - T//2
        out.append(c)
        v = (v-c)//T
    assert v == 0
    return tuple(out)

def engine(q):
    @cache
    def G(i, u):
        if u == 0 or u == i:
            return 1
        return G(i-1,u-1) + q**u * G(i-1,u)

    # F for a projective rank-i lattice times a Boolean rank-b lattice.
    @cache
    def F(i,b):
        if i+b == 0:
            return 1
        return sum(G(i,u)*comb(b,v)*FK(u,v,i+b-u-v)
                   for u in range(i+1) for v in range(b+1) if (u,v)!=(i,b))

    @cache
    def FK(i,b,e):
        return F(i,b)*K[e]

    @cache
    def FL(i,b,e):
        return F(i,b)*L[e]

    # F for (PG □ U_s,n) plus j coloops, in the basis binom(n,p).
    @cache
    def R(a,s,j):
        row = [0]*(a+s)
        for i in range(a):
            g = G(a,i)
            for p in range(s+a-i):
                row[p] += g*sum(comb(j,z)*FK(i,p+z,a+s+j-i-p-z)
                                for z in range(j+1))
        for p in range(s):
            row[p] += sum(comb(j,z)*FK(a,p+z,s+j-p-z) for z in range(j+1))
        for z in range(j):
            w = comb(j,z)*K[j-z]
            for p,c in enumerate(R(a,s,z)):
                row[p] += w*c
        return tuple(row)

    def matrix(a,s,h):
        r = a+s+h
        A = [[0]*(a+h) for _ in range(a+s)]
        # For i<a, flatness is equivalent to
        # i + max(k-s,0) + max(l-h,0) < a, with the left subset a PG flat.
        for i in range(a):
            z, g = a-i-1, G(a,i)
            for k in range(s+z+1):
                for l in range(h+z-max(0,k-s)+1):
                    A[k][l] += g*FL(i,k+l,r-i-k-l)
        # For i=a each right block is either partial (< its rank) or full.
        for k in range(s):
            for l in range(h):
                A[k][l] += FL(a,k+l,s+h-k-l)
        for l in range(h):
            for k,c in enumerate(R(a,s,l)):
                A[k][l] += c*L[h-l]
        for k in range(s):
            for l,c in enumerate(R(a,h,k)):
                A[k][l] += c*L[s-k]
        # Shift both Newton bases to the first admissible sizes s+1,h+1.
        B = [[sum(comb(s+1,j)*A[k+j][l]
                  for j in range(min(s+1,len(A)-1-k)+1))
              for l in range(a+h)] for k in range(a+s)]
        return [[sum(comb(h+1,j)*B[k][l+j]
                     for j in range(min(h+1,a+h-1-l)+1))
                 for l in range(a+h)] for k in range(a+s)]
    return matrix

def separators(rows):
    # Floating point only proposes rational points. Sign and degree checks
    # below are all integer computations. rows[0] has weight one everywhere.
    rows = [p for i,p in enumerate(rows) if i == 0 or any(p)]
    d = len(rows[0])-1
    if not (rows[0][0] > 0 and rows[0][-1] > 0):
        return None
    if any(p[0]<0 or p[-1]<0 for p in rows):
        return None
    lo, hi = [0.]*(d-1), [float('inf')]*(d-1)
    used = set()
    pending = {0}
    while pending:
        for i in pending:
            p = rows[i]
            last = max(j for j,c in enumerate(p) if c)
            if last < d-1:
                return None
            scale = max(map(abs,p))
            roots = np.roots([c/scale for c in p[:last+1][::-1]])
            if any(abs(z.imag)>1e-7*max(1.,abs(z.real)) or z.real>1e-9 for z in roots):
                return None
            rr = sorted(max(0.,-float(z.real)) for z in roots)
            rr += [float('inf')]*(d-last)
            for j in range(d-1):
                lo[j],hi[j] = max(lo[j],rr[j]),min(hi[j],rr[j+1])
        used.update(pending)
        if any(not (u<v and isfinite(v)) for u,v in zip(lo,hi)):
            return None
        pts = []
        for u,v in zip(lo,hi):
            mid = sqrt(u*v) if u else v/2
            f = Fraction(mid).limit_denominator(10000)
            if not u<float(f)<v:
                f = Fraction(mid)
            pts.append(-f)
        if not all(pts[j]< (pts[j-1] if j else 0) for j in range(d-1)):
            return None
        weights = [[(-1)**(j+1)*f.numerator**k*f.denominator**(d-k)
                    for k in range(d+1)] for j,f in enumerate(pts)]
        pending = set()
        for i,p in enumerate(rows):
            for w in weights:
                value = sum(c*b for c,b in zip(p,w))
                if value < 0 or (i == 0 and value == 0):
                    if i in used:
                        return None
                    pending.add(i)
                    break
        if not pending:
            return tuple(pts)

def one_slice(M, excess):
    return [sum(comb(excess-1,k)*M[k][l] for k in range(min(excess,len(M))))
            for l in range(len(M[0]))]

def shift_row(V, shift):
    return [sum(comb(shift,j)*V[k+j] for j in range(min(shift,len(V)-1-k)+1))
            for k in range(len(V))]

def specialize(V, z):
    return sum(comb(z,k)*v for k,v in enumerate(V[:z+1]))

start = monotonic()
unresolved = []
stats = {}
examples = []
for q in (3,5,7,9):
    matrix = engine(q)
    assert unpack(matrix(1,1,1)[0][0],1) == (4,5)
    counts = dict(triples=0, bivariate=0, slices=0, immediate=0, shifted=0, prefix_points=0)
    for r in range(9,18):
        d = (r-1)//2
        for a in range(1,r-1):
            for s in range(1,(r-a)//2+1):
                h = r-a-s
                M = matrix(a,s,h)
                counts['triples'] += 1
                cert = separators([unpack(v,d) for row in M for v in row])
                counts['bivariate'] += cert is not None
                if q==9 and (a,s,h) in ((12,1,4),(15,1,1)) and cert is not None:
                    examples.append(((a,s,h,q), [str(f) for f in cert],
                                     unpack(M[0][0],d), sum(bool(v) for row in M for v in row)))
                orders = [(s,h,M)]
                if s!=h:
                    orders.append((h,s,list(zip(*M))))
                for ss,hh,B in orders:
                    for excess in (1,2,4,8):
                        V = one_slice(B,excess)
                        counts['slices'] += 1
                        if cert is not None:
                            counts['immediate'] += 1
                            continue
                        if separators([unpack(v,d) for v in V]) is not None:
                            counts['immediate'] += 1
                            continue
                        for z in (1,2,4,8,16,32,64):
                            tail = shift_row(V,z)
                            if separators([unpack(v,d) for v in tail]) is None:
                                continue
                            if all(separators([unpack(specialize(V,j),d)]) is not None
                                   for j in range(z)):
                                counts['shifted'] += 1
                                counts['prefix_points'] += z
                                break
                        else:
                            unresolved.append((a,ss,hh,q,ss+excess))
    stats[q] = counts
    print("q =",q,counts,"unresolved so far",len(unresolved),
          "seconds",round(monotonic()-start,1),flush=True)
print("Examples: (a,s,h,q), interior t-separators from 0 to -infinity,",
      "Gamma at minimum sizes ascending, nonzero mixed Newton rows")
for item in examples:
    print(item)
print("Unresolved (a,s,h,q,n):",unresolved[:100], "total",len(unresolved))
```
