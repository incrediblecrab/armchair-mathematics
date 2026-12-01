```python
from math import comb, factorial, lcm, gcd
from fractions import Fraction
from collections import Counter
from time import monotonic

# Compute all nested calibration matroids simultaneously. A dual flat is the
# complement of a cyclic subset U. Its upper interval is the lattice of (N|U)*.
NMAX = 64
bits = factorial(NMAX).bit_length() + 1
B = 1 << bits
mask = B - 1
h = [1, 1]
for g in range(2, NMAX + 1):
    h.append(h[-1] - B*h[-2])

def rk(i,j,k):
    return min(i+j+k, 2+j+k, 3+k, 4)

def inherited(m,p,parents):
    # Entry z sums binom(T,U) J_U over cyclic rank-p subtypes of size p+1+z.
    # sum_i T_i binom(T-e_i,U) = (|T|-|U|) binom(T,U).
    L = m-p-1
    v = [0]*L
    for weight, parent in parents:
        if parent:
            assert len(parent) == L
            for z,c in enumerate(parent):
                v[z] += weight*c
    return [c//(L-z) for z,c in enumerate(v)]

def decode(J,g):
    # J_T=(-1)^(g+1) G_{(N|T)*}(B). The gamma sum counts a subset of
    # maximal flags by Theorem 4.9 and the EL-labeling, hence is <= NMAX!.
    v = (-1)**(g+1)*J
    assert v > 0
    out = []
    for _ in range((g-1)//2+1):
        out.append(v & mask)
        v >>= bits
    assert v == 0
    return tuple(out)

def row(n,a,b):
    v = Counter()
    v[a,b] += 1
    v[2,b] += comb(b,2)-comb(a,2)
    v[a,a+1] += n-b
    v[2,a+1] += a*(n-b)
    v[2,3] += 3*(comb(n,3)-comb(b,3)-(n-b)*comb(a,2))
    return {k:x for k,x in v.items() if x}

def incidence_map(n,cal):
    # Divisible by every product of diagonal entries along a dependency path.
    D = 3*comb(n,3)*lcm(*(comb(b,2) for b in range(4,n)))*lcm(*range(1,n))
    W = {}
    common = D
    for key in sorted(cal):
        r = row(n,*key)
        diag = r.pop(key)
        u = [D*c for c in cal[key]]
        for k,m in r.items():
            for z,c in enumerate(W[k]):
                u[z] -= m*c
        assert all(c % diag == 0 for c in u)
        W[key] = tuple(c//diag for c in u)
        for c in W[key]:
            common = gcd(common,c)
    return D//common,{k:tuple(c//common for c in v) for k,v in W.items()}

def powers(t,d):
    p,q = t.as_integer_ratio()
    return tuple(p**j*q**(d-j) for j in range(d+1))

def dot(u,v):
    return sum(a*b for a,b in zip(u,v))

def worst(n,W,weights,sign):
    # Exact unbounded-knapsack minimum over every partition of n-a
    # into >=2 positive classes (a class of size n-a is disallowed).
    best = None
    for a in range(2,n-1):
        m = n-a
        costs = [0]+[sign*dot(W[a,a+k],weights) for k in range(1,m)]
        vals = [0]
        pred = [0]
        for j in range(1,m+1):
            lo = max(0,j-m+1)
            k0 = lo
            v0 = vals[lo]+costs[j-lo]
            for i in range(lo+1,j):
                v = vals[i]+costs[j-i]
                if v < v0:
                    k0,v0 = i,v
            vals.append(v0)
            pred.append(k0)
        if best is None or vals[-1] < best[0]:
            j = m
            part = []
            while j:
                part.append(j-pred[j])
                j = pred[j]
            best = (vals[-1],a,tuple(sorted(part)))
    return best

def separators(n,W,uniform,steps):
    d = len(uniform)-1
    for z in (0,d):
        w = tuple(int(j==z) for j in range(d+1))
        v = worst(n,W,w,1)
        if v[0] <= 0:
            return None,("endpoint",z,v)
    lobes = []
    last = 0
    for e in range(14,-n-18,-1):
        f = Fraction(1 << max(0,e), steps << max(0,-e))
        for j in range(steps-1,-1,-1):
            t = -(steps+j)*f
            w = powers(t,d)
            v = dot(uniform,w)
            if not v: continue
            sign = 1 if v>0 else -1
            if sign != last:
                lobes.append([])
                last = sign
            lobes[-1].append((t,w))
    if len(lobes) != d+1:
        return None,("uniform grid lobes",len(lobes),d+1)
    sep = []
    cuts = 0
    for j,pool in enumerate(lobes[1:-1],1):
        sign = (-1)**(d-j)
        while pool:
            t,w = pool[len(pool)//2]
            margin,a,part = worst(n,W,w,sign)
            if margin>0:
                sep.append(t)
                break
            gen = tuple(map(sum,zip(*(W[a,a+k] for k in part))))
            pool = [(s,u) for s,u in pool if sign*dot(gen,u)>0]
            cuts += 1
        else:
            return None,("grid exhausted; not a counterexample",j,a,part)
    return sep,cuts

P = [1]+[0]*NMAX
for k in range(1,NMAX+1):
    for j in range(k,NMAX+1):
        P[j] += P[j-k]

S2,S3,prev4,smallJ = {},{},{},{}
start = monotonic()
last_pass = 8
total = 0
for m in range(1,NMAX+1):
    now4,cal = {},{}
    for i in range(m+1):
        for j in range(m-i+1):
            k = m-i-j
            p = rk(i,j,k)
            g = m-p
            if not g: continue
            core = (0 if i and rk(i-1,j,k)<p else i,
                    0 if j and rk(i,j-1,k)<p else j,
                    0 if k and rk(i,j,k-1)<p else k)
            if core != (i,j,k):
                J = smallJ[core]
            else:
                if p==2:
                    assert j==k==0
                    v = inherited(m,p,[(i,S2.get(i-1))])
                    lower = ()
                elif p==3:
                    assert k==0
                    v = inherited(m,p,[(i,S3.get((i-1,j))),(j,S3.get((i,j-1)))])
                    lower = (S2.get(i,()),)
                else:
                    assert p==4
                    v = inherited(m,p,[(i,prev4.get((i-1,j))),(j,prev4.get((i,j-1))),
                                       (k,prev4.get((i,j)) if k else None)])
                    lower = (S2.get(i,()),S3.get((i,j),()))
                # CH*=A, divided by (1+x)^(g-1) and sign-normalized:
                # J_T=h_{g-1}-sum_{nonempty proper cyclic U} h_{g-nullity(U)} J_U.
                J = h[g-1]
                for arr in (*lower,v):
                    assert len(arr) < g
                    J -= sum(c*h[g-1-z] for z,c in enumerate(arr) if c)
                v.append(J)
                if p==2: S2[i] = v
                if p==3: S3[i,j] = v
                if p==4: now4[i,j] = v
                if p<4: smallJ[i,j,k] = J
            if m>=9 and i>=2 and j>=1 and k>=1:
                assert p==4
                cal[i,i+j] = decode(J,g)
    prev4 = now4
    if m<9: continue
    den,W = incidence_map(m,cal)
    if m==9:
        assert den==2520 and W[2,3]==(700,10650,5950)
        assert worst(m,W,(1,-1,1),-1)[0] == 2020
    sep,detail = separators(m,W,cal[2,3],8)
    if sep is None:
        sep,detail = separators(m,W,cal[2,3],32)
    if sep is None:
        print("Unresolved n:",m,detail,flush=True)
        break
    ng = sum(P[m-a]-1 for a in range(2,m-1))
    total += ng
    last_pass = m
    if m in (9,20,21,24,28,32,36,40,44,48,52,56,60,64):
        print("n, line types, cuts, exact separators:",m,ng,detail,
              ",".join(map(str,sep)),flush=True)
    if monotonic()-start > 235:
        break
print("Certified consecutive n = 9 through",last_pass,
      "; partition generators covered =",total,
      "; runtime seconds =",round(monotonic()-start,1),flush=True)
```
