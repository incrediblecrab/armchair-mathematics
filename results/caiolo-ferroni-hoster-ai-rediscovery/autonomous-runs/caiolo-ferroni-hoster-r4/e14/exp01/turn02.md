```python
from collections import Counter
from functools import cache, lru_cache
from itertools import product
from math import comb
from fractions import Fraction
from time import monotonic

# Compute G(t;q) symbolically. Try to certify all integer q >= 2
# simultaneously using the coefficients of G(t;2+y).
start = monotonic()
N = 12
dmax = (N-1)//2
mmax = N + 3*comb(N,2)
bits = 4 + N*(2 + mmax.bit_length())
B = 1 << bits
stride = bits*(dmax+1)
Z = 1 << stride

# Packing is exact: after shifting q=2+y, the absolute coefficient sum
# is bounded by the number of flat chains at q=3 times 2^N for their
# p_j factors. There are at most 2^N * mmax^N chains, by extension
# to a maximal chain and encoding that chain by an ordered column list.
p = [1,1]
for j in range(2,N+1):
    p.append(p[-1] - B*p[-2])
weight = [(-1)**(j+1)*p[j] for j in range(N+1)]

def canon(parts):
    return tuple(sorted((n,u) for n,u in parts if n))

@cache
def mixed(s):
    if not s:
        return (1,)
    out = [0]*(sum(s)//2+1)
    if len(s)>1:
        avail = (s[0]-1,)+s[1:]
        for a in product(*(range(v+1) for v in avail)):
            if not any(a[1:]):
                continue
            c = 1
            for v,i in zip(avail,a):
                c *= comb(v,i)
            rem = tuple(sorted(v-i for v,i in zip(avail,a) if v>i))
            for b,w in enumerate(mixed(rem)):
                if w:
                    out[b+1] += c*w
    return tuple(out)

@lru_cache(maxsize=256)
def splits(S):
    if not S:
        return (((),(),1),)
    n,u = S[-1]
    out = Counter()
    for R,T,c in splits(S[:-1]):
        for a in range(u+1):
            for b in range(n-u+1):
                k = a+b
                R1 = tuple(sorted(R+(n-k,))) if k<n else R
                T1 = canon(T+((k,a),)) if k else T
                out[R1,T1] += c*comb(u,a)*comb(n-u,b)
    return tuple((R,T,c) for (R,T),c in out.items())

def nozero(S):
    out = Counter()
    for R,T,w in splits(S):
        for b,c in enumerate(mixed(R)):
            if c:
                out[canon(T+((1,1),)*b)] += w*c
    assert out.pop(S)==1
    return out

@cache
def zero_many(s):
    D = {((),0):1}
    for n in s:
        A = Counter()
        for (t,h),w in D.items():
            for z in range(n+1):
                v = n-z
                A[tuple(sorted(t+(v,))) if v else t,min(2,h+(z>0))] += w*comb(n,z)
        D = A
    return tuple((tuple((v,v) for v in t),w) for (t,h),w in D.items() if h==2)

def nonempty_zero(S):
    A = Counter(dict(zero_many(tuple(n for n,u in S))))
    for i,(n,u) in enumerate(S):
        outside = tuple((v,v) for k,(v,_) in enumerate(S) if k!=i)
        for z in range(1,u+1):
            A[canon(outside+((n-z,u-z),))] += comb(u,z)
    assert A.pop(())==1
    return A

memo = {}
def solve(S):
    if S in memo:
        return memo[S]
    n = sum(v for v,u in S)
    # P_n(z,t)=z^n G_n(t;1/z). A merge contributes no z in
    # this normalization; deleting z0 zero coordinates contributes z^z0.
    D = [0]*(n+1)
    for T,c in nozero(S).items():
        child = solve(T)
        D[len(child)-1] += c*child[-1]
    A = D[:]
    for T,c in nonempty_zero(S).items():
        child = solve(T)
        sh = (n+1-len(child))*stride
        for k in range(1,len(child)):
            if child[k]:
                A[k] += (c*child[k]) << sh
    h = ((-1)**(n+1)*p[n-1]) << (n*stride)
    h += sum(weight[n-k]*A[k] for k in range(1,n))
    D[n] = h
    D = tuple(D)
    if n<N:
        memo[S] = D
    return D

def unpack(v,base,sh,count):
    res = []
    for _ in range(count):
        a = v & (base-1)
        if a >= base//2:
            a -= base
        res.append(a)
        v = (v-a) >> sh
    assert v==0
    return res

def shifted(S):
    n = sum(v for v,u in S)
    rev = unpack(solve(S)[-1],Z,stride,n+1)
    assert not rev[0]
    raw = rev[:0:-1]
    return [tuple(unpack(sum(comb(e,j)*(1<<(e-j))*raw[e] for e in range(j,n)),
                         B,bits,(n-1)//2+1)) for j in range(n)]

def allstates(n,lo=(1,0)):
    if n==0:
        yield ()
    for v in range(lo[0],n+1):
        for u in range(v+1):
            if (v,u)>=lo:
                for t in allstates(n-v,(v,u)):
                    yield ((v,u),)+t

def ev(g,f):
    a,b = -f.numerator,f.denominator
    res,powb = g[-1],1
    for v in reversed(g[:-1]):
        powb *= b
        res = res*a+v*powb
    return res

grid = sorted({Fraction(j,8)*Fraction(2)**e for e in range(-20,10) for j in range(8,16)})

def certify(n,polys,ref):
    d = (n-1)//2
    runs = []
    for f in grid:
        v = ev(ref,f)
        if v:
            s = (v>0)
            if not runs or runs[-1][0]!=s:
                runs.append((s,[]))
            runs[-1][1].append(f)
    if len(runs)!=d+1:
        print("reference grid did not isolate",n,ref,flush=True)
        return
    nodes = []
    minima = []
    for j in range(1,d):
        band = runs[j][1]
        sign = (-1)**j
        while band:
            f = band[len(band)//2]
            mn = None
            for g in polys:
                v = sign*ev(g,f)
                if v<=0:
                    band = [a for a in band if sign*ev(g,a)>0]
                    break
                mn = v if mn is None else min(mn,v)
            else:
                nodes.append(str(-f))
                minima.append(mn)
                break
        if not band:
            print("strict common coefficient-node search failed",n,j,
                  "not a Sturm deficit",flush=True)
            return
    endpoints = min(g[0] for g in polys),min(g[-1] for g in polys)
    print("ALL-q coefficient certificate",n,"strict",min(endpoints+tuple(minima))>0,
          "endpoint minima (0,leading)",endpoints,"nodes",nodes,
          "signed cleared minima",minima,flush=True)

witness = ((2,1),(3,2),(4,0))
w = shifted(witness)
def atq(w,q):
    return tuple(sum((q-2)**j*g[i] for j,g in enumerate(w)) for i in range(len(w[0])))
assert atq(w,2)==(5281596,462699155,4155666401,5993665946,768382864)
assert atq(w,8)==(200705423238,14203612947179,106431536233193,128990852349566,13884628102912)
print("symbolic witness coefficients in (q-2), ascending t coefficients",w,flush=True)

for n in range(9,N+1):
    polys = set()
    count = nz = 0
    complete = True
    for S in allstates(n):
        if len(S)<2:
            continue
        if monotonic()-start>235:
            complete = False
            break
        row = shifted(S)
        if count==0:
            ref = row[0]
        count += 1
        for g in row:
            if any(g):
                polys.add(g)
                nz += 1
    print("rank",n,"exhaustive",complete,"marked shapes",count,"nonzero rows",nz,
          "distinct rows",len(polys),"seconds",round(monotonic()-start,1),flush=True)
    if count:
        certify(n,polys,ref)
    if not complete:
        break
```
