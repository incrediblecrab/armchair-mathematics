```python
from math import comb, factorial
from fractions import Fraction
from itertools import combinations, product
from functools import cache
from time import monotonic

# Use the negative integer roots only to shorten interpolation. Check the
# reconstructed polynomial at an extra positive argument not used to fit it.
def shape_height(L, M):
    last = [0] * (L[0] + len(L))
    for i, y in enumerate(L):
        left = 0
        for j in range(i + (M[i] if i < len(M) else 0), i+y):
            last[j] = left = max(left, last[j]) + 1
    return max(last)

def counts(L, Ms, end):
    r, s = len(L), len(Ms[0])
    q = r-s
    assert q >= 2 and q % 2 == 0
    mx = max(end.values())
    xs = sorted({(i,x) for M in Ms for i,x in enumerate(M)})
    ds = {y-1 for y in L} | {y-x for i,x in xs for y in L if y>=x}
    B = {}
    for d in ds:
        seq = [1]
        for k in range(1,mx+r+2):
            seq.append(seq[-1]*(d+k)//k)
        B[d] = seq
    cols = [js for js in combinations(range(r),s)
            if any(all(L[j]>=x for j,x in zip(js,M)) for M in Ms)]
    masks = [(1<<r)-1-sum(1<<j for j in js) for js in cols]
    signs = [(-1)**(sum(js)-s*(s-1)//2) for js in cols]
    # Precompile the required sub-Pfaffians for this outer shape.
    ops = {}
    def build(mask):
        if not mask or mask in ops:
            return
        b = mask & -mask
        i = b.bit_length()-1
        rem = bits = mask ^ b
        terms = []
        while bits:
            u = bits & -bits
            build(rem^u)
            terms.append((i,u.bit_length()-1,rem^u))
            bits ^= u
        ops[mask] = terms
    for m in masks:
        build(m)
    A = [[0]*r for _ in L]
    pref = [0]*r
    P = {M:[] for M in Ms}
    for k in range(mx+q):
        t = k-q+1
        if t>=1:
            pf = {0:1}
            for h,terms in ops.items():
                z = 0
                for i,j,sub in reversed(terms):
                    z = A[i][j]*pf[sub] - z
                pf[h] = z
            W = [v*pf[m] for v,m in zip(signs,masks)]
            F = {(i,x):[B[y-x][t+j-i-1] if y>=x and t+j-i>=1 else 0
                        for j,y in enumerate(L)] for i,x in xs}
            for M in Ms:
                if t>end[M]:
                    continue
                f = F[0,M[0]]
                if s==1:
                    v = sum(w*f[j] for (j,),w in zip(cols,W))
                else:
                    g = F[1,M[1]]
                    v = sum(w*(f[i]*g[j]-f[j]*g[i]) for (i,j),w in zip(cols,W))
                P[M].append(v)
        row = [B[y-1][k+j+1-r] if k+j+1>=r else 0 for j,y in enumerate(L)]
        for i in range(r):
            u,v = row[i],pref[i]
            Ai = A[i]
            for j in range(i+1,r):
                Ai[j] += u*pref[j]-v*row[j]
        pref = [x+y for x,y in zip(pref,row)]
    return P

@cache
def extra_weights(n):
    return [(-1)**(n-j)*comb(n+1,j) for j in range(n+1)]

def analyze(L,M,h,V):
    n = sum(L)-sum(M)
    assert len(V)==n-h+2 and V[0]==1
    # The order polynomial vanishes at 1-h,...,0 by order reciprocity:
    # strict order maps to fewer than h levels cannot fill a chain of length h.
    seq = [0]*h + V[:-1]
    assert sum(x*y for x,y in zip(seq,extra_weights(n))) == V[-1]
    d = []
    for _ in range(h):
        seq = [v-u for u,v in zip(seq,seq[1:])]
    while seq:
        d.append(seq[0])
        seq = [v-u for u,v in zip(seq,seq[1:])]

    # n! P(t) divided by t(t+1)...(t+h-1), using shifted Newton form.
    p,fac = [d[-1]],1
    for j in range(n-1,h-1,-1):
        fac *= j+1
        c = j+1-h
        p = [fac*d[j-h]-c*p[0]] + [x-c*y for x,y in zip(p,p[1:])] + [p[-1]]
    assert sum(p)*factorial(h)==factorial(n)
    easy = min(p)>=0
    if easy:
        nz = [i for i,v in enumerate(p) if v]
        strict = nz[0]==0 and nz[-1]==n-h and all(j-i<=h for i,j in zip(nz,nz[1:]))
    if not easy or (L==(8,6,4,2) and M==(3,1)):
        for i in range(h):
            p = [i*p[0]] + [x+i*y for x,y in zip(p,p[1:])] + [p[-1]]
        assert p[0]==0 and sum(p)==factorial(n)
        if min(p)<0:
            j = next(j for j,v in enumerate(p) if v<0)
            print("NEGATIVE",L,M,"cells",n,"power",j,
                  "coefficient",Fraction(p[j],factorial(n)),flush=True)
            raise SystemExit
        strict = min(p[1:])>0
        if L==(8,6,4,2) and M==(3,1):
            print("reference 16! P(t), ascending powers:",p,flush=True)
    return easy,strict

start = monotonic()
stats = {}
def test(group,L,Ms):
    Ms = sorted(set(Ms))
    rec = stats.setdefault(group,[0,0,0,0,0,0])
    H = {M:shape_height(L,M) for M in Ms}
    end = {M:sum(L)-sum(M)-H[M]+2 for M in Ms}
    V = counts(L,Ms,end)
    for M in Ms:
        easy,strict = analyze(L,M,H[M],V[M])
        n = sum(L)-sum(M)
        rec[0] += 1
        rec[1] += n
        rec[2] += easy
        rec[3] += strict
        rec[4] = max(rec[4],n)
    rec[5] += 1

def status(group):
    print(group,"[shapes, nonconstant coefficients, nonnegative quotients,",
          "strictly positive in every nonconstant degree, max cells, outer shapes]",
          stats[group],"elapsed",round(monotonic()-start,1),flush=True)

for r,hi in [(4,17),(6,11),(8,8),(10,6),(12,4),(14,3)]:
    group = "all two-notch coordinates r="+str(r)
    for a in range(2,hi+1):
        L = tuple(a*j for j in range(r,0,-1))
        cmin = (L[4] if r>4 else 0)+1
        test(group,L,product(range(L[3]+1,L[2]+1),range(cmin,L[3]+1)))
    status(group)

for m in range(1,26):
    L = tuple(j*m for j in (5,4,3,2,1))
    test("scaled five-row all",L,[(4*m+1-b,) for b in range(1,m+1)])
status("scaled five-row all")

for b in range(2,23):
    for gap in (6,10,20,40):
        a = b+gap
        test("cubic five-row all",(a+1,a,b+4,b+2,b),[(m,) for m in range(2,b+1)])
status("cubic five-row all")

for r,scales in [(4,(24,40,64)),(6,(16,24,32)),(8,(10,14,18)),
                 (10,(8,10,12)),(12,(5,7,9)),(14,(4,5)),(16,(2,3,4))]:
    group = "larger two-notch r="+str(r)
    for a in scales:
        if monotonic()-start > 235:
            print("ending after completed blocks",flush=True)
            raise SystemExit
        L = tuple(a*j for j in range(r,0,-1))
        b0,b1 = L[3]+1,L[2]
        c0,c1 = (L[4] if r>4 else 0)+1,L[3]
        test(group,L,product({b0,(b0+b1)//2,b1},{c0,(c0+c1)//2,c1}))
        status(group)
```
