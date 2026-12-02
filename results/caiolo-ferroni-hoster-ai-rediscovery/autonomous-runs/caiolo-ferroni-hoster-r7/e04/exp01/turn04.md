```python
from functools import cache
from fractions import Fraction
from math import comb, factorial
from time import monotonic
from hashlib import sha256

# Beyond the all-part-size certificate through rank 55, test the
# hypothesized thin side directly: a=1,2,3,4, with no upper bound on b.
R, L = 150, 4
W = R*(2*R.bit_length()+6)
radix = 1 << W
mask = radix-1
C = [[comb(i,j) for j in range(i+1)] for i in range(R+1)]

@cache
def S(n,k):
    if k<0 or k>n:
        return 0
    return int(k==0) if n==0 else k*S(n-1,k)+S(n-1,k-1)

@cache
def assign(n,k,m):
    return sum((-1)**z*comb(k-m,z)*(k-z)**n for z in range(k-m+1))

@cache
def trans(x,y,l,k):
    ans = 0
    for m in range(max(int(l>0),k-min(x,y)),min(k,l)+1):
        v = S(l,m)*assign(x,k,m)*assign(y,k,m)
        quo,rem = divmod(v,factorial(k-m))
        assert not rem
        ans += quo
    return ans

def unpack(v,s):
    res = []
    for _ in range(s+1):
        z = v & mask
        if z>=radix//2:
            z -= radix
        res.append(z)
        v = (v-z)>>W
    assert v==0
    return tuple(res)

def matrix():
    return [[0]*R for _ in range(L+1)]

A = [[[0]*(min(p,q)+1) for q in range(R)] for p in range(L+1)]
old,older = matrix(),matrix()
old[0][0] = 1

def step(n):
    global old,older
    new = matrix()
    for p in range(min(L,n)+1):
        for q in range(n+1):
            new[p][q] = old[p][q]-(older[p][q]<<W)
    for p in range(1,min(L,n)+1):
        for q in range(max(1,n+1-p),n+1):
            k = p+q-n
            acc = [0]*n
            acc[0] = trans(p,q,0,k)
            for c in range(1,p+1):
                for d in range(1,q+1):
                    lo = max(1,c+d-n+1,k-min(p-c,q-d))
                    hi = min(c,d)
                    if lo<=hi:
                        m0 = C[p][c]*C[q][d]
                        for l in range(lo,hi+1):
                            v = trans(p-c,q-d,l,k)
                            if v:
                                acc[c+d-l] += (m0*v)*A[c][d][l]
            f,g = 0,0
            for z in acc:
                f,g = z+f-(g<<W),f
            val = (g<<W)-f
            new[p][q] += val
            A[p][q][k] = val
    old,older = new,old

def polynomials(r,a):
    n = r-1
    h = r+1-a
    U = [(-1)**n*sum(C[a][p]*old[p][q] for p in range(a+1)) for q in range(r)]
    return [unpack(sum(C[h][v]*U[j+v] for v in range(min(h,n-j)+1)),n//2)
            for j in range(r)]

def signat(P,v):
    # Sign of 2^(e*deg P) P(-m/2^e); the grid is dyadic.
    m,e = v
    out = P[-1]
    shift = 0
    for c in reversed(P[:-1]):
        shift += e
        out = (c<<shift)-m*out
    return (out>0)-(out<0)

def grid(r,mesh):
    vs = []
    for e in range(-r-3,2*r.bit_length()+3):
        div = mesh if e>=-32 else max(1,mesh//16)
        for j in range(div):
            v = Fraction((div+j)<<max(e,0),div<<max(-e,0))
            vs.append((v.numerator,v.denominator.bit_length()-1))
    return vs

def certify(r,groups):
    s = (r-1)//2
    ps = [p for g in groups for p in g]
    if not all(p[0]>0 and p[-1]>0 for p in ps):
        return None
    samples = list(dict.fromkeys([groups[0][0],groups[-1][0],groups[0][-1],groups[-1][-1]]))
    passed = {}
    for mesh in (4,16,64,256):
        points = grid(r,mesh)
        lookup = {}
        while True:
            runs = [[1,[]]]
            for v in points:
                if v not in lookup:
                    lookup[v] = signat(samples[0],v)
                sg = lookup[v]
                if sg and all(signat(p,v)==sg for p in samples[1:]):
                    if runs[-1][0]!=sg:
                        runs.append([sg,[]])
                    runs[-1][1].append(v)
            if runs[-1][0]!=(-1)**s:
                runs.append([(-1)**s,[]])
            if len(runs)!=s+1:
                break
            cuts = [z[len(z)//2] for sg,z in runs[1:-1]]
            for i,v in enumerate(cuts,1):
                sg = (-1)**i
                if passed.get(v)==sg:
                    continue
                bad = next((p for p in ps if signat(p,v)!=sg),None)
                if bad is not None:
                    samples.append(bad)
                    break
                passed[v] = sg
            else:
                return mesh,cuts
    return None

start = monotonic()
digest = sha256()
count = 0
for n in range(1,R):
    step(n)
    r = n+1
    if r in (5,13,25):
        if r==5:
            assert polynomials(5,3)[0]==(31,357,175)
        # Compare the thin-side calculation to the Boolean Eulerian control.
        p = polynomials(r,1)[0]
        assert sum(c*(1<<(n-2*j)) for j,c in enumerate(p))==factorial(r)
    if r<=55:
        continue
    groups = [polynomials(r,a) for a in range(1,L+1)]
    cert = certify(r,groups)
    if cert is None:
        print("common mesh failed",r,flush=True)
        for a,g in enumerate(groups,1):
            single = certify(r,[g])
            print("fixed side",a,"separated",single is not None,flush=True)
            if single is None:
                import sympy as sp
                t = sp.Symbol("t")
                for e in (0,1,2,5,10,50,1000,10**9):
                    coeffs = [sum(comb(e,j)*g[j][i] for j in range(min(e,n)+1))
                              for i in range(n//2+1)]
                    f = sp.Poly.from_list(coeffs[::-1],t).sqf_part()
                    nr = f.count_roots(-sp.oo,0)
                    print("Sturm",r,a,r+1-a+e,"distinct roots",f.degree(),
                          "negative",nr,flush=True)
                    if nr!=f.degree():
                        print("CANDIDATE gamma",coeffs,flush=True)
                        break
        break
    mesh,cuts = cert
    digest.update(repr((r,cuts)).encode("ascii"))
    count += r*L
    stop = monotonic()-start > 185
    if r==56 or r%5==0 or r==R or stop:
        print("certified through",r,"thin-side coefficient polynomials",count,
              "mesh",mesh,"cut digest",digest.hexdigest()[:20],
              "seconds",round(monotonic()-start,1),flush=True)
    if r in (100,R) or stop:
        print("last rank cuts (-t)",tuple(str(Fraction(m,1<<e)) for m,e in cuts),flush=True)
    if stop:
        break
```
