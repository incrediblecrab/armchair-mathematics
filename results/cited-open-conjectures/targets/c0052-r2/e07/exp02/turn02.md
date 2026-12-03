```python
from math import comb, factorial
from fractions import Fraction as Q
from functools import cache
from collections import Counter
from sympy import integer_nthroot

# Certify the last insertion uniformly beyond a finite cutoff. Keep the
# incoming degree and monomial separate; do not assume group interlacing.
@cache
def kernels(a, i, k):
    b = k-a
    terms = [[], [], []]
    for l in sorted({i, 2*a-i}):
        j = 2*a-l
        terms[0].append((l+b, j+b, 0, 1))
        if b:
            if l:
                terms[1].append((l+b-1, j+b, 0, l))
            if j:
                terms[1].append((l+b, j+b-1, 1, j))
            if a:
                terms[2].append((l+b, j+b, 0, 4*a))
    ans = []
    for kind, ts in enumerate(terms):
        if not ts:
            continue
        # delay is subtracted from the block size before [w^n].
        delay, h = b+kind, 2*k+int(kind == 2)
        c = Counter()
        for l, j, shift, weight in ts:
            for u in range(l+1):
                for v in range(j+1):
                    c[l-u+v+shift, u+v] += weight*comb(l,u)*comb(j,v)
        ans.append((kind, delay, h, tuple((y,w,z) for (y,w),z in c.items())))
    return tuple(ans)

def vector(K, k, q):
    _, delay, h, terms = K
    out = [0]*(2*k+1)
    for y, w, z in terms:
        n = q-delay-w
        if n >= 0 and n%2 == 0:
            out[y] += z*(comb(n//2+h-1, h-1) if h else int(n == 0))
    return out

def gamma(v, s):
    row = v[s::2]
    assert len(row) == 5 and row == row[::-1]
    assert not any(v[1-s::2])
    A,B,C = row[:3]
    return A, B-4*A, C-2*B+2*A

def forms(v, s):
    x,y,z = gamma(v,s)
    return x, -16*x+4*y-z, z  # G(0), -16 G(-1/4), [v^2]G

def certify(s, sigma, start):
    k = 4+s
    mins = [None]*3
    count = coords = 0
    for a in range(1,k+1):
        for i in range(sigma,a+1,2):
            for K in kernels(a,i,k):
                _,delay,h,terms = K
                assert start >= delay + max(w for _,w,_ in terms)
                # At q=start+2n, every entry is polynomial in n of degree
                # at most h-1. Forward differences give its Newton expansion.
                seq = [forms(vector(K,k,start+2*n),s) for n in range(h)]
                for col in range(3):
                    v = [f[col] for f in seq]
                    while v:
                        if v[0] <= 0:
                            return None
                        mins[col] = v[0] if mins[col] is None else min(mins[col],v[0])
                        coords += 1
                        v = [y-x for x,y in zip(v,v[1:])]
                count += 1
    return count, coords, mins

cut = {}
for s in (0,1):
    for sigma in (0,1):
        for base in (16,24,32,48,64,96,128,256,512,1024,2048,4096):
            start = base + ((s-sigma-base)%2)
            result = certify(s,sigma,start)
            if result is not None:
                cut[s,sigma] = start
                print("s, prefix parity, q cutoff, (kernels, Newton coordinates, minima):",
                      s,sigma,start,result)
                break
        assert (s,sigma) in cut

# Exact residual check for all fixed block parities, rounding each scaled
# block down to its prescribed parity. Skip nonpositive blocks and i<0.
def insert(rows,m,r,K):
    ans = {}
    for k in range(min(K,(m+r+1)//2)+1):
        out = [0]*(2*k+1)
        for a,row in rows.items():
            if a>k:
                continue
            e,b = m+1-2*a,k-a
            if b and r-b+e-1 < b-1:
                continue
            c = comb(r-b+e-1,b-1) if b else 1
            v = [0]*len(out)
            assert row == row[::-1]
            for i in range(a+1):
                if not row[i]:
                    continue
                for ker in kernels(a,i,k):
                    f = row[i]*(e if b and ker[0]==0 else 1)
                    for y,z in enumerate(vector(ker,k,r)):
                        v[y] += f*z
            den = b or 1
            assert all(c*z%den == 0 for z in v)
            out = [x+c*z//den for x,z in zip(out,v)]
        if any(out):
            ans[k] = out
    return ans

def exact(profile,s):
    rows,m,k = {0:[1]},0,4+s
    for r in profile:
        rows = insert(rows,m,r,k)
        m += r
    return gamma(rows.get(k,[0]*(2*k+1)),s)

assert exact((2,2,4),0) == (1,179,288)
assert exact((2,2,5),1) == (1,82,100)

grid = 10**80
def root(x,d):
    n = int(integer_nthroot(x.numerator*grid**d//x.denominator,d)[0])
    return Q(n,grid),Q(n+1,grid)

def C(a,L):
    return sum(Q(2*h,factorial(h)*factorial(2*h-1)*factorial(a-h)*factorial(2*a))
               *L**(3*a-h-1) for h in range(1,a+1))

def rounded(bounds, mult, parity):
    a,b = [2*((x*mult-parity)//2)+parity for x in bounds]
    assert a == b
    return a

for s in (0,1):
    k = 4+s
    L = root(Q(1,factorial(2*k-1)),k-1)
    M = (root(factorial(k)*C(k,L[0])/L[0],k-1)[0],
         root(factorial(k)*C(k,L[1])/L[1],k-1)[1])
    p = 1
    while M[0]*p**9 < max(cut[s,0],cut[s,1])+2:
        for rp in (0,1):
            sigma = (p+rp)%2
            r = rounded(L,p**3,rp)
            q = rounded(M,p**9,(s-sigma)%2)
            if min(r,q)<1 or (p+r+q)//2<4 or q>=cut[s,sigma]:
                continue
            x,y,z = exact((p,r,q),s)
            delta = y*y-4*x*z
            print("residual profile, i, gamma, discriminant:",
                  (p,r,q),(p+r+q)//2-4,(x,y,z),delta)
            assert min(x,y,z)>0 and delta>0
        p += 1
    print("s, first p past all residual cutoffs:",s,p)
```
