```python
from collections import defaultdict
from functools import cache
from fractions import Fraction
from itertools import permutations
from math import prod
from importlib.util import find_spec

print("optional arithmetic:", {m: bool(find_spec(m)) for m in ("flint", "gmpy2")}, flush=True)

def digits(z, w):
    B = 1 << w
    out = []
    while z:
        c = z & (B-1)
        if c >= B//2:
            c -= B
        out.append(c)
        z = (z-c) >> w
    return out or [0]

# Independent primal check at t=2: vertical Pieri in each of the two bases.
def primal(a, k):
    n = 3*a
    def cols(lam):
        return tuple(sum(v >= j for v in lam) for j in range(1, max(lam, default=0)+1))
    @cache
    def layer(lam, h, q):
        out = {}
        # A vertical strip chooses an initial segment of each equal-part block.
        def visit(i, left, prefix):
            if i == len(lam):
                tau = tuple(prefix + [1]*left)
                rows = {r for r in range(len(tau)) if r >= len(lam) or tau[r] != lam[r]}
                addedcols = {tau[r] for r in rows}
                c0, c1 = cols(lam), cols(tau)
                weight = Fraction(1)
                for r, v in enumerate(lam):
                    if r in rows:
                        continue
                    for j in addedcols:
                        if j > v:
                            continue
                        ar = v-j
                        l0, l1 = c0[j-1]-r-1, c1[j-1]-r-1
                        weight *= Fraction((1-q**ar*2**(l1+1))*(1-q**(ar+1)*2**l0),
                                           (1-q**(ar+1)*2**l1)*(1-q**ar*2**(l0+1)))
                out[tau] = weight
                return
            v = lam[i]
            end = i+1
            while end < len(lam) and lam[end] == v:
                end += 1
            for z in range(min(left,end-i)+1):
                visit(end,left-z,prefix+[v+1]*z+[v]*(end-i-z))
        visit(0,h,[])
        return out
    def erow(rho, q):
        row = {(): 1}
        for h in cols(rho):
            nxt = defaultdict(Fraction)
            for lam, c in row.items():
                for tau, d in layer(lam,h,q).items():
                    nxt[tau] += c*d
            row = nxt
        return row
    targets = [tuple([2]*b+[1]*(n-2*b)) for b in range(n//2+1)]
    trans = {}
    shapes = sorted(tuple([3]*i+[2]*j+[1]*(n-3*i-2*j))
                    for i in range(a+1) for j in range((n-3*i)//2+1))
    for rho in shapes:
        mac, hl = erow(rho,2**k), erow(rho,0)
        assert mac.pop(rho) == 1
        trans[rho] = [hl.get(mu,0)-sum(v*trans[s][b] for s,v in mac.items())
                      for b,mu in enumerate(targets)]
    hook = prod(2**(k*j+r)-1 for j in range(3) for r in range(1,a+1))
    return [hook*c for c in trans[(3,)*a]]

def literal(a, k):
    n = 3*a
    hs = [k*j+r for j in range(3) for r in range(1,a+1)]
    # Uniform l1 bound on the CT numerator: product of the hook values at 1,
    # 2^(6k) for Delta, and a bound on all interlacing-pattern weights at 1.
    bound = prod(hs) * (n+1)**3 * (1 << (6*k+2*n))
    w = bound.bit_length()+32
    B = 1 << w
    H = prod(((1 << (w*h))-1)//(B-1) for h in hs)
    @cache
    def G(m,j):
        if j == 0 or j == m:
            return 1
        return G(m-1,j-1) + (G(m-1,j) << (j*w))
    delta = {(0,0): 1}
    for s in range(k):
        for dx,dy in [(1,-1),(-1,1),(1,0),(-1,0),(0,1),(0,-1)]:
            nxt = delta.copy()
            for (i,j),v in delta.items():
                key = (i+dx,j+dy)
                nxt[key] = nxt.get(key,0) - (v << (s*w))
            delta = nxt
    D = delta[0,0]
    dl1 = sum(map(abs,digits(D,w)))
    answer = []
    for b in range(n//2+1):
        p = n-b
        ct = 0
        for i in range(b,p+1):
            for j in range(b+1):
                z = n-i-j
                weight = G(p-b,i-b)*G(b,j)
                for u in range(max(j,(i+j+1)//2), min(i,i+j-z)+1):
                    v = i+j-u
                    mult = 1 if u==z else (3 if u==v or v==z else 6)
                    ct += mult*weight*G(i-j,u-j)*delta.get((a-u,a-v),0)
        value, rem = divmod(H*ct,D)
        assert not rem, (a,b,k,"division")
        c = digits(value,w)
        # Equality at B plus this l1 bound certifies the polynomial identity
        # D*C = H*ct over Z[t], not just an integer division at one point.
        assert bound + dl1*sum(map(abs,c)) < B
        if b == 0:
            control = (1 << (w*n*k))*prod(((1 << (w*h))-1)//(B-1) for h in range(1,n+1))
            assert value == control
        answer.append(c)
    return answer

tot = pos = zeros = 0
for a in range(1,5):
    for k in range(1,11):
        pol = literal(a,k)
        other = primal(a,k)
        for b,c in enumerate(pol):
            assert sum(v << i for i,v in enumerate(c)) == other[b], (a,b,k,"Pieri")
            assert min(c)>=0, (a,b,k,[(i,v) for i,v in enumerate(c) if v<0][:1])
            tot += 1
            pos += sum(v>0 for v in c)
            zeros += c.count(0)
            if (a,b,k) in [(1,1,2),(4,5,4)]:
                lo = next(i for i,v in enumerate(c) if v)
                print("sample a,b,k; support endpoints, middle d and A:",a,b,k,lo,len(c)-1,
                      (lo+len(c)-1)//2,c[(lo+len(c)-1)//2], flush=True)
    print("small a complete:",a, flush=True)
print("control polynomials, positive, zero:",tot,pos,zeros)
```
