```python
from fractions import Fraction as Q
from itertools import combinations
from math import comb, prod

def lattice(lam, mu):
    s, r = len(lam), len(mu)
    lo = mu + (0,) * (s-r)
    ideals = []
    for h in range(r, s+1):
        for parts in combinations(range(lam[0], 0, -1), h):
            p = parts + (0,) * (s-h)
            if all(a <= b <= c for a,b,c in zip(lo,p,lam)):
                ideals.append(p)
    ix = {p:j for j,p in enumerate(ideals)}
    edges = {}
    for j,p in enumerate(ideals):
        for u,b in enumerate(p):
            if b > lo[u]:
                lower = ix.get(p[:u] + (b-1,) + p[u+1:])
                if lower is not None:
                    edges.setdefault((u+1,b), []).append((lower,j))
    return len(ix), ix[lo], ix[lam], sorted(edges.items())

def class_slopes(lam, mu):
    s, r = len(lam), len(mu)
    k, d = s-r, sum(lam)-sum(mu)
    S = k-1
    n, bot, top, batches = lattice(lam,mu)
    # A packed digit counts fillings using a specified mask of bases.
    # No digit can exceed the number of unrestricted assignments.
    width = ((S+d)**d).bit_length()+1
    digit = (1 << width)-1
    w = [0]*n
    w[top] = 1
    # In suffix step h a new diagonal in row i has label t-S+h-1.
    # Its base is p=i-r+h-k, if positive. Mark the actual diagonal cell.
    for h in range(S,0,-1):
        for (i,b),pairs in reversed(batches):
            p = i-r+h-k
            if b==1 and i>r and p>0:
                shift = width * (1 << (p-1))
                for a,z in pairs:
                    w[a] += w[z] << shift
            else:
                for a,z in pairs:
                    w[a] += w[z]
    # At t=S+u the prefix of u threshold steps cannot use any base.
    v = [0]*n
    v[bot] = 1
    packed = []
    for u in range(d+1):
        total = sum(a*b for a,b in zip(v,w) if a and b)
        assert total.bit_length() <= width*(1<<S)
        packed.append(total)
        if u<d:
            for _,pairs in batches:
                for a,z in pairs:
                    v[z] += v[a]
    # Each class is polynomial here: the suffix is fixed and the prefix
    # is Z^(t-S), of degree at most d. Differentiate its interpolant at zero.
    nodes = range(S,S+d+1)
    H = sum((Q(1,x) for x in nodes), Q(0))
    weights = []
    for x in nodes:
        L0 = prod(Q(-y,x-y) for y in nodes if y!=x)
        weights.append(L0*(Q(1,x)-H))
    full = (1<<S)-1
    result = {}
    for missing in range(1<<S):
        shift = width*(full ^ missing)
        result[missing] = sum(c*((a>>shift)&digit) for c,a in zip(weights,packed))
    return result

def det(M):
    if not M:
        return 1
    M = [row[:] for row in M]
    sign, prev = 1, 1
    for i in range(len(M)-1):
        h = next((h for h in range(i,len(M)) if M[h][i]), None)
        if h is None:
            return 0
        if h!=i:
            M[i],M[h] = M[h],M[i]
            sign = -sign
        pivot = M[i][i]
        for h in range(i+1,len(M)):
            x = M[h][i]
            for j in range(i+1,len(M)):
                M[h][j] = (pivot*M[h][j]-x*M[i][j])//prev
        prev = pivot
    return sign*M[-1][-1]

def signed_cofactors(lam, mu):
    s, r = len(lam), len(mu)
    a = lam[0]-r-1
    def K(i,j):
        b = mu[i-2] if i<=r+1 else 1
        dx,dy = lam[j-1]-b,j-i
        return comb(dx+dy,dy) if min(dx,dy)>=0 else 0
    def kernel(j):
        c, e = lam[j-1], r+1-j
        value = Q(0)
        coef = 1
        for h in range(c):
            p = r+c-1-h
            beta = Q(1,(a+p+1)*comb(a+p,a))
            value += coef*beta*Q(p-a,p+a+2)
            coef = -coef*(e-h)//(h+1)
        return (-1)**r * value
    J = range(2,s+1)
    U = [[K(i,j) for j in J] for i in J]
    assert det(U)==1
    integrals = {j:kernel(j) for j in J}
    result = {0:Q(1,lam[0]*comb(lam[0]-1,r))}
    for i in range(r+2,s+1):
        term = Q(0)
        for j in J:
            minor = det([[K(h,l) for l in J if l!=j] for h in J if h!=i])
            # Laplace sign for extra rows (r+1,r+2) and columns (1,j).
            term += (-1)**j * minor * integrals[j]
        result[1<<(i-r-2)] = term
    return result

for m in (6,7):
    N = 2*m
    A = tuple(range(N,0,-2))
    def comp(p):
        return tuple(j for j in range(N,0,-1) if j not in p)
    for nu in ((),(1,),(2,)):
        for orient,lam,mu in (("original",A,nu),("reflected",comp(nu),comp(A))):
            direct = class_slopes(lam,mu)
            formula = signed_cofactors(lam,mu)
            for mask,v in direct.items():
                assert v==formula.get(mask,0), (m,nu,orient,mask,v,formula.get(mask,0))
            single = [direct[b] for b in sorted(direct) if b.bit_count()==1]
            total = sum(direct.values())
            assert total==Q(1,m*comb(N,m))
            print("m",m,"nu",nu,orient,"masks",len(direct),
                  "one-extra",str(direct[0]),"single omitted, in pivot order",
                  [str(x) for x in single],"two-extra sum",str(sum(single)),
                  "higher nonzero",sum(bool(v) for b,v in direct.items() if b.bit_count()>1),
                  "slope",str(total),flush=True)
```
