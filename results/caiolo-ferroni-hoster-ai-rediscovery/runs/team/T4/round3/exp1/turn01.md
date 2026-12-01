```python
from math import comb, prod
import numpy as np
import sympy as sp

Q = sp.Symbol("q")
shapes = [(1, 2, 5), (2, 2, 4)]
names = ("full", "open", "delete-C")
# Indices 0..6: nonzero projection support mask 1..7; 7: exceptional plane.
ind = [(1, *(int(bool(s & (1 << i))) for i in range(3))) for s in range(1, 8)]
ind.append((2, 1, 1, 1))
hom1 = np.array([
    [int((t & ~s) == 0) if s < 8 and t < 8 else
     max(0, s.bit_count()-1) if s < 8 else
     int(t.bit_count() == 1) if t < 8 else 1
     for t in range(1, 9)] for s in range(1, 9)], dtype=int)

def diagrams(shape):
    out = []
    def visit(i, dims, mult):
        if i == 8:
            out.append((sum(dims), dims, mult))
            return
        d = ind[i]
        lim = min((b-v)//w for v,b,w in zip(dims, (6,*shape), d) if w)
        for k in range(lim+1):
            visit(i+1, tuple(v+k*w for v,w in zip(dims,d)), mult+(k,))
    visit(0, (0,0,0,0), ())
    out.sort()
    a,b,c = shape
    out.append((16, (8,a,b,c), (a,b,0,c,0,0,0,0)))
    mult = np.array([m for _,_,m in out], dtype=int)
    powers = (mult[:-1] @ hom1 @ mult.T).tolist()
    ranks = [v[0] for _,v,_ in out]
    keep = [[],[],[]]
    for j,(_,_,m) in enumerate(out[:-1]):
        full = m[6] == 0
        lost = m[3] > 0 and sum(m) == m[2]+m[3]
        for K, ok in zip(keep, (full, full and not m[2], full and not lost)):
            if ok:
                K.append(j)
    return powers, ranks, keep

def gauss(n,k,q):
    return prod(q**n-q**i for i in range(k)) // prod(q**k-q**i for i in range(k))

def counts(data,q):
    powers, ranks, _ = data
    p = [q**v for v in range(1+max(map(max,powers)))]
    M = [[p[v] for v in row] for row in powers]
    n = len(M)
    # Hom = Epi * Sub. Extract the unit upper factor before flat filtering.
    for k,row in enumerate(M):
        pivot = row[k]
        assert pivot > 0
        nz = []
        for j in range(k+1,n+1):
            if row[j]:
                v,r = divmod(row[j],pivot)
                assert r == 0 and v > 0
                row[j] = v
                nz.append((j,v))
        row[k] = 1
        for i in range(k+1,n):
            lower = M[i]
            e = lower[k]
            if e:
                assert e > 0
                for j,v in nz:
                    lower[j] -= e*v
                lower[k] = 0
    for j,r in enumerate(ranks):
        totals = [0]*7
        for i in range(min(j+1,n)):
            totals[ranks[i]] += M[i][j]
        assert all(totals[k] == gauss(r,k,q) for k in range(min(6,r)+1))
    return M

def gamma(M, ranks, K):
    top = len(M)
    F, beta_part = {}, {}
    for j in [*sorted(K,key=lambda i:ranks[i]),top]:
        r = 7 if j == top else ranks[j]
        if r == 0:
            F[j] = [1]
            continue
        sums = [[0]*(k+1) for k in range(r)]
        b = 1
        for i,fi in F.items():
            n = M[i][j]
            if not n:
                continue
            k = ranks[i]
            assert k < r
            for l,v in enumerate(fi):
                sums[k][l] += n*v
            if i in beta_part:
                b -= n*beta_part[i]
        if r in (2,4,6):
            beta_part[j] = b
        fj = [0]*(r+1)
        for k,vals in enumerate(sums):
            g = r-k
            sign = (-1)**(g+1)
            for l,v in enumerate(vals):
                for h in range(l,l+g+1):
                    fj[h] += sign*v
        F[j] = fj
    H = F[top][:]
    for k,vals in enumerate(sums):
        for l,v in enumerate(vals):
            H[l+7-k] += (-1)**(7-k)*v
    assert H.pop() == 0 and H == H[::-1]
    G = []
    for k in range(4):
        G.append(H[k])
        for h in range(7-2*k):
            H[k+h] -= G[k]*comb(6-2*k,h)
    assert not any(H) and G[-1] == -b
    return G

def disc(g):
    a,b,c,d = g
    return b*b*c*c-4*a*c**3-4*d*b**3-27*a*a*d*d+18*a*b*c*d

def interpolate(xs,ys):
    vals = ys[:]
    cs = [vals[0]]
    for k in range(1,len(xs)):
        dv = [divmod(vals[i+1]-vals[i],xs[i+k]-xs[i]) for i in range(len(vals)-1)]
        assert all(r == 0 for _,r in dv)
        vals = [v for v,_ in dv]
        cs.append(vals[0])
    f = sp.Poly(0,Q,domain=sp.ZZ)
    for x,c in reversed(list(zip(xs,cs))):
        f = f*sp.Poly(Q-x,Q)+c
    return f

# A restricted flag count is polynomial (Dynkin Hall polynomials), and is
# bounded by the ambient rank-1-through-6 flag count of degree 7+...+2=27.
xs = list(sp.primerange(2,120))[:29]
for shape in shapes:
    data = diagrams(shape)
    _,ranks,keep = data
    print("shape",shape,"unfiltered proper types",len(ranks)-1,
          "flat types",list(map(len,keep)),flush=True)
    samples = [[],[],[]]
    for q in xs:
        M = counts(data,q)
        a,b,c = shape
        lost = set(keep[0])-set(keep[2])
        for k in range(1,7):
            expected = sum(gauss(c,k-u,q)*gauss(a,u,q)*gauss(b,u,q)*
                           prod(q**u-q**i for i in range(u))
                           for u in range(min(a,b)+1) if 1 <= k-u <= c)
            assert sum(M[i][-1] for i in lost if ranks[i]==k) == expected
        for s,K in enumerate(keep):
            g = gamma(M,ranks,K)
            samples[s].append(g)
            if q == 2:
                print(names[s],"q=2 G",g,"disc",disc(g),flush=True)
    for s,rows in enumerate(samples):
        P = [interpolate(xs[:-1],[g[k] for g in rows[:-1]]) for k in range(4)]
        assert [p.eval(xs[-1]) for p in P] == rows[-1]
        e = min(min(m[0] for m,_ in p.terms()) for p in P)
        P = [p.exquo(sp.Poly(Q**e,Q)) for p in P]
        D = disc(P)
        shift = sp.Poly(Q+2,Q)
        signs = [(p.degree(),min(p.compose(shift).all_coeffs())) for p in [*P,D]]
        print(names[s],"common q power",e,"reduced gamma ascending",
              [[int(v) for v in reversed(p.all_coeffs())] for p in P],flush=True)
        print("degrees and minimum shifted coefficients (g0,g1,g2,g3,disc)",signs,flush=True)
```
