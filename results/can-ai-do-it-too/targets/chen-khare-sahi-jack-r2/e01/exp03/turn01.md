```python
from fractions import Fraction as Q
from functools import cache
from math import comb, factorial, gcd, lcm, prod
from sympy import Matrix

@cache
def parts(d, cap):
    if not d:
        return ((),)
    return tuple((a,) + b for a in range(min(d, cap), 0, -1)
                 for b in parts(d-a, a))

@cache
def covers(d):
    shapes = parts(d, d)
    below = {a: {b for b in shapes if a != b and
                 all(sum(a[:k]) >= sum(b[:k]) for k in range(1, d+1))}
             for a in shapes}
    return tuple((a, b) for a in shapes for b in shapes if b in below[a]
                 and not any(b in below[c] for c in below[a]))

def schur(a, e, h):
    # Use the smaller of Jacobi-Trudi and dual Jacobi-Trudi.
    seq = h
    if a[0] < len(a):
        a = tuple(sum(v >= j for v in a) for j in range(1, a[0]+1))
        seq = e
    t = len(a)
    @cache
    def det(cols):
        if not cols:
            return 1
        i = t-len(cols)
        return sum((-1)**k * seq[a[i]-i+j] * det(cols[:k]+cols[k+1:])
                   for k,j in enumerate(cols) if a[i]-i+j >= 0)
    return det(tuple(range(t)))

@cache
def dimension(a, n):
    b = a + (0,)*(n-len(a))
    pairs = [(i,j) for j in range(n) for i in range(j)]
    num = prod(b[i]-b[j]+j-i for i,j in pairs)
    den = prod(j-i for i,j in pairs)
    assert num % den == 0
    return num//den

def evaluate(n, shapes, e):
    p, h = [0], [1]
    for j in range(1, n+1):
        p.append((-1)**(j-1)*j*e[j] +
                 sum((-1)**(i-1)*e[i]*p[j-i] for i in range(1,j)))
        h.append(sum((-1)**(i-1)*e[i]*h[j-i] for i in range(1,j+1)))
    @cache
    def distinct(a):
        if not a:
            return 1
        t, b = a[0], a[1:]
        return p[t]*distinct(b) - sum(
            distinct(tuple(sorted(b[:i]+(u+t,)+b[i+1:], reverse=True)))
            for i,u in enumerate(b))
    m = {a: Q(distinct(a), factorial(n)//factorial(n-len(a))) for a in shapes}
    s = {a: Q(schur(a,e,h), dimension(a,n)) for a in shapes}
    for j in range(1,n+1):
        assert m[(1,)*j] == s[(1,)*j] == Q(e[j],comb(n,j))
    return m,s

def sub(a,b):
    return tuple(x-y for x,y in zip(a,b))

def primitive(row):
    den = lcm(*(x.denominator for x in row))
    a = tuple(int(den*x) for x in row)
    g = gcd(*a) or 1
    return tuple(x//g for x in a)

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def run(n,r):
    k = n//2
    q = n-k
    e = [sum(comb(r,i)*comb(n-r,j-i)*4**i
             for i in range(max(0,j-n+r),min(j,r)+1)) for j in range(n+1)]
    shapes = [a for d in range(1,n+1) for a in parts(d,d)]
    edges = [edge for d in range(2,n+1) for edge in covers(d)]
    samples = [evaluate(n,shapes,e)]
    for j in range(k+1,n+1):
        f = e.copy()
        f[j] += 1
        samples.append(evaluate(n,shapes,f))
    # Since 2(k+1)>n, these exact first differences recover the full affine rows.
    def rows(t):
        return {a: (samples[0][t][a],) +
                tuple(z[t][a]-samples[0][t][a] for z in samples[1:])
                for a in shapes}
    M,S = rows(0),rows(1)
    source = list(M.values()) + [sub(M[a],M[b]) for a,b in edges]
    assert all(v[0] >= 0 for v in source)
    real = sorted({primitive(v) for v in source if any(v[1:])})
    m = len(real)
    A = real + [(0,)+tuple(int(i==j) for j in range(q)) for i in range(q)]

    # Exact slack-variable simplex. At basis B, z=N/L and column H_j/L
    # is the direction that increases slack B[j] while fixing the others.
    @cache
    def vertex(B):
        inv = Matrix([A[i][1:] for i in B]).inv()
        L = lcm(*(int(x.q) for x in inv))
        H = [tuple(int(L*inv[i,j]) for i in range(q)) for j in range(q)]
        N = tuple(-sum(H[j][i]*A[b][0] for j,b in enumerate(B))
                  for i in range(q))
        slack = [v[0]*L + dot(v[1:],N) for v in real]
        assert min(slack) >= 0
        return L,H,N,slack

    def pivot(B,j):
        L,H,N,slack = vertex(B)
        best = None
        for i,v in enumerate(real):
            dec = -dot(v[1:],H[j])
            if dec > 0 and (best is None or slack[i]*den < slack[best]*dec):
                best,den = i,dec
        # The region is bounded: 0 <= p_j <= p_1*p_{j-1} by the
        # one-part and (j-1,1) monomial constraints for j >= 2.
        assert best is not None and best not in B
        return tuple(sorted(B[:j]+B[j+1:]+(best,)))

    B = tuple(range(m,m+q))
    while max(B) >= m:
        B = pivot(B,next(j for j,b in enumerate(B) if b >= m))

    first = ((n-2,2),(n-2,1,1))
    order = [first] + [ab for ab in covers(n) if ab != first] + [
        ab for ab in edges if sum(ab[0]) < n]
    assert len(set(order)) == len(order) == len(edges)
    minima = {}
    for a,b in order:
        obj = sub(S[a],S[b])
        c = primitive(obj)[1:]
        while True:
            L,H,N,slack = vertex(B)
            costs = [dot(c,col) for col in H]
            j = next((j for j,v in enumerate(costs) if v < 0),None)
            if j is None:
                break
            B = pivot(B,j)  # smallest-index entering and tied leaving slack
        # Exact primal feasibility and nonnegative reduced costs certify optimality.
        value = obj[0] + Q(dot(obj[1:],N),L)
        minima[a,b] = value
        if value < 0:
            f = e[:k+1] + [e[k+1+j]+Q(N[j],L) for j in range(q)]
            mv,sv = evaluate(n,shapes,f)
            singles = list(mv.values())
            diffs = [mv[u]-mv[v] for u,v in edges]
            assert min(singles+diffs) >= 0 and sv[a]-sv[b] == value
            print("COUNTEREXAMPLE n,r,lambda,mu:",n,r,a,b)
            print("e_1,...,e_n:",*[str(x) for x in f[1:]])
            print("normalized Schurs and difference:",sv[a],sv[b],value)
            print("source counts (monomials,covers):",len(singles),len(diffs))
            print("source minima (monomials,covers,combined):",
                  min(singles),min(diffs),min(singles+diffs),flush=True)
            return True

    top = [(minima[ab],ab) for ab in covers(n)]
    pos = [(v,ab) for v,ab in top if v > 0]
    print("n,r =",n,r,"; degree-n covers =",len(top),
          "; family minimum =",str(minima[first]),
          "; overall degree-n minimum =",str(min(v for v,ab in top)),
          "; zero minima =",sum(v==0 for v,ab in top),
          "; smallest strictly positive =",str(min(pos)[0]) if pos else "none",
          "; attaining pair =",min(pos)[1] if pos else None,
          "; covers through n =",len(minima),
          "; negatives through n = 0",flush=True)
    return False

def main():
    for n in range(6,11):
        for r in (1,n//2):
            if run(n,r):
                return
    print("ALL TEN SLICES CERTIFIED",flush=True)

main()
```
