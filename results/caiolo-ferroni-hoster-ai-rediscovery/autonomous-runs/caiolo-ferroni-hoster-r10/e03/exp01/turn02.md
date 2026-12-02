```python
from collections import Counter
from functools import cache
from itertools import combinations_with_replacement
from math import comb, factorial
from time import monotonic

# Interpolate gamma coefficients in q, then certify absence of root
# collisions for all q >= 2, not just the four initial field sizes.
M = 7
def rk(F):
    return sum(F[:3])-F[3]

types = sorted(((a,b,c,t) for a,b,c in combinations_with_replacement(range(M+1),3)
                for t in range(a+1) if b+c-t <= M), key=rk)
targets = [F for F in types if rk(F)>=9]
def bound(F):
    return sum(comb(a,2) for a in F[:3])

def evaluate(q):
    Q = [q**i for i in range(3*M*M+1)]
    L = [(Q[i]-1)//(q-1) for i in range(M+1)]
    gauss = [[1]]
    for n in range(1,M+1):
        gauss.append([1]+[gauss[n-1][k-1]+Q[k]*gauss[n-1][k]
                          for k in range(1,n)]+[1])
    gl = [1]
    for i in range(1,M+1):
        gl.append(gl[-1]*Q[i-1]*(Q[i]-1))

    @cache
    def core(t):
        # Inside T/S, choose disjoint I,J, then K meeting I+J in
        # the graph of an isomorphism between two ell-spaces.
        out = Counter()
        for s in range(t+1):
            h = t-s
            for i in range(h+1):
                for j in range(h-i+1):
                    n = gauss[t][s]*gauss[h][i]*gauss[h-i][j]*Q[i*j]
                    for ell in range(min(i,j)+1):
                        z = n*gauss[i][ell]*gauss[j][ell]*gl[ell]
                        for v in range(h-i-j+1):
                            out[i+s,j+s,ell+v+s,s] += (
                                z*gauss[h-i-j][v]*Q[(i+j-ell)*v])
        return out

    @cache
    def lift(t, arms):
        if not arms:
            return core(t)
        axis = len(arms)-1
        e = arms[-1]-t
        prev = lift(t, arms[:-1])
        if not e:
            return prev
        out = Counter()
        for U,n in prev.items():
            b = U[axis]
            for j in range(e+1):
                V = U[:axis]+(b+j,)+U[axis+1:]
                out[V] += n*gauss[e][j]*Q[(t-b)*j]
        return out

    G, answer = {(0,0,0,0):(1,)}, {}
    for F in types[1:]:
        r, t = rk(F), F[3]
        counts = Counter()
        for (a,b,c,s),n in lift(t,F[:3]).items():
            counts[(*sorted((a,b,c)),s)] += n
        assert counts.pop(F)==1
        rows = {}
        for S,n in counts.items():
            s = rk(S)
            row = rows.setdefault(s,[0]*(s+1))
            for i,v in enumerate(G[S]):
                row[i] += n*v
        g,h = [0]*(r+1),[0]*(r+1)
        for s,row in rows.items():
            d = r-s
            for i,v in enumerate(row):
                z = (-1)**d*v
                h[i+d] += z
                for j in range(i,i+d+1):
                    g[j] -= z
        G[F] = tuple(g)
        h = [u+v for u,v in zip(h,g)]
        assert h.pop()==0 and h==h[::-1]
        if r>=9:
            p = []
            for i in range((r-1)//2+1):
                p.append(h[i]-sum(v*comb(r-1-2*j,i-j) for j,v in enumerate(p)))
            answer[F] = tuple(p)
    lift.cache_clear()
    core.cache_clear()
    return answer

def interpolate(vals, start):
    # Coefficients in X of P(X) from P(start),P(start+1),...
    row, newton, fac = list(vals), [], 1
    while row and any(row):
        k = len(newton)
        if k:
            fac *= k
        a, rem = divmod(row[0],fac)
        assert not rem
        newton.append(a)
        row = [y-x for x,y in zip(row,row[1:])]
    p = []
    for i in reversed(range(len(newton))):
        c = -(start+i)
        p = [newton[i]+c*(p[0] if p else 0)]+[
            p[j-1]+c*p[j] for j in range(1,len(p))]+p[-1:]
    return p

def val(p,z):
    a = 0
    for v in reversed(p):
        a = a*z+v
    return a

def shift(p,k):
    a = []
    for v in reversed(p):
        a = [v+k*(a[0] if a else 0)]+[
            a[j-1]+k*a[j] for j in range(1,len(a))]+a[-1:]
    return a

def bezout(A):
    d = len(A)-1
    D = [i*A[i] for i in range(1,d+1)]+[0]
    B = [[0]*d for _ in range(d)]
    for i in range(1,d+1):
        for j in range(i):
            c = A[i]*D[j]-A[j]*D[i]
            for k in range(i-j):
                B[i-1-k][j+k] += c
    return B

def determinant(B, positive=False):
    B = [row[:] for row in B]
    n, sign, den = len(B), 1, 1
    for k in range(n-1):
        if not B[k][k]:
            if positive:
                raise ArithmeticError("nonpositive leading principal minor")
            s = next((s for s in range(k+1,n) if B[s][k]),None)
            if s is None:
                return 0
            B[s],B[k] = B[k],B[s]
            sign = -sign
        a = B[k][k]
        if positive:
            assert a>0
        for i in range(k+1,n):
            for j in range(k+1,n):
                B[i][j] = (a*B[i][j]-B[i][k]*B[k][j])//den
        den = a
    if positive:
        assert B[-1][-1]>0
    return sign*B[-1][-1]

def det_bounds(P):
    d = len(P)-1
    v = [next(i for i,a in enumerate(p) if a) for p in P]
    w = [len(p)-1 for p in P]
    lo = [[10**6]*d for _ in range(d)]
    hi = [[-10**6]*d for _ in range(d)]
    for i in range(1,d+1):
        for j in range(i):
            ids = [(i,j+1)]+([(j,i+1)] if i<d else [])
            for k in range(i-j):
                a,b = i-1-k,j+k
                lo[a][b] = min(lo[a][b],*(v[u]+v[w0] for u,w0 in ids))
                hi[a][b] = max(hi[a][b],*(w[u]+w[w0] for u,w0 in ids))
    def assign(C,op):
        @cache
        def rec(mask):
            i = mask.bit_count()
            return (0 if i==d else
                    op(C[i][j]+rec(mask|1<<j) for j in range(d) if not mask>>j&1))
        return rec(0)
    return assign(lo,min),assign(hi,max)

start = monotonic()
Bmax = max(map(bound,targets))
samples = [evaluate(q) for q in range(2,Bmax+4)]
assert samples[0][(5,5,5,5)] == (
    392167424,32461837568,330916299040,685224265744,237280705614)
print("independent subflat formula matched rank-10 sample; interpolation seconds",
      round(monotonic()-start,2),flush=True)

stats, issues = {}, []
for F in sorted(targets,key=lambda F:(F[1]+F[2]-F[3],rk(F),F)):
    m = F[1]+F[2]-F[3]
    b = bound(F)
    # Counts are polynomials by the Gaussian/graph formula. Chains of any
    # fixed dimension pattern inject into triples of complete arm flags,
    # so their counts, hence gamma coefficients, have q-degree <= b.
    P = [interpolate([s[F][i] for s in samples[:b+1]],2)
         for i in range(len(samples[0][F]))]
    assert [val(p,b+3) for p in P]==list(samples[b+1][F])
    assert all(min(shift(p,2))>=0 and val(p,2)>0 for p in P)
    determinant(bezout(samples[0][F]),positive=True)
    lo,hi = det_bounds(P)
    def f(q):
        det = determinant(bezout([val(p,q) for p in P]))
        z,r = divmod(det,q**lo)
        assert r==0
        return z
    # Interpolate f(2+u) directly. det(Bezout)=lc(gamma)^2*disc(gamma).
    vals = [f(q) for q in range(2,hi-lo+3)]
    p = interpolate(vals,0)
    assert val(p,hi-lo+1)==f(hi-lo+3)
    key = m,rk(F)
    n,mind,maxd,ncoef = stats.get(key,(0,10**9,0,0))
    stats[key] = (n+1,min(mind,len(p)-1),max(maxd,len(p)-1),ncoef+len(p))
    if min(p)<=0:
        issues.append((F,len(p)-1,sum(z<0 for z in p),sum(z==0 for z in p)))
    if F[:3]==(m,m,m) and F[3]==m:
        print("full m",m,"removed q-power lower bound",lo,"shifted determinant degree",
              len(p)-1,"all coeffs strictly positive",min(p)>0,
              "seconds",round(monotonic()-start,2),flush=True)
print("by (minimum m,rank): (#types,min residual degree,max residual degree,#coefficients)",
      stats,flush=True)
print("issues",issues,flush=True)
```
