```python
from functools import cache
from fractions import Fraction
from itertools import combinations, pairwise
from math import comb, lcm, prod

def shape(g, s, I):
    A = [(a, 2*g-a) for a in I]
    B = [(a+s, b+s) for a, b in A]
    N = 2*g+s-1
    outer = {(i, j) for i in range(1, N+1) for j in range(i, N+1)
             if any(i <= a and j <= b for a, b in B)}
    P = {(i, j) for i, j in outer if any(a <= i and b <= j for a, b in A)}
    def parts(D):
        return tuple(sum(r == i for r, c in D) for i in range(1, max(r for r, c in D)+1))
    L, M = parts(outer), parts(outer-P)
    assert all(a > b for T in (L, M) for a, b in pairwise(T))
    assert set(A) == {p for p in P if (p[0]-1,p[1]) not in P and (p[0],p[1]-1) not in P}
    assert set(B) == {p for p in P if (p[0]+1,p[1]) not in P and (p[0],p[1]+1) not in P}
    assert {(2*g+s-j, 2*g+s-i) for i,j in P} == P
    return L, M, len(P)

@cache
def paths(dx, dy):
    return comb(dx+dy, dx) if min(dx, dy) >= 0 else 0

@cache
def free(dx, y):
    return tuple((paths(dx,y-u), paths(dx+1,y-u-1)) for u in range(y+1))

@cache
def paired(a, y, b, z):
    return sum(v*w_after - v_after*w
               for (v,v_after),(w,w_after) in zip(free(a,y), free(b,z)))

def omega(L, M, t):
    # Row i (one-based) is a NE path ending at (lambda_i,t+i-1).
    # Nonempty inner rows start at (mu_i,i). Other rows start with
    # a diagonal-cell east step at a freely chosen, strictly increasing
    # height >= len(M)+1. Remove that east step: its new source has x=1.
    n, k = len(L), len(M)
    y = [t+j-k-1 for j in range(n)]  # end height minus first free height
    def fixed(i, j):
        if j == n:
            return 0
        return paths(L[j]-M[i], t+j-i-1)
    def entry(a,b):
        if a < 0:
            return 0 if b < 0 else fixed(~a,b)
        if b < 0:
            return -fixed(~b,a)
        if b == n:  # odd number of free rows: append a dummy last source/end
            return paths(L[a],y[a])
        return paired(L[a]-1,y[a], L[b]-1,y[b])

    # The free-free Pfaffian sums LGV determinants over ordered source
    # subsets. Interleaving each fixed source with its end absorbs the sign.
    order = [v for i in range(k) for v in (~i,i)] + list(range(k,n+(n-k)%2))
    N = len(order)
    H = [[entry(a,b) if i<j else 0 for j,b in enumerate(order)]
         for i,a in enumerate(order)]
    prev = 1
    for p in range(0,N-2,2):
        A, B = H[p], H[p+1]
        pivot = A[p+1]
        assert pivot != 0
        for i in range(p+2,N):
            row, ai, bi = H[i], A[i], B[i]
            for j in range(i+1,N):
                row[j] = (pivot*row[j] - ai*B[j] + bi*A[j]) // prev
        prev = pivot
    return H[-2][-1]

def small_counts(L,M):
    # Independent counting directly by one or two nested sublevel ideals.
    # An ideal row length must be strictly smaller than the preceding
    # length unless it is zero.
    dp = {(L[0]+1,L[0]+1):1}
    for i,hi in enumerate(L):
        lo = M[i] if i<len(M) else 0
        dp = {(a,b):sum(c for (u,v),c in dp.items()
                        if (not a or a<u) and (not b or b<v))
              for a in range(lo,hi+1) for b in range(a,hi+1)}
    three = sum(dp.values())
    one = {L[0]+1:1}
    for i,hi in enumerate(L):
        lo = M[i] if i<len(M) else 0
        one = {a:sum(c for u,c in one.items() if not a or a<u)
               for a in range(lo,hi+1)}
    return sum(one.values()), three

def linear(P, a, b=1):
    out = [0]*(len(P)+1)
    for i,v in enumerate(P):
        out[i] += a*v
        out[i+1] += b*v
    return out

@cache
def interpolation(d,h,e):
    ts = range(1,d+2)
    xs = [t*(t+h-1) for t in ts]
    F = [1]
    for x in xs:
        F = linear(F,-x)
    den = [prod(range(t,t+h))*(2*t+h-1)**e*prod(x-z for z in xs if z!=x)
           for t,x in zip(ts,xs)]
    scale = lcm(*map(abs,den))
    basis = []
    for x,D in zip(xs,den):
        q = [0]*(d+1)
        q[-1] = 1
        for j in range(d-1,-1,-1):
            q[j] = F[j+1]+x*q[j+1]
        assert F[0] == -x*q[0]
        basis.append([a*(scale//D) for a in q])
    return scale, tuple(zip(*basis))

def polynomial(values,m,h):
    d,e = divmod(m-h,2)
    scale,basis = interpolation(d,h,e)
    R = [sum(a*b for a,b in zip(row,values)) for row in basis]
    P = [R[-1]]
    for v in reversed(R[:-1]):
        Q = [v]+[0]*(len(P)+1)
        for j,a in enumerate(P):
            Q[j+1] += (h-1)*a
            Q[j+2] += a
        P = Q
    for j in range(h):
        P = linear(P,j)
    if e:
        P = linear(P,h-1,2)
    assert len(P)==m+1 and P[0]==0 and sum(P)==scale
    return scale,R,P

def run():
    overall = None
    for g in range(9,13):
        for s in (4,5):
            nshape = ncoeff = nzero = negR = 0
            low = high = None
            distinct = set()
            for interior in combinations(range(2,g),3):
                I = (1,)+interior+(g,)
                if max(b-a for a,b in pairwise(I))>s:
                    continue
                L,M,m = shape(g,s,I)
                h = 2*s+1
                d = (m-h)//2
                vals = [omega(L,M,t) for t in range(1,d+3)]
                assert vals[0]==1 and tuple(vals[1:3])==small_counts(L,M), (g,s,I,vals[:3])
                scale,R,P = polynomial(vals[:-1],m,h)
                check = 0
                for a in reversed(P):
                    check = check*(d+2)+a
                assert check == scale*vals[-1], (g,s,I,"held-out count")
                for j,a in enumerate(P):
                    if a<0:
                        print("NEGATIVE",g,s,I,"lambda",L,"mu",M,"m,h",m,h,
                              "degree",j,"coefficient",Fraction(a,scale),
                              "counts starting at t=1 (last held out)",vals,flush=True)
                        return
                ell = Fraction(P[1],scale)
                rec = (ell,I,m,vals[1],vals[2],Fraction(R[0],scale))
                low = rec if low is None else min(low,rec)
                high = rec if high is None else max(high,rec)
                distinct.add(ell)
                nshape += 1
                ncoeff += m
                nzero += P[1:].count(0)
                negR += int(min(R)<0)
            print("g,s",g,s,"shapes",nshape,"positive-degree coefficients",ncoeff,
                  "zeros",nzero,"shapes with negative R coefficient",negR,
                  "distinct linear coefficients",len(distinct),
                  "\n min (ell,I,m,Omega(2),Omega(3),R(0))",low,
                  "\n max ell",high[0],flush=True)
            row = (low[0],g,s,low[1])
            overall = row if overall is None else min(overall,row)
            paired.cache_clear()
            free.cache_clear()
    ell,g,s,I = overall
    print("GLOBAL MINIMUM",ell,"g,s,I",g,s,I,"lambda,mu,m",shape(g,s,I),flush=True)

run()
```
