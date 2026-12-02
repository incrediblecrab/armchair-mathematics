```python
from collections import Counter
from itertools import product
from math import comb, factorial, lcm, prod
import numpy as np

G, M, W = 50, 5**9, 155
def v(x):
    assert x
    t = 0
    while x % 5 == 0:
        t += 1
        x //= 5
    return t

def parts(r, lo=1):
    if not r:
        yield ()
    for j in range(lo, r+1):
        for p in parts(r-j, j):
            yield (j,) + p

bad = {(26,m) for m in range(18,23)} | {(27,m) for m in range(20,24)}
bad |= {(28,m) for m in range(22,25)} | {(29,24)}
targets = []
for r in range(31):
    for p in parts(r):
        if (len(p)+2, p.count(1)) in bad and len(p)-p.count(1)>=2:
            targets.append(tuple(j+1 for j in p))
assert len(targets)==44
checks = [((2,)*25,4,120,2,5),
          ((2,)*24+(3,),3,120,4,5),
          ((2,)*23+(3,3),3,119,113,125)]

shapes = set()
def close(D):
    if D in shapes:
        return
    shapes.add(D)
    for d in set(D):
        L = list(D)
        L.remove(d)
        close(tuple(L))
        if d>2:
            close(tuple(sorted(L+[d-1])))
for D in targets + [z[0] for z in checks]:
    close(D)
N = max(map(len,shapes))+2
print("exact projected-polynomial recursion:",len(shapes),"small shapes; max marks",N,flush=True)

# tab[f,D][k,g] stores [z^D] S^k F_{g,n}, scaled by 5^U[g,n],
# mod M. For two free variables its entries index the exponent of X
# in the homogeneous polynomial in X,Y. With one free variable the
# unique monomial only needs its coefficient.
U = [[0]*(N+1) for _ in range(G+1)]
two = {}
for g in range(1,G+1):
    E = 3*g-1
    L = lcm(*(2*j+1 for j in range(g+1)))
    c = [0]*(E+1)
    for j in range(g+1):
        s = (-3)**j*comb(g,j)*(L//(2*j+1))
        for a in range(E-2*j+1):
            c[a+j] += s*comb(E-2*j,a)
    den = L*24**g*factorial(g)
    u = min(map(v,c))
    U[g][1], U[g][2] = v(factorial(g)), v(den)-u
    inv = pow(den//5**v(den),-1,M)
    row = np.zeros(W,dtype=np.int64)
    row[:E+1] = [(x//5**u)*inv%M for x in c]
    two[0,g] = row
    for k in range(1,5):
        row = row.copy()
        row[1:] += row[:-1].copy()
        row %= M
        two[k,g] = row
    for n in range(3,N+1):
        U[g][n] = v(2*g+n-1) + max(U[g-1][n],
            max(U[h][i]+U[g-h][n-i] for h in range(g+1) for i in range(1,n)))
    assert all(U[g][n]>=U[g][n-1] for n in range(2,N+1))

# Incorporate division by 2g+n-1 into each KdV term. The choice of
# U ensures that only 5-adic units are inverted, so no precision is lost.
sw, hw = {}, {}
for n in range(3,N+1):
    hw[n] = [0]*(G+1)
    for i in range(1,n):
        A = np.zeros((G+1,G+1),dtype=np.int64)
        for g in range(1,G+1):
            d = 2*g+n-1
            u = v(d)
            inv = pow(d//5**u,-1,M)
            hw[n][g] = (5**(U[g][n]-u-U[g-1][n])*inv*pow(12,-1,M))%M
            for h in range(g+1):
                power = U[g][n]-u-U[h][i]-U[g-h][n-i]
                assert power>=0
                A[h,g-h] = (5**power*inv)%M
        sw[n,i] = A

tab = {}
gen = np.arange(G+1)
hh,ll = np.nonzero(gen[:,None]+gen[None,:]<=G)
sgn = np.where(np.arange(W)%2,-1,1)
def wt(D):
    return sum(D)-len(D)

for D in sorted(shapes,key=lambda t:(wt(t),t)):
    cnt = sorted(Counter(D).items())
    splits = []
    for z in product(*(range(c+1) for _,c in cnt)):
        A = tuple(d for (d,c),i in zip(cnt,z) for _ in range(i))
        B = tuple(d for (d,c),i in zip(cnt,z) for _ in range(c-i))
        mult = prod(comb(c,i) for (_,c),i in zip(cnt,z))
        splits.append((A,B,mult))
    for f in (1,2):
        n = len(D)+f
        w = W if f==2 else 1
        P = np.zeros((5,G+1,w),dtype=np.int64)
        for k in range(5):
            e = n-3+k
            t = e-sum(D)
            if t>=0:
                base = factorial(e)//(prod(factorial(d) for d in D)*factorial(t))
                if f==1:
                    P[k,0,0] = base%M
                else:
                    P[k,0,:t+1] = [base*comb(t,j)%M for j in range(t+1)]
        if n<=2:
            for g in range(1,G+1):
                for k in range(5):
                    if n==1:
                        den = 24**g*factorial(g)
                        P[k,g,0] = pow(den//5**v(den),-1,M)
                    elif f==2:
                        P[k,g] = two[k,g]
                    else:
                        P[k,g,0] = two[k,g][D[0]]
            tab[f,D] = P[:4].copy()
            continue

        rhs = np.zeros((G+1,w),dtype=np.int64)
        for A,B,mult in splits:
            # Unordered splits are oriented by the first free mark.
            # Both free marks (or the only one) stay on side A.
            if B and (wt(B)+1)%3==0:
                h = (wt(B)+1)//3
                if h<=G:
                    # Side B has no free marks. Promote its last mark to
                    # a free one; dimension fixes that monomial uniquely.
                    scalar = int(tab[1,B[:-1]][2,h,0])
                    i = len(A)+f
                    factors = (sw[n,i][:G-h+1,h]*(scalar*mult%M))%M
                    rhs[h:] += factors[:,None]*tab[f,A][2,:G-h+1]
                    rhs[h:] %= M
            if f==2:
                # The free marks separate. The X exponent fixes the
                # genus on its side, hence all output indices are distinct.
                j = 3*hh-wt(A)
                mask = j>=0
                h,l,j = hh[mask],ll[mask],j[mask]
                c = tab[1,A][2,h,0]*tab[1,B][2,l,0]%M
                c = c*sw[n,len(A)+1][h,l]%M
                rhs[h+l,j] = (rhs[h+l,j] + c*(mult%M))%M

        # Corrections to multiplying by the sum of the FREE variables.
        # A lowered tau_2 is removed by dilaton with k-1 extra zero marks.
        lower = np.zeros((4,G+1,w),dtype=np.int64)
        for d,c in cnt:
            L = list(D)
            L.remove(d)
            if d==2:
                B = tab[f,tuple(L)]
                scale = np.array([pow(5,U[g][n]-U[g][n-1],M) for g in gen.tolist()])
                for k in range(1,5):
                    fac = c*(2*gen+n+k-4)*scale%M
                    lower[k-1] += fac[:,None]*B[k-1]
            else:
                L.append(d-1)
                lower += c*tab[f,tuple(sorted(L))]
        lower %= M
        for g in range(1,G+1):
            R = (rhs[g]+hw[n][g]*P[4,g-1]-lower[0,g])%M
            if f==1:
                P[0,g] = R
            else:
                # Divide by X+Y via alternating partial sums.
                P[0,g] = (sgn*np.cumsum(sgn*R))%M
                e = 3*g-3+f-wt(D)
                assert not np.any(P[0,g,max(0,e+1):])
                if e>=0:
                    assert np.array_equal(P[0,g,:e+1],P[0,g,:e+1][::-1])
            for k in range(1,5):
                row = P[k-1,g]+lower[k-1,g]
                if f==2:
                    row[1:] += P[k-1,g,:-1]
                P[k,g] = row%M
        tab[f,D] = P[:4].copy()

for D,b,a,expect,mod in checks:
    u = U[G][len(D)+2]
    z = int(tab[2,D][0,G,b])
    assert a+b==149-wt(D) and u>=25 and M>=mod*5**(u-25)
    assert z%5**(u-25)==0
    unit = z//5**(u-25)%mod
    print("known check:",dict(Counter(D)),b,a,unit,"mod",mod)
    assert unit==expect

hist, excess, sharp = Counter(), [], []
for D in targets:
    r = wt(D)
    u = U[G][len(D)+2]
    for b in range(max(5,D[-1]),(149-r)//2+1):
        a = 149-r-b
        z = int(tab[2,D][0,G,b])
        e = u-v(z) if z else None
        hist[e if e is not None and e>=23 else "<=22"] += 1
        if e is not None and e>25:
            excess.append((D,b,a,u,z,e))
        elif e==25:
            sharp.append((D,b,a,z//5**(u-25)%5))
assert sum(hist.values())==2441
print("remaining 2441, exact histogram (mod 5^9 at scale U):",dict(hist))
print("excess count:",len(excess),"first candidates:",excess[:5])
print("sharp count:",len(sharp),"first sharp profiles:",sharp[:3])
```
