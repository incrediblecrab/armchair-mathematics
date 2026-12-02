```python
from functools import lru_cache
from itertools import product
from math import comb
import sympy as s

t, z = s.symbols("t z")
D = s.ZZ[z]

def model(q):
    @lru_cache(None)
    def gb(n, k):
        if not 0 <= k <= n:
            return 0
        if k == 0:
            return 1
        return gb(n-1, k-1) + q**k * gb(n-1, k)

    # A PG flat W is classified by dim W and W intersect <p1,p2>:
    # zero, p1, p2, another point, or the whole plane (vector dimensions).
    h = (0, 1, 1, 1, 2)
    yr = (0, 1, 1, 2)  # empty, u, another uniform point, all
    base = [(k,c,y) for k,c,y in product(range(8),range(5),range(4))
            if 0 <= k-h[c] <= 5]
    br = [k+yr[y] for k,c,y in base]
    down = []
    covers = [[] for _ in base]
    for j,(k,c,y) in enumerate(base):
        col = {}
        for i,(l,e,v) in enumerate(base):
            if l > k or h[e] > h[c]:
                continue
            if not (e == 0 or e == c or c == 4):
                continue
            if not (v == 0 or v == y or y == 3):
                continue
            g = gb(k-h[c], l-h[e])
            if not g:
                continue
            g *= q**((h[c]-h[e])*(l-h[e]))
            if e == 3 and c == 4:
                g *= q-1
            if v == 2 and y == 3:
                g *= q*q
            col[i] = g
            if br[j] == br[i]+1:
                covers[i].append(j)
        down.append(col)

    def gamma(a,b):
        caps = (a,b)
        states = list(product(*(range(min(2,n)+1) for n in caps)))
        # Status 2 spans both endpoints. For singleton statuses the generic
        # column rank is the maximum over choices of one endpoint per column.
        rank = {}
        for i,(k,c,y) in enumerate(base):
            for J in states:
                choices = [{0:(0,),1:(1,4),2:(5,)}[J[0]],
                           {0:(0,),1:(2,4),2:(6,)}[J[1]]]
                best = 0
                for d1,d2 in product(*choices):
                    m = d1 | d2
                    p = (0,int(c not in (1,4)),int(c not in (2,4)),2-h[c])[m & 3]
                    best = max(best,p+int(bool(m & 4) and y in (0,2)))
                rank[i,J] = br[i]+best
        flats = []
        for (i,J),r in rank.items():
            if any(rank[g,J] == r for g in covers[i]):
                continue
            if any(J[d] < min(2,caps[d]) and
                   rank[i,tuple(n+int(k==d) for k,n in enumerate(J))] == r
                   for d in range(2)):
                continue
            flats.append((r,i,J))
        flats.sort()
        assert flats[0][0] == 0 and flats[-1][0] == 9
        bybase = [[] for _ in base]
        F = []
        H = [0]*10
        for idx,(r,j,J) in enumerate(flats):
            v = [0]*(r+1)
            if r == 0:
                v[0] = 1
            for i,nbase in down[j].items():
                for prev in bybase[i]:
                    ri,_,I = flats[prev]
                    if any(m > n for m,n in zip(I,J)):
                        continue
                    d = r-ri
                    assert d > 0
                    n = nbase
                    for k in range(2):
                        if I[k] == 1 and J[k] == 2:
                            n *= caps[k]
                    sign = (-1)**d
                    for l,fl in enumerate(F[prev]):
                        w = -n*sign*fl
                        for m in range(l,l+d+1):
                            v[m] += w
                        if r == 9:
                            H[l+d] -= w
            bybase[j].append(idx)
            F.append(v)
            if r == 9:
                for l,f in enumerate(v):
                    H[l] += f
        # F^{-1}_{ij}=(-1)^d(1+...+x^d); H*=F (zeta^rev)^sgn.
        # Indeed if Z=zeta^sgn and B=(zeta^rev)^sgn then K=B^{-1}Z
        # and -bar(K)^{-1}=((Z-xB)/(1-x))^{-1} B.
        assert H[9] == 0 and H[:9] == H[:9][::-1]
        g = []
        for i in range(5):
            g.append(H[i]-sum(g[j]*comb(8-2*j,i-j) for j in range(i)))
        assert all(v > 0 for v in g)
        return tuple(g)
    return gamma

def variations(signs):
    signs = [v for v in signs if v]
    return sum(a != b for a,b in zip(signs,signs[1:]))

def sturm(p):
    p = p.sqf_part()
    seq = [p]
    if p.degree():
        seq.append(p.diff())
    while seq[-1].degree() > 0:
        u,v = seq[-2:]
        w = -u.prem(v)
        if (u.degree()-v.degree()+1) % 2:
            w *= v.LC()
        assert not w.is_zero
        seq.append(w.primitive()[1])
    vm = variations([int(s.sign(f.LC()))*(-1)**f.degree() for f in seq])
    vz = variations([int(s.sign(f.TC())) for f in seq])
    return p.degree(),vm,vz

def Hcoeff(g):
    return tuple(sum(g[j]*comb(8-2*j,i-j) for j in range(5)
                     if 0 <= i-j <= 8-2*j) for i in range(9))

def ray(q,k,A,B,C,gamma):
    # b=k*a; A=control, B=single-line increment, C=mixed increment.
    coeff = [A[i]+(1+k)*B[i]*z+k*C[i]*z*z for i in range(5)]
    p = s.Poly(sum(v*t**i for i,v in enumerate(coeff)),t,domain=D)
    raw = p.subresultants(p.diff())
    assert [v.degree() for v in raw] == [4,3,2,1,0]
    signed = [v*(-1)**(i*(i-1)//2) for i,v in enumerate(raw)]
    touched = {0}
    walls = []
    seen = set()
    for v in signed:
        for f in (v.LC(),v.TC()):
            f = s.Poly(f,z,domain=s.ZZ)
            if f.is_zero or f.degree() <= 0:
                continue
            f = f.primitive()[1]
            if f.LC() < 0:
                f = -f
            if f in seen:
                continue
            seen.add(f)
            if min(f.all_coeffs()) >= 0:
                roots = [((0,0),1)] if f.TC()==0 else []
            else:
                roots = f.intervals(inf=0,eps=s.Rational(1,3))
            for (lo,hi),mult in roots:
                walls.append((lo,hi))
                touched.update(range(max(0,int(s.floor(lo))),int(s.ceiling(hi))+1))
    # Every integer touching a wall bracket is tested separately. The gaps
    # and final unbounded integer interval each require one representative.
    points = sorted(touched)
    reps = sorted(touched | {i+1 for i,j in zip(points,points[1:]) if j>i+1}
                  | {points[-1]+1})
    signatures = set()
    bad = []
    for a in reps:
        g = tuple(A[i]+(1+k)*B[i]*a+k*C[i]*a*a for i in range(5))
        v = sturm(s.Poly.from_list(g[::-1],t,domain=s.ZZ))
        signatures.add(v)
        if v[1]-v[2] != v[0]:
            assert g == gamma(a,k*a)
            hh = Hcoeff(g)
            hv = sturm(s.Poly.from_list(hh[::-1],t,domain=s.ZZ))
            bad.append((q,a,k*a,hh,hv))
    print("q,slope,walls,reps,gamma(degQ,V-,V0):",
          q,k,len(walls),reps,sorted(signatures),flush=True)
    for result in bad:
        print("CANDIDATE (q,a,b,H ascending,H Sturm):",result,flush=True)

for q in sorted({3,5} | {2**h for h in range(1,13)}):
    gamma = model(q)
    A = gamma(0,0)
    assert A[0] == q**23
    L = gamma(1,0)
    B = tuple(l-u for l,u in zip(L,A))
    C = (0,)*5
    if q in (2,3,4):
        M = gamma(1,1)
        C = tuple(m-2*l+u for m,l,u in zip(M,L,A))
        if q == 2:
            assert gamma(0,1) == L
            assert gamma(2,3) == tuple(u+5*v+6*w for u,v,w in zip(A,B,C))
            print("q=2 ascending gamma A,B,C:",A,B,C,flush=True)
            print("q=2,a=2,b=3 H:",Hcoeff(gamma(2,3)),flush=True)
    for k in ([0,1,q] if q in (2,3,4) else [0]):
        ray(q,k,A,B,C,gamma)
```

