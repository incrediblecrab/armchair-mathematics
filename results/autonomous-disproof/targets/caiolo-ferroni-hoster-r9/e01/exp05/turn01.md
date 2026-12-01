```python
from functools import cache
from math import comb
import sympy as sp

@cache
def weights(r):
    full = (1 << (r-1)) - 1
    w = [[0] * ((r-1)//2+1) for _ in range(full+1)]
    for S in range(1 << (r-2)):
        if S & (S << 1):
            continue
        k = S.bit_count()
        U = full ^ S
        T = U
        while True:
            w[T][k] += (-1)**(U.bit_count()-T.bit_count())
            if not T:
                break
            T = (T-1) & U
    return w

def flag_matrix(r, n, C):
    # Column j multiplies N_j; column 0 is the empty flag, counted once.
    M = [[0]*r for _ in range((r-1)//2+1)]
    for T, wt in enumerate(weights(r)):
        ranks = [j for j in range(1,r) if T & (1 << (j-1))]
        j = ranks[0] if ranks else 0
        extensions = 1
        for a,b in zip(ranks,ranks[1:]):
            extensions *= C(n-a,b-a)
        for k,v in enumerate(wt):
            if v:
                M[k][j] += v*extensions
    return M

def gamma(M,N):
    return tuple(sum(a*b for a,b in zip(row,N)) for row in M)

def single(r,n,s,C):
    return [1]+[C(n,j)-C(s,j) for j in range(1,r)]

def pencil(r,n,m,C):
    return [1]+[C(n,j)-m*C(n-1,j)+(m-1)*C(n-2,j) for j in range(1,r)]

def D2(g):
    a,b,c = g
    return b*b-4*a*c

def D3(g):
    a,b,c,d = g
    return b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d

def counter(params,g,D,r):
    h = [sum(v*comb(r-1-2*k,i-k) for k,v in enumerate(g)
             if 0 <= i-k <= r-1-2*k) for i in range(r)]
    print("COUNTEREXAMPLE:",params,"gamma ascending",g,
          "H* ascending",h,"gamma discriminant",D,flush=True)
    raise SystemExit

Q = sp.Symbol("q")
qpoly = sp.Poly(Q,Q)
@cache
def G(n,j):
    if j<0 or j>n:
        return 0
    if j==0 or j==n:
        return 1
    return G(n-1,j-1)+qpoly**j*G(n-1,j)

def sign_certificate(p):
    p = sp.Poly(p,Q)
    shifted = p.shift(2)
    coeff = shifted.all_coeffs()
    ans = (p.degree(), int(p.eval(2)), sum(c<0 for c in map(int,coeff)))
    if ans[1]<=0 or ans[2]:
        print("   real-root intervals:",
              [(iv,m) for iv,m in p.intervals(eps=sp.Rational(1,100))
               if iv[1]>=2])
    return ans

M7 = flag_matrix(7,7,G)
print("rank 7, n=7: s -> (deg Delta, Delta(2), negative coefficients of Delta(2+t))")
for s in range(7):
    g = gamma(M7,single(7,7,s,G))
    print(s,sign_certificate(D3(g)),flush=True)

M6 = flag_matrix(6,6,G)
ga = gamma(M6,pencil(6,6,1,G))
gb = gamma(M6,pencil(6,6,qpoly-1,G))
cross = 2*ga[1]*gb[1]-4*(ga[0]*gb[2]+gb[0]*ga[2])
print("rank 6, n=6 pencil: Bernstein endpoint, mixed (doubled), endpoint")
for p in (D2(ga),cross,D2(gb)):
    print(sign_certificate(p),flush=True)

qs = [q for q in range(2,65) if len(sp.factorint(q))==1]+[81,125,256,65537]
count7 = count6 = pairs6 = 0
min7 = min6 = margin7 = None
location = {"left":0,"right":0,"interior":0}
for q in qs:
    @cache
    def C(n,j):
        if j<0 or j>n:
            return 0
        if j==0:
            return 1
        return C(n,j-1)*(q**(n-j+1)-1)//(q**j-1)

    for n in list(range(6,29))+[32,40,48,64]:
        if n>=7:
            M = flag_matrix(7,n,C)
            for s in range(1,n):
                g = gamma(M,single(7,n,s,C))
                assert min(g)>0
                D = D3(g)
                par = (q,n,s)
                if D<0:
                    counter(("single",par),g,D,7)
                count7 += 1
                if min7 is None or D<min7[0]:
                    min7 = (D,par,g)
                ppm = 10**6*D//(g[1]*g[2])**2
                if margin7 is None or ppm<margin7[0]:
                    margin7 = (ppm,par)

        M = flag_matrix(6,n,C)
        u = gamma(M,pencil(6,n,0,C))
        one = gamma(M,pencil(6,n,1,C))
        v = tuple(b-a for a,b in zip(u,one))
        def at(m):
            return tuple(a+m*b for a,b in zip(u,v))
        L,R = 1,q-1
        assert min(one)>0 and min(at(R))>0
        A = D2(v)
        B = 2*u[1]*v[1]-4*(u[0]*v[2]+u[2]*v[0])
        candidates = {L,R}
        if A>0:
            z = (-B)//(2*A)
            candidates.update(max(L,min(R,m)) for m in (z,z+1))
        D,m = min((D2(at(m)),m) for m in candidates)
        par = (q,n,m)
        if D<0:
            counter(("pencil",par),at(m),D,6)
        location["left" if m==L else "right" if m==R else "interior"] += 1
        if min6 is None or D<min6[0]:
            min6 = (D,par,at(m))
        pairs6 += 1
        count6 += R
    C.cache_clear()

print("field orders:",qs)
print("rank 7 single: cases, minimum (D,(q,n,s),gamma), "
      "minimum floor(10^6 D/(gamma1 gamma2)^2) and witness:",
      count7,min7,margin7)
print("rank 6 pencil: (q,n) pairs, admissible triples certified, "
      "minimum (D,(q,n,m),gamma), minimizing m locations:",
      pairs6,count6,min6,location)
```
