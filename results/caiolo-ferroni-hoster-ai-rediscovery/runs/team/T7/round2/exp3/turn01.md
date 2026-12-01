```python
from functools import cache
from itertools import product, combinations_with_replacement
from math import comb, prod
import sympy as sp

caps = (2, 3, 3)
profiles = sorted((p for p in product(*(range(d+1) for d in caps))
                   if sum(p) < 6), key=sum) + [caps]
rank = {p: (6 if p == caps else sum(p)) for p in profiles}

@cache
def chow(n):
    F = {}
    for q in profiles:
        r = rank[q]
        if r == 0:
            F[q] = [1]
            continue
        fq = [0]*(r+1)
        h = [0]*(r+1)
        for p, fp in F.items():
            if any(i > j for i, j in zip(p, q)):
                continue
            gap = r-rank[p]
            mult = prod(1 if i == d else comb(N if j == d else j, i)
                        for i,j,d,N in zip(p,q,caps,n))
            weight = (-1)**gap * mult
            for k, z in enumerate(fp):
                h[k+gap] += weight*z
                for l in range(gap+1):
                    fq[k+l] -= weight*z
        F[q] = fq
        if q == caps:
            h = [x+y for x,y in zip(h,fq)]
            assert h[6] == 0 and h[:6] == h[:6][::-1]
            g0 = h[0]
            g1 = h[1]-5*g0
            g2 = h[2]-10*g0-3*g1
            return (g0,g1,g2), h[:6]

# Independent enumeration: derive covers from the matroid rank oracle,
# then count maximal chains by stable ascent sets with a final descent.
def chain_gamma(n):
    bits = tuple(1 << i for i in range(sum(n)))
    E = (1 << sum(n))-1
    blocks = [((1 << N)-1) << sum(n[:i]) for i,N in enumerate(n)]
    @cache
    def rk(S):
        return min(6,sum(min(d,(S&B).bit_count()) for d,B in zip(caps,blocks)))
    @cache
    def closure(S):
        return S | sum(e for e in bits if not S&e and rk(S|e) == rk(S))
    @cache
    def covers(S):
        return [(T,(T^S)&-(T^S)) for T in {closure(S|e) for e in bits if not S&e}]
    counts = [0,0,0]
    def walk(S, prev, last_asc, j):
        if S == E:
            counts[j] += 1
            return
        for T, label in covers(S):
            asc = prev != 0 and prev < label
            if asc and (last_asc or T == E):
                continue
            walk(T,label,asc,j+asc)
    walk(0,0,False,0)
    return tuple(counts)

for n in [(3,4,4),(4,5,6),(2,3,3)]:
    g,h = chow(n)
    assert chain_gamma(n) == g
    print("chain-verified",n,"gamma",g,"H*",h,"D",g[1]**2-4*g[0]*g[2])

indices = list(product(range(2), range(3), range(3)))
grid = {(i,j,k):chow((3+i,4+min(j,k),4+max(j,k)))[0] for i,j,k in indices}
C = {}
for i,j,k in indices:
    C[i,j,k] = tuple(sum((-1)**(i+j+k-I-J-K)*comb(i,I)*comb(j,J)*comb(k,K)
                         *grid[I,J,K][l]
                         for I,J,K in product(range(i+1),range(j+1),range(k+1)))
                     for l in range(3))
pairs = list(combinations_with_replacement(range(3),2))
for i in range(2):
    print("Newton coefficients i =",i,"pairs",pairs,":",[C[i,j,k] for j,k in pairs])

s,v,w = sp.symbols("s v w")
def poly(x):
    return sp.Poly(x,s,v,w,domain=sp.QQ)
def choose(x,i):
    return prod(x-h for h in range(i))/sp.factorial(i)
def interpolants(A,B,L):
    basis = {idx:poly(choose(A,idx[0])*choose(B,idx[1])*choose(L,idx[2]))
             for idx in indices}
    return tuple(sum((C[idx][l]*basis[idx] for idx in indices),poly(0)) for l in range(3))

for label,args in [("independent shifts at (3,4,4)",(s,v,w)),
                   ("ordered shifts at (3,4,4)",(s,v,v+w)),
                   ("independent shifts at (2,3,3)",(s-1,v-1,w-1))]:
    g0,g1,g2 = interpolants(*args)
    D = g1**2-4*g0*g2
    sep = 4*g1-16*g0-g2  # -16 G(-1/4)
    for name,p in zip(("g0","g1","g2","D","-16G(-1/4)"),(g0,g1,g2,D,sep)):
        print(label,name,"terms",len(p.terms()),"negative",sum(z<0 for z in map(int,[]))
              if not p.terms() else len([z for z in p.coeffs() if z<0]),
              "min coefficient",min(p.coeffs()),"constant",p.coeff_monomial((0,0,0)))
    if label.startswith("independent shifts at (3"):
        print("D/g1^2 coefficientwise lower bound",
              min(D.coeff_monomial(m)/z for m,z in (g1**2).terms()))
        for n in [(7,9,13),(3,4,128),(129,20,37)]:
            subs = dict(zip((s,v,w),(n[0]-3,n[1]-4,n[2]-4)))
            assert tuple(p.as_expr().subs(subs) for p in (g0,g1,g2)) == chow(n)[0]

# For each requested (b,c), minimize the quadratic on integer s=a-3 >= 0.
best = None
hits = 0
increasing = 0
total = 0
for b in range(4,129):
    for c in range(b,129):
        u,z = [[sum(C[i,j,k][l]*comb(b-4,j)*comb(c-4,k)
                    for j,k in product(range(3),repeat=2)) for l in range(3)] for i in range(2)]
        A = z[1]**2-4*z[0]*z[2]
        B = 2*u[1]*z[1]-4*(u[0]*z[2]+u[2]*z[0])
        K = u[1]**2-4*u[0]*u[2]
        def val(h):
            return (A*h+B)*h+K
        total += 1
        increasing += A>=0 and A+B>0
        if A<0 or (A==0 and B<0):
            h = 1
            while val(h)>=0:
                h *= 2
        else:
            left = max(0,(-B)//(2*A)) if A else 0
            h = min((left,left+1),key=val)
        rec = (val(h),(3+h,b,c))
        if rec[0]<0:
            hits += 1
            if hits==1:
                print("witness",rec,chow(rec[1]))
        best = min(best,rec) if best is not None else rec
print("grid pairs",total,"strictly increasing in a",increasing,"pairs admitting D<0",hits,
      "least D (if all bounded below)",best)
```
