```python
from collections import Counter
from functools import cache
from math import comb, factorial
import sympy as S

x, t = S.symbols("x t")
X = S.Poly(x, x, domain=S.ZZ)

# X=x+uYZ and cyclically: at a base vertex the first new child
# toggles its degree parity, leaving another forest to its right.
def product_add(out, f, g):
    for (a,b,c), m in f.items():
        for (i,j,k), n in g.items():
            out[a+i,b+j,c+k] += m*n

def forest_series(R):
    A, B, C = [[Counter({e:1})] for e in ((1,0,0),(0,1,0),(0,0,1))]
    for r in range(1,R+1):
        for out,U,V in ((A,B,C),(B,A,C),(C,A,B)):
            f = Counter()
            for j in range(r):
                product_add(f,U[j],V[r-1-j])
            out.append(f)
    return A,B,C

first = forest_series(8)[0]

@cache
def prefix(p,k):
    if k == 0:
        return first[p]
    f = Counter()
    for (a,b,c), m in prefix(p,k-1).items():
        if a: f[a-1,b+1,c+1] += a*m
        if b: f[a+1,b-1,c+1] += b*m
        if c: f[a+1,b+1,c-1] += c*m
    return f

# [v^e w^h](v+w)^n(1+vw)^m/(1-w^2)^s.
@cache
def Q(n,m,s,h,e):
    if h < 0 or e < 0 or e > n+m or (h-n-e)%2:
        return 0
    ans = 0
    for i in range(max(0,e-m),min(n,e)+1):
        j = (h-n-e)//2+i
        if j >= 0:
            den = comb(s+j-1,j) if s else int(j==0)
            ans += comb(n,i)*comb(m,e-i)*den
    return ans

# Put w=uX, A=(v+w)/(1-w^2), B=(1+vw)/(1-w^2).
# Then Y=eps*A, Z=eps*B and w=u+eps^2*u^2*A*B.
# On a monomial x^a y^b z^c of the prefix, put s=b+c,
# l=D-s/2, H(w)=w^a A^b B^c. For l>0 its grade is
# u^(2l-a)/l! * (d/dw)^(l-1)[H'(w)(AB)^l] at w=u.
def row(p,k,d,beta,r):
    D = d+beta
    es = range(beta,2*d+beta+1,2)
    out = [0]*(d+1)
    for (a,b,c),m in prefix(p,k).items():
        s = b+c
        assert s%2 == 0
        l = D-s//2
        if l < 0:
            continue
        if l == 0:
            for j,e in enumerate(es):
                out[j] += m*Q(b,c,s,r,e)
            continue
        j0 = r-2*l+a
        if j0 < 0:
            continue
        fac = comb(j0+l-1,l-1)
        n,m1,h,L = b+l,c+l,r-l,2*D
        for j,e in enumerate(es):
            z = a*Q(n,m1,L,h,e)
            if b: z += b*Q(n-1,m1,L,h-1,e)
            if c: z += c*Q(n,m1-1,L,h-1,e-1)
            if s: z += 2*s*Q(n,m1,L+1,h-2,e)
            num = fac*z
            assert num%l == 0
            out[j] += m*(num//l)
    assert out == out[::-1]
    return out

def gamma(row):
    d = len(row)-1
    g = []
    for j in range(d//2+1):
        g.append(row[j]-sum(g[i]*comb(d-2*i,j-i) for i in range(j)))
    return g

# Independent small check: count all plane trees with content (2,1)
# extended by the last block, via direct multivariate substitution
# in the untruncated forest series (not grade extraction).
def independent_check():
    r = 9
    U = forest_series(r)
    direct = Counter()
    for abc, m in prefix(2,1).items():
        f = [Counter() for _ in range(r+1)]
        f[0][0,0,0] = m
        for s,n in enumerate(abc):
            for _ in range(n):
                g = [Counter() for _ in range(r+1)]
                for j in range(r+1):
                    for h in range(r+1-j):
                        product_add(g[j+h],f[j],U[s][h])
                f = g
        direct.update(f[r])
    v = [0]*7
    for (a,b,c),m in direct.items():
        if a//2 == 0: v[b//2] += m
    assert v == row(2,1,6,0,r)
    print("independent check: (2,1,9), i=0; row, gamma =",v,gamma(v),flush=True)

# The Lagrange expression has denominator dividing (1-u^2)^(2D+l),
# is regular at 0, and is O(u^(-s-l)) at infinity (also for l=0).
# Thus (1-u^2)^B suffices, B=3D, and the rational function is proper.
# Each parity series has numerator degree <B over (1-z)^B, z=u^2.
# Compute that numerator and its actual partial fractions at z=1.
# Return factorial(B-1) times each gamma coefficient polynomial,
# in x where r=2*(x+H)+rho and x=0 is the first admissible integer.
def parity_polys(p,k,d,beta):
    B = 3*(d+beta)
    rho = (beta-p-k)%2
    H = max(1-rho,d-(p+k+rho)//2)
    vals = [gamma(row(p,k,d,beta,2*h+rho)) for h in range(B)]
    scale = factorial(B-1)
    rise, basis = X.one, []
    for j in range(B):
        if j: rise *= X+H+j
        basis.append(rise.mul_ground(scale//factorial(j)))
    G = []
    for v in zip(*vals):
        num = [sum((-1)**(j-h)*comb(B,j-h)*v[h] for h in range(j+1))
               for j in range(B)]
        # Residue coefficient of (1-z)^(-j-1).
        residues = [(-1)**i*sum(comb(h,i)*num[h] for h in range(i,B))
                    for i in reversed(range(B))]
        G.append(sum((f.mul_ground(c) for f,c in zip(basis,residues) if c), X.zero))
    for h in (0,H,B,B+2):
        assert [int(f.eval(h-H)) for f in G] == [
            scale*c for c in gamma(row(p,k,d,beta,2*h+rho))]
    return rho,H,G

def disc(g):
    if len(g)==4:
        e,c,b,a=g
        return b*b*c*c-4*a*c**3-4*b**3*e-27*a*a*e*e+18*a*b*c*e
    e,d,c,b,a=g
    I=12*a*e-3*b*d+c*c
    J=72*a*c*e+9*b*c*d-27*a*d*d-27*b*b*e-2*c**3
    return 4*I**3-J**2  # 27 times discriminant

def variations(signs):
    return sum(a!=b for a,b in zip(signs,signs[1:]))

def sturm_counts(f):
    seq=f.sqf_part().to_field().sturm()
    def sgn(v): return 1 if v>0 else -1
    minus=[sgn(q.LC())*(-1)**q.degree() for q in seq]
    plus=[sgn(q.LC()) for q in seq]
    zero=[]
    for q in seq:
        (j,),c=q.terms()[-1]
        zero.append(sgn(c)*(-1)**j)  # 0 from the left
    return tuple(map(variations,(minus,zero,plus)))

def isolate(crit):
    # Descartes' rule discards factors with no positive root immediately.
    # Isolate the union of all remaining critical roots on x>=0.
    product=X.one
    atzero=False
    for f in crit:
        assert not f.is_zero
        f=f.primitive()[1]
        (v,),_=f.terms()[-1]
        if v:
            atzero=True
            f=f.exquo(X**v)
        if variations([1 if a>0 else -1 for a in f.coeffs()]):
            product *= f
    boxes=[(S.Integer(0),S.Integer(0))] if atzero else []
    if product.degree():
        boxes += product.sqf_part().intervals(inf=0,eps=S.Rational(1,4),sqf=True)
    return boxes

stats=Counter()
details=[]
examples=[]
def test(p,k,d,beta):
    rho,H,G=parity_polys(p,k,d,beta)
    common=G[0]
    for f in G[1:]: common=common.gcd(f)
    g=[f.exquo(common) for f in G]
    delta=disc(g)
    assert not delta.is_zero, ("generic repeated factor",p,k,d,beta)
    boxes=isolate((common,g[0],g[-1],delta))
    # Both sides of every isolator, any possible integer inside it,
    # and the infinite tail. This covers every nonempty integer cell
    # without any floating point rounding or selection of algebraic roots.
    probes={0}
    for lo,hi in boxes:
        probes.update(range(max(0,int(S.floor(lo))-1),int(S.ceiling(hi))+2))
    if boxes:
        details.append((p,k,d,beta,2*H+rho,[(str(l),str(h)) for l,h in boxes]))
    stats["families"]+=1
    stats["critical points"]+=len(boxes)
    stats["probes"]+=len(probes)
    stats["max critical degree"]=max(stats["max critical degree"],delta.degree())
    for y in sorted(probes):
        r=2*(H+y)+rho
        v=row(p,k,d,beta,r)
        gs=gamma(v)
        gf=S.Poly.from_list(gs[::-1],t,domain=S.ZZ)
        if gf.is_zero:
            stats["zero probes"]+=1
            continue
        sm,s0,sp=sturm_counts(gf)
        if gf.degree()==d//2 and sm-s0==d//2 and gs[0]!=0:
            stats["simple negative probes"]+=1
        else:
            f=S.Poly.from_list(v[::-1],t,domain=S.ZZ)
            vm,_,vp=sturm_counts(f)
            sf=f.sqf_part()
            if vm-vp<sf.degree():
                print("COUNTEREXAMPLE composition, i, ascending row, squarefree part, "
                      "Sturm variations (-inf,+inf):",
                      (p,)+(1,)*k+(r,),(p+k+r)//2-d,v,sf.as_expr(),(vm,vp),flush=True)
                raise SystemExit
            stats["other real-rooted probes"]+=1
        if (p,k,d,beta,y) in ((2,1,6,0,0),(8,8,8,1,0)):
            examples.append((p,k,r,d,(p+k+r)//2-d,v,gs,(sm,s0,sp)))

independent_check()
for p in (2,3,4,8):
    for k in (1,2,4,8):
        for d in (6,7,8):
            for beta in (0,1):
                test(p,k,d,beta)
    print("finished p =",p,dict(stats),flush=True)
print("critical boxes (p,k,d,beta,first r, intervals for (r-first r)/2):",details)
print("examples (p,k,r,d,i,row,gamma,V(-inf),V(0-),V(+inf) as tuple):",examples)
```
