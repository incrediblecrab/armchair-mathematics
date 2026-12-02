```python
from functools import cache
from math import comb
import sympy as sp

t = sp.Symbol("t")

def C(n, k):
    return comb(n, k) if 0 <= k <= n else 0

def gamma(h):
    m = len(h) - 1
    g = []
    for j in range(m // 2 + 1):
        g.append(h[j] - sum(g[i] * C(m - 2*i, j - i) for i in range(j)))
    assert all(h[j] == sum(v * C(m - 2*i, j-i) for i, v in enumerate(g))
               for j in range(m+1))
    return tuple(g)

def ones(p, k):
    # Multiply by 1+x+...+x^k.
    return [sum(p[max(0,j-k):j+1]) for j in range(len(p)+k)]

@cache
def rows(r, c):
    # c=0 denotes uniform. A proper flat of type (a,b) is a flat of
    # U_{c-1,c} + Boolean outside C, of rank strictly less than r.
    types = []
    for a in ([0] if not c else [*range(c-1), c]):
        i = a - int(c != 0 and a == c)
        for b in range(r-i):
            types.append((i+b, a, b))
    F = {}
    out = [[0]*((r-1)//2+1) for _ in range(r)]
    for k, a, b in sorted(types):
        if k == 0:
            f = [1]
        else:
            f = [0]*(k+1)
            for (i,j), (l,p) in F.items():
                mult = C(a,i)*C(b,j)
                if mult:
                    assert l < k
                    z = mult * (-1)**(k-l+1)
                    for h,v in enumerate(ones(p,k-l)):
                        f[h] += z*v
        F[a,b] = k,f
        # Props. 4.6-4.7 combined at the top: (-1)^(r-k+1)[r-k]_x F*_{0,A}.
        z = C(c,a)*(-1)**(r-k+1)
        for h,v in enumerate(gamma(ones(f,r-k-1))):
            out[b][h] += z*v
    return tuple(map(tuple,out))

@cache
def G(r,n,c):
    return tuple(sum(C(n-c,b)*row[j] for b,row in enumerate(rows(r,c)))
                 for j in range((r-1)//2+1))

@cache
def vertices(r,n):
    g = G(r,n,0)
    B = C(n,r-1)
    out = {0:g}
    for c in range(2,r+1):
        W = C(n-c,r-1-c) + c*C(n-c,r-c)
        assert W > 0
        # Store W*Q_c, so all arithmetic is integral.
        out[c] = tuple(W*a + B*(b-a) for a,b in zip(g,G(r,n,c)))
    return out

def flags(r,n,Cs):
    E = (1<<n)-1
    bases = [b for b in range(E+1) if b.bit_count()==r
             and not any(b & c == c for c in Cs)]
    rk = [max((s&b).bit_count() for b in bases) for s in range(E+1)]
    f = [0]*(1<<(r-1))
    f[0] = 1
    ending = {}
    for s in range(1,E):
        if rk[s]==r or any(rk[s | (1<<i)]==rk[s] for i in range(n) if not s>>i&1):
            continue
        bit = 1<<(rk[s]-1)
        d = {bit:1}
        u = (s-1)&s
        while u:
            if u in ending:
                for m,v in ending[u].items():
                    d[m|bit] = d.get(m|bit,0)+v
            u = (u-1)&s
        ending[s] = d
        for m,v in d.items():
            f[m] += v
    return f

def flag_gamma(r,f):
    beta = f.copy()
    for i in range(r-1):
        for m in range(len(f)):
            if m>>i&1:
                beta[m] -= beta[m^(1<<i)]
    g = [0]*((r-1)//2+1)
    for s in range(1<<(r-2)):
        if not s & (s<<1):
            g[s.bit_count()] += beta[(len(f)-1)^s]
    return tuple(g)

def check_additivity(r,n,primal_large):
    E = (1<<n)-1
    Cs = [E ^ sum(1<<i for i in h) for h in primal_large]
    assert all((a|b).bit_count() >= r+2 for i,a in enumerate(Cs) for b in Cs[:i])
    f0 = flags(r,n,[])
    assert flag_gamma(r,f0)==G(r,n,0)
    predicted = f0.copy()
    for c in Cs:
        fi = flags(r,n,[c])
        assert flag_gamma(r,fi)==G(r,n,c.bit_count())
        predicted = [a+b-z for a,b,z in zip(predicted,fi,f0)]
    actual = flags(r,n,Cs)
    assert predicted==actual
    g = flag_gamma(r,actual)
    h = tuple(sum(v*C(r-1-2*i,j-i) for i,v in enumerate(g)) for j in range(r))
    print("additivity", (r,n), "exception sizes", [c.bit_count() for c in Cs],
          "flag entries matched", len(actual), "G",g,"H*",h)

check_additivity(7,9,[range(7),[7,8]])
check_additivity(7,10,[range(5),[4,5,6,7],[1,7,8],[2,6,9]])

def gaps(boxes,d):
    return [(max(b[i][1] for b in boxes),min(b[i+1][0] for b in boxes))
            for i in range(d-1)]

def separator(lo,hi):
    # Choose a small-denominator rational inside the middle half of the gap.
    a,b = (3*lo+hi)/4,(lo+3*hi)/4
    for q in range(1,2049):
        p = int(sp.floor(q*a))+1
        if p < q*b:
            return sp.Rational(p,q)
    return (lo+hi)/2

def signed_value(g,u,sgn):
    if u is None:
        return sgn*g[-1]
    p,q = map(int,u.as_numer_denom())
    d = len(g)-1
    return sgn*sum(v*p**j*q**(d-j) for j,v in enumerate(g))

def certify(r,sep):
    # Each entry of W*Q_c is polynomial in n of degree <=2(r-1);
    # nonnegative forward differences at N prove positivity at every integer n>=N.
    d,D,n0 = (r-1)//2,2*(r-1),r+2
    checks = [(None,1), (sp.Integer(0),1)]
    checks += [(u,(-1)**(d-i)) for i,u in enumerate(sep,1)]
    counts = [0,0]
    minpos,largest_shift = None,0
    for c in vertices(r,n0):
        for u,sgn in checks:
            for shift in (0,8,32,128):
                vals = [signed_value(vertices(r,n)[c],u,sgn)
                        for n in range(n0,n0+shift+D+1)]
                if min(vals[:shift+1])<=0:
                    print("separator fails at", (r,n0+next(i for i,v in enumerate(vals[:shift+1])
                                                            if v<=0),c), "point",u)
                    return
                v = vals[shift:]
                coeff = []
                while v:
                    coeff.append(v[0])
                    v = [b-a for a,b in zip(v,v[1:])]
                if min(coeff)>=0:
                    counts[0] += sum(x>0 for x in coeff)
                    counts[1] += coeff.count(0)
                    m = min(x for x in coeff if x>0)
                    minpos = m if minpos is None else min(minpos,m)
                    largest_shift = max(largest_shift,shift)
                    break
            else:
                print("Newton test inconclusive",r,c,u)
                return
    print("ALL n >=",n0,"rank",r,"interlacer roots",sep,
          "Newton coefficients (+,0)",tuple(counts),"minimum positive",minpos,
          "maximum shift",largest_shift)

def experiment(r):
    d = (r-1)//2
    ns = sorted({r+2,r+3,r+5,2*r,3*r,5*r,50,1000,10**6})
    boxes = []
    for n in ns:
        local = []
        for c,g in vertices(r,n).items():
            P = sp.Poly.from_list(list(reversed(g)),t,domain=sp.ZZ)
            I = P.intervals(eps=sp.Rational(1,10**8))
            if P.degree()!=d or len(I)!=d or any(m!=1 or b>=0 for (a,b),m in I):
                print("vertex needs investigation", (r,n,c), "coefficients",g,"intervals",I)
                return
            local.append([ab for ab,m in I])
        lg = gaps(local,d)
        if any(lo>=hi for lo,hi in lg):
            print("fixed-n gap not separated", (r,n),lg)
            for c,b in zip(vertices(r,n),local):
                print("boxes",c,b)
            return
        boxes.extend(local)
    print("rank",r,"fixed-n strict common interlacers at",ns,"vertices tested",len(boxes))
    gg = gaps(boxes,d)
    if all(lo<hi for lo,hi in gg):
        certify(r,[separator(lo,hi) for lo,hi in gg])
    else:
        print("no single separated interlacer across sample sizes",gg)

for r in (7,9,11):
    experiment(r)
```
