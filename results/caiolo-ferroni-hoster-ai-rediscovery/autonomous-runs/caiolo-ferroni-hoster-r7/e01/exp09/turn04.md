```python
from math import comb
from itertools import accumulate
import sympy as sp

R = 26
ranks = (6, 7, *range(17, R+1))
Q = 2*(R-1)

def triangle(m):
    rows = [[1]]
    for b in range(1, R+Q+1):
        a = rows[-1]
        rows.append([1]+[(a[j] if j<len(a) else 0)+(1+m*(b-j))*a[j-1]
                         for j in range(1,min(b,R-1)+1)])
    return rows

St = [[1]]
for b in range(1,R+Q+1):
    a = St[-1]
    St.append([1]+[(a[j] if j<len(a) else 0)+(b-j)*a[j-1]
                   for j in range(1,min(b,R-1)+1)])

def to_gamma(p):
    assert p == p[::-1]
    D = len(p)-1
    g = []
    for i in range(D//2+1):
        g.append(p[i]-sum(c*comb(D-2*j,i-j) for j,c in enumerate(g)))
    return tuple(g)

V = {}
for m in range(2,R+2):
    T = triangle(m)
    pw = [m**j for j in range(R)]
    for q in range(Q+1):
        full, loss = [None], [None]
        for d in range(1,R+1):
            b = d+q
            # Z_y(s,t)=y^rank(s,t); the definitions imply
            # (Z_{-1}-x Z_{-x}) H* = (1-x) Z_{-x}.
            # Store first differences in x to multiply by 1+x+...+x^j.
            f, l = [(-1)**(d+1)]+[0]*d, [0]*(d+1)
            for j in range(1,d):
                sign = (-1)**(j+1)
                N = sign*T[b][j]
                A = sign*St[b-1][j-1]*pw[j-1]
                B = sign*St[b-1][j]*pw[j]
                for i,(y,z) in enumerate(zip(full[d-j],loss[d-j])):
                    v,w = N*y,A*y+B*z
                    f[i] += v
                    f[i+j+1] -= v
                    l[i] += w
                    l[i+j+1] -= w
            F,L = list(accumulate(f[:-1])),list(accumulate(l[:-1]))
            full.append(F)
            loss.append(L)
            if d in ranks and q<=2*(d-1) and m<=d+1:
                V[d,q,m] = to_gamma([y-b*z for y,z in zip(F,L)]),to_gamma(F)

def marked(r,q,m,k):
    a,b = V[r,q,m]
    n = r+q
    v = [k*y+(n-k)*x for x,y in zip(a,b)]
    assert all(c%n==0 for c in v)
    return tuple(c//n for c in v)

assert marked(6,0,3,1) == (40040,455696,439178)
assert marked(7,1,2,7) == (1942143,51491797,132176324,24768135)

def differences(a):
    out = []
    while a:
        out.append(a[0])
        a = [tuple(y-x for x,y in zip(u,v)) for u,v in zip(a,a[1:])]
    return out

M = sp.Symbol("m")
for k in range(1,7):
    dif = differences([marked(6,0,m,k) for m in range(2,8)])
    g = [sp.Poly(sum(v[i]*sp.prod(M-2-j for j in range(h))/sp.factorial(h)
                     for h,v in enumerate(dif)),M) for i in range(3)]
    D = g[1]**2-4*g[0]*g[2]
    isol = []
    for (a,b),mult in D.intervals(eps=sp.Rational(1,10**8)):
        if a==b:
            isol.append((str(a),mult))
        else:
            lo,hi = sp.floor(1000*a),sp.ceiling(1000*b)
            assert D.count_roots(lo/1000,hi/1000)==1
            isol.append(((int(lo),int(hi)),mult))
    print("r6 k",k,"real discriminant roots (paired endpoints in thousandths)",
          isol,"D(3)",D.eval(3),flush=True)

def sign_at(p,a,h):
    v = p[-1]
    for i,c in enumerate(reversed(p[:-1]),1):
        v = (c << (i*h))-a*v
    return (v>0)-(v<0)

for r in ranks:
    d = (r-1)//2
    corners = V[r,0,2]
    polys,early = [],[]
    for k in (0,1):
        rows = [differences([V[r,q,m][k] for m in range(2,r+2)])
                for q in range(2*r-1)]
        for col in zip(*rows):
            dif = differences(list(col))
            polys.extend(dif)
            early.extend([dif[0],dif[-1]])
    polys = list(dict.fromkeys((*corners,*early,*polys)))
    assert all(p[0]>=0 and p[-1]>=0 for p in polys)
    assert all(p[0]>0 and p[-1]>0 for p in corners)
    bands = [[]]
    for e in range(-2*r-2,9):
        for mant in range(32,64):
            a,h = mant,5-e
            if h<0:
                a,h = a<<(-h),0
            while h and a%2==0:
                a,h = a//2,h-1
            s = sign_at(corners[0],a,h)
            if s:
                if s!=(-1)**(len(bands)-1):
                    bands.append([])
                bands[-1].append((a,h))
    nodes = []
    if len(bands)==d+1:
        for i,band in enumerate(bands[1:-1],1):
            s = (-1)**i
            for a,h in sorted(band,key=lambda z:(z[0]+(1<<z[1]),z[1])):
                if all(sign_at(p,a,h)==s for p in corners) and all(
                    s*sign_at(p,a,h)>=0 for p in polys):
                    nodes.append(str(sp.Rational(-a,1<<h)))
                    break
            else:
                nodes.append("?")
    print("all n>=r, all k, all integer m>=2; r",r,"interior separators",
          nodes,"complete",len(nodes)==d-1 and "?" not in nodes,flush=True)
```
