```python
from itertools import product
from functools import cache
from math import comb
from fractions import Fraction
import sympy as sp

z = sp.Symbol("z")

@cache
def basis(q, m):
    # Bottom row of A^{-1}, followed by A^{-1}T, truncated after x^4.
    # A_j=(-1)^j(1+...+x^j), T_j=(-x)^j.
    @cache
    def gb(a,b):
        if b == 0 or a == b:
            return 1
        return gb(a-1,b-1) + q**b*gb(a-1,b)
    out = []
    for mask in range(4):
        ds = [0]+[d for d in (1,2) if mask & (1<<(d-1))]+[3]
        F = {}
        for u,a,d in sorted(product(range(3),range(5),ds), key=sum):
            r = u+a+d
            f = [int(r==0),0,0,0,0]
            ht = [0]*5
            for (v,b,e), old in F.items():
                if v>u or b>a or e>d:
                    continue
                j = r-v-b-e
                c = (-1)**j*gb(a,b)*q**((a-b)*e)
                if (u,v)==(2,1):
                    c *= m+1
                for i in range(5):
                    f[i] -= c*sum(old[max(0,i-j):i+1])
                    if i>=j:
                        ht[i] += c*old[i-j]
            F[u,a,d]=f
        h = [s+t for s,t in zip(f,ht)]
        g=[]
        for i in range(5):
            g.append(h[i]-sum(g[j]*comb(8-2*j,i-j) for j in range(i)))
        out.append(g)
    return [[sum((-1)**((k^t).bit_count())*out[t][i] for t in range(4) if (t&k)==t)
             for i in range(5)] for k in range(4)]

def pencil(q,w):
    def ev(m):
        B = basis(q,m)
        return tuple(sum(w[j]*B[j][i] for j in range(4)) for i in range(5))
    a,b = ev(1),ev(2)
    return a,tuple(v-u for u,v in zip(a,b))

assert pencil(2,(1,7,7,21))[0] == (2097152,114913280,747999008,833289048,86132160)

def ends(g):
    p=sp.Poly.from_list(g[::-1],z,domain=sp.ZZ)
    if p.degree()!=4 or p.LC()<=0 or p.eval(0)<=0:
        return None
    roots=p.intervals(eps=sp.Rational(1,10**8))
    if len(roots)!=4 or any(n!=1 or b>=0 for (a,b),n in roots):
        return None
    return [ab for ab,n in roots]

# Start N at a basis and add one point at a time. If t new secants
# through the added point contain one old point and h contain >=2,
# then (delta n,delta lines,delta incidences)=(1,t,2*t+h).
# The allowed triangle strip t,h>=0, 2<=t+h<=q+1 has four vertices.
# A common separator at each gap for all these generators and both
# m-endpoints certifies every spanning N, without enumerating profiles.
for q in (2,3,4,5,7,9,16,31,101,1009,65537):
    weights={"basis":(1,3,3,6)}
    for t,h in [(2,0),(0,2),(q+1,0),(0,q+1)]:
        weights[t,h]=(0,1,t,2*t+h)
    rs={}
    bad=[]
    for label,w in weights.items():
        for j,g in enumerate(pencil(q,w)):
            r=ends(g)
            if r is None:
                bad.append((label,j))
            else:
                rs[str(label)+"/"+str(j)]=r
    if bad:
        print("q",q,"generators lacking four simple negative roots:",bad)
        continue
    gaps=[]
    for i in range(3):
        L,whoL=max((r[i][1],k) for k,r in rs.items())
        R,whoR=min((r[i+1][0],k) for k,r in rs.items())
        gaps.append((float(L),float(R),whoL,whoR))
    print("q",q,"common",all(L<R for L,R,_,_ in gaps),
          "inner bounds on common gaps and extremizers",gaps,flush=True)
```
