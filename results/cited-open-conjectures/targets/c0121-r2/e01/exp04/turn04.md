```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import product
from math import comb, factorial
import sympy as sp
from sympy.polys.rings import ring
from sympy import ZZ

a,b,c,d,e,f = xs = sp.symbols("a b c d e f")
P = a*f*d + (b+c)*d + c*(b+c)*(e+f)
U = (a*f+b+c)*(d+f) + c*(b+c)*e
V = f*(a+c)*d + b*d + c*b*(e+f)
p14, p03, p06, p47 = (b+c)/a, (a+c)/b, (c*e+d)/f, (d+f)/e
p05, p07 = (c+p06)/d, (1+p06)/e
for delta in ((1+p05*p14)/c-P/(a*c*d*f),
              (p47+p07*p14)/c-U/(a*c*e*f),
              (p03+p05)/c-V/(b*c*d*f)):
    assert sp.cancel(delta) == 0
print("All three Laurent expressions verified by Ptolemy.", flush=True)

def fall(x,k):
    val = 1
    for i in range(k):
        val = val*(x-i)
    return val

# Count ordered colors for four restricted slots, grouping identical weights.
layouts = []
for p in (2,1,0):
    s = 2-p
    masks = [(0,1)]*p + [(0,1,2,3)]*p + [(0,1,2)]*s + [(1,)]*s
    layout = Counter()
    for seq in product(*masks):
        ell = sum(t != 0 for t in seq[p:2*p])
        layout[(ell,tuple(seq.count(i) for i in range(4)))] += 1
    layouts.append((s,layout))

def rows(A,J,E,G,B):
    # J is the actual number of bare slots, B the actual number of marks;
    # previously these were j+4 and B_old+2. No interior assumption now.
    n = J+E+G
    colors = A,J,E,G
    ans = []
    for s,layout in layouts:
        h = 0
        for (ell,counts),mult in layout.items():
            term = mult*fall(B,ell)*fall(n-B,s)*fall(n-ell-s,2-ell-s)
            for x,k in zip(colors,counts):
                term = term*fall(x,k)
            h = h+term
        ans.append(h)
    return ans

for m in (0,1,2,4):
    N = m+4
    direct = defaultdict(lambda:[0,0,0])
    poly = sp.Poly(P,*xs)**m * sp.Poly(U*V,*xs)**2
    for (A,B,C,D,E,F),value in poly.terms():
        if F-2*A-B-C+E+N != 2:
            continue
        k = A+B+C-N
        ell = 2*N-A-B-C-D
        assert 0 <= ell <= 2
        direct[A,N-A-k,E,k-E,B][2-ell] = int(value)
    count = 0
    for A in range(N+1):
        n = N-A
        for J in range(n+1):
            for E in range(n-J+1):
                G = n-J-E
                for B in range(n+1):
                    h = direct.get((A,J,E,G,B),[0,0,0])
                    if n < 2:
                        assert h[2] == 0
                        continue
                    r = rows(A,J,E,G,B)
                    ways = (factorial(N)//(factorial(A)*factorial(J)*factorial(E)*factorial(G)))*comb(n,B)
                    scale = fall(N,4)*fall(n,2)
                    assert [x*scale for x in h] == [r[0]*ways,4*r[1]*ways,r[2]*ways]
                    count += 1
    print("Direct full-numerator check:",m,count,"color/mark tuples",flush=True)

R,A,u,v,w,z = ring("A,u,v,w,z",ZZ)
@lru_cache(None)
def stir(n,k):
    if n == 0:
        return int(k == 0)
    if k <= 0 or k > n:
        return 0
    return k*stir(n-1,k)+stir(n-1,k-1)

def falling_basis(poly):
    dic = dict(poly)
    for i in range(5):
        nxt = defaultdict(int)
        for key,c in dic.items():
            for k in range(key[i]+1):
                s = stir(key[i],k)
                if s:
                    nxt[key[:i]+(k,)+key[i+1:]] += c*s
        dic = {key:c for key,c in nxt.items() if c}
    return dic

# This includes every possible three-position d-slice of the same family:
# fixing the extra f-degree at 0,1,3,4 gives at most two adjacent positions.
for name,par in [
    ("B<=J", (u+v,w,z,u)),
    ("J<=B<=J+E", (u,v+w,z,u+v)),
    ("J+E<=B", (u,v,w+z,u+v+w))
]:
    r0,r1,r2 = rows(A,*par)
    for bound in (16,1):
        diff = 16*r1*r1-bound*r0*r2
        fb = falling_basis(diff)
        neg = [(key,c) for key,c in fb.items() if c<0]
        print(name,"bound",bound,"terms",len(fb),"min",min(fb.values()),
              "negatives",len(neg),"examples",neg[:3],flush=True)
```
