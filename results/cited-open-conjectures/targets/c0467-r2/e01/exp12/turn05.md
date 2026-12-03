```python
from itertools import product, permutations
from collections import Counter
from math import comb
import sympy as sp

# Directly enumerate the auxiliary balanced-word orbits at p=3,m=1.
# Letters 0,1 are fixed zeroes; 2,3 have weights +1,-1 and are exchanged.
n = 8
seen, counts = set(), Counter()
for w in product(range(4), repeat=n):
    if w in seen or not w.count(2) or w.count(2) != w.count(3):
        continue
    L = []
    for z in range(2):
        v = tuple(5-c if z and c >= 2 else c for c in w)
        for i in range(n):
            u = v[i:]+v[:i]
            seen.add(u)
            if u == w:
                L.append((i,z))
    h = len(L)
    a = int(any(z for i,z in L))
    counts[h,a] += 1
print("p=3,m=1 balanced words minus z-fixed: graph-orbit multiplicities",sorted(counts.items()))
assert sum(c*2*n//h for (h,a),c in counts.items()) == comb(16,8)-2**8

# Special p=3,m=1 lift: move just four graph orbits upstairs.
small = [(0,2,0,5),(0,2,1,30),(2,4,1,3),(2,8,1,1),(0,1,0,70)]
def marks(p,cert):
    n=p*p-1
    ds=[d for d in range(2,n+1) if n%d==0]
    ans=[]
    for z in (0,1):
        for d in [1,0]+ds:
            c0 = p*p if d==1 else p if d==0 else 1+n//d
            v=2**(c0-1)
            for r,h,a,c in cert:
                i=d or 1
                if h%i or z!=a*((h//i)%2):
                    continue
                W=2*n//h
                num=W*p**(2-r)*(p**r-1)
                if d==0: assert num%n==0
                v+=c*(W*p**(2-r) if d==1 else num//n if d==0 else W)
            ans.append(v)
    return ans
print("small lift marks", marks(3,small))
assert marks(3,small)==[12870,18,70,6,2,256,4,256,16,4]

# Uniform supply and dimension bounds: certify induction for every p>=5,
# and the exceptional start p=3,m>=2. All polynomials are shifted so that
# nonnegative coefficients certify the inequality on the full half-line.
x=sp.symbols('x')
def positive(expr, start):
    P=sp.Poly(sp.expand(expr.subs(x,x+start)),x)
    coeff=P.all_coeffs()
    assert min(coeff)>=0 and P.TC()>0
    return coeff
N=x*x-2                          # number of available upgrades required
L=2*(x+1)*N                       # translation budget required
J=(2*x+1)*(1+2*x*(x+1))           # sufficient dimension bound
print("growth certificates (descending coefficients)",
      positive(2*N-N.subs(x,x+1),5),
      positive(2*L-L.subs(x,x+1),5),
      positive(2*J-J.subs(x,x+1),24))
# C(p)=(p-1)*2^(p-2) grows by at least 2; B(p)=p*C(2p-2,p-1)-2^(p-1)
# grows by at least 3, since C(2p,p)/C(2p-2,p-1)=4-2/p.
print("B growth margin times p",positive((x+1)*(4*x-2)-3*x*x,5))
for p,m in [(5,1),(3,2)]:
    n=p*p-1
    supply=m*(p-1)*2**(p-2)
    B=p*comb(2*p-2,p-1)*m**(p-1)-2**(p-1)
    lhs=(4*m)**(n//2)
    print("base p,m",p,m,"supply",supply,n-1,"budget",B,2*(p+1)*(n-1),
          "dimension",lhs,int(J.subs(x,n)))
    assert supply>=n-1 and B>=2*(p+1)*(n-1) and lhs>=J.subs(x,n)

# Independently verify the named p=2 orbit witnesses on every element,
# not just one representative of an order.
I=(0,1,2,3)
A=[a for a in permutations(I) if sum(a[i]>a[j] for i in I for j in I if i<j)%2==0]
G=list(product(A,(0,1)))
def mul(g,h): return tuple(g[0][i] for i in h[0]),g[1]^h[1]
def inv(g): return tuple(g[0].index(i) for i in I),g[1]
def subgroup(*gens):
    v=[(I,0)]; S=set(v)
    for x in v:
        for y in gens:
            g=mul(x,y)
            if g not in S: S.add(g);v.append(g)
    return S
a=(1,0,3,2); b=(2,3,0,1); c=(1,2,0,3)
Hs=[subgroup((a,0),(I,1)), set(G), subgroup((a,1)),
    subgroup((a,0),(b,1)), subgroup((c,0)), subgroup()]
coef=[[1,2,1,0,0,0],[0,0,4,2,1,3],[0,0,4,0,0,8],[0,0,0,0,0,5]]
m=sp.symbols('m')
for g in G:
    fixed=sum(i==j for i,j in enumerate(g[0]))
    f=[20*m**3,4*m,2*m,8,8*m**2,2][3*g[1]+(4,0,1).index(fixed)]
    cols=[sum(mul(mul(inv(u),g),u) in H for u in G)//len(H) for H in Hs]
    poly=sum(sp.prod(m-j for j in range(1,k+1))/sp.factorial(k)*
             sum(v*w for v,w in zip(row,cols)) for k,row in enumerate(coef))
    assert sp.expand(poly-f)==0
print("p=2 named coset witnesses: Newton polynomial identity on all 24 elements")
```
