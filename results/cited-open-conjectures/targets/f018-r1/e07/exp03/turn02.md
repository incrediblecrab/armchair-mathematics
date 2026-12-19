```python
from collections import defaultdict
from itertools import product
from math import comb, factorial
from fractions import Fraction

# Height monomials x=(b,c/a,d/b,e/(cf),f/d,d/e).
# After removing the indicated Laurent prefactors, each Ptolemy expansion
# has the following support; each string is a squarefree height monomial.
supports = [
    ("","5","45","345","2345","12345"),  # 18, prefactor 1/e
    ("","5","45","345","2345"),          # 28, a/e
    ("","4","34","46","346"),            # 36, b/d
    ("","5","45","345"),                 # 38, b/e
    ("","4","46"),                       # 46, c/d
    ("","6","56"),                       # 68, 1/f
]
pref = [(0,0,0,0,-1,0),(1,0,0,0,-1,0),(0,1,0,-1,0,0),
        (0,1,0,0,-1,0),(0,0,1,-1,0,0),(0,0,0,0,0,-1)]
base = (2,2,4,3,5,1)
u = (0,3,-2,-4,-3,-5)
def height(v):
    a,b,c,d,e,f = v
    return (b+d+e+f,-a,d+e+f,-a-c,f-a-c,-a-c-e)
offset = tuple(sum(m*v[i] for m,v in zip(base,pref)) for i in range(6))
z = [height(tuple(u[i]-offset[i]+s*(i==4) for i in range(6))) for s in (-1,0,1)]
def pack(word):
    return sum(1 << (6*(int(i)-1)) for i in word)
F = {0:1}
for S,m in zip(supports,base):
    shifts = list(map(pack,S))
    for _ in range(m):
        G = defaultdict(int)
        for t,c in F.items():
            for d in shifts:
                G[t+d] += c
        F = G
assert len(F)==48916
fibers = [dict() for _ in z]
for t,c in F.items():
    h = tuple((t >> (6*i)) & 63 for i in range(6))
    for s,target in enumerate(z):
        if h[:2]==target[:2]:
            fibers[s][tuple(x-y for x,y in zip(target[2:],h[2:]))] = c
assert tuple(f.get((0,0,0,0),0) for f in fibers)==(1444800,3066600,359000)

def mult(ds,leading):
    counts = ds[:leading]+ds[leading+1:]
    if min(counts)<0:
        return 0
    z = factorial(sum(counts))
    for x in counts:
        z //= factorial(x)
    return z

# I,J index the leading monomials in the two ordered supports above.
# t is the change in the number of copies of 38 using height 4.
# The displayed seven deltas uniquely specify all stage multiplicities.
def make_table(I,J):
    table = defaultdict(lambda:[0,0,0])
    for s,f in enumerate(fibers):
        for (d3,d4,d5,d6),c in f.items():
            lo = max(([d3] if I!=2 else [])+([d4] if J!=0 else []))
            hi = min(([d5] if I!=1 else [])+([d4-d6] if J!=1 else []))
            for t in range(lo,hi+1):
                a = (-d5,d5-t,t-d3,d3)
                b = (t-d4,d4-t-d6,d6)
                mults = mult(a,I)*mult(b,J)
                if mults:
                    table[-a[I],-b[J]][s] += c*mults
    return table

def advance(values):
    out=[]
    while values:
        out.append(values[0])
        values=[b-a for a,b in zip(values,values[1:])]
    return out
def grid(tab):
    A=2*max(j for j,k in tab)
    B=2*max(k for j,k in tab)
    rows=[[[0,0,0] for m in range(B+1)] for n in range(A+1)]
    for (j,k),cs in tab.items():
        for n in range(j,A+1):
            t=comb(n,j)
            for m in range(k,B+1):
                b=t*comb(m,k)
                r=rows[n][m]
                for i in range(3):
                    r[i]+=b*cs[i]
    ds=[[c*c-l*r for l,c,r in line] for line in rows]
    coeff=list(zip(*(advance(list(col)) for col in zip(*(advance(line) for line in ds)))))
    bad=[(i,j,c) for i,line in enumerate(coeff) for j,c in enumerate(line) if c<0]
    witness=next(((n,m,r) for n,line in enumerate(rows) for m,r in enumerate(line)
                  if r[1]**2<r[0]*r[2]),None)
    smallest=min((Fraction(c*c,l*r),n,m) for n,line in enumerate(rows)
                 for m,(l,c,r) in enumerate(line) if l*r)
    nz=[(i,j,c) for i,line in enumerate(coeff) for j,c in enumerate(line) if c]
    return (A,B),len(nz),len(bad),bad[:2],witness,smallest

# (1,1) would require height 4 both negative and positive; (2,0)
# would likewise require both signs. The other ten pairs are exposed.
for I,J in product(range(4),range(3)):
    if (I,J) in ((1,1),(2,0)):
        continue
    tab=make_table(I,J)
    if (I,J)==(1,0):  # bf/(de), c/d
        assert tab[1,2]==[1617000,2128800,136625] and len(tab)==45
    dims,nz,neg,examples,wit,small=grid(tab)
    print("vertices",I,J,"entries",len(tab),"grid degrees",dims,
          "nonzero/negative determinant differences",(nz,neg),
          "negative examples",examples,"witness",wit,
          "min grid ratio and (n,m)",small,flush=True)
```
