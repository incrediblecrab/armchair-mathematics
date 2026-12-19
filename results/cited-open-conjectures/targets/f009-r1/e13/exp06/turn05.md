```python
from itertools import product, combinations
from functools import lru_cache
from fractions import Fraction
from math import comb
import numpy as np

I = np.int64
def w(*s):
    return tuple(int(i in s) for i in range(5))
words = [w(),w(*range(5))]+[w(i) for i in range(5)]
words += [w(i,(i+j)%5) for j in (1,2) for i in range(5)]
X = np.array([a+(1,) for a in words],dtype=I)
Y = np.array([(0,0,0),(0,0,1)]+[(0,0,0)]*5+[(1,0,0)]*5+[(1,1,0)]*5,dtype=I)
cones = [((0,0,1),(0,1,3),(1,1,6)),
         ((0,0,1),(1,0,4),(1,1,6)),
         ((0,1,3),(1,1,6),(2,3,14))]
xp = X.tolist()
cc = tuple(range(6))
@lru_cache(None)
def det(b,c):
    if not b: return 1
    return sum((-1)**(len(b)-1+j)*xp[b[-1]][v]*det(b[:-1],c[:j]+c[j+1:])
               for j,v in enumerate(c) if xp[b[-1]][v])
@lru_cache(None)
def cof(b):
    return tuple((-1)**j*det(b,cc[:j]+cc[j+1:]) for j in cc)

perms = [tuple((a+s*i)%5 for i in range(5)) for s in (1,-1) for a in range(5)]
def image(v,g):
    return tuple(v[i] for i in g)
xx,wt,ms = [],[],[]
for m in range(7):
    seen = set()
    for v in product(range(m+1),repeat=5):
        if v in seen or sum(v)-3*min(v)>2*m: continue
        orb = {image(v,g) for g in perms}
        seen |= orb
        xx.append(v+(m,)); ms.append(m)
        wt.append((len(orb),int(len(orb)==1),sum(image(a,perms[5])==a for a in orb)))
xx,wt,ms = [np.array(a,dtype=I) for a in (xx,wt,ms)]
A = np.zeros((3,len(xx),3),dtype=I)
covered = np.zeros((3,len(xx)),dtype=bool)
for b in combinations(range(17),6):
    n = det(b,cc)
    if not n: continue
    adj = np.array([[(-1)**i*(1 if n>0 else -1)*x for x in cof(b[:i]+b[i+1:])] for i in cc],dtype=I)
    n=abs(n)
    C = adj.T @ Y[list(b)]
    slack = X@C-n*Y
    for j,r in enumerate(cones):
        if (slack@np.array(r).T<0).any(): continue
        inside = (xx@adj.T>=0).all(axis=1)
        vals = 2*xx[inside]@C
        assert np.all(vals%n==0)
        vals //= n
        assert np.array_equal(A[j,inside][covered[j,inside]],vals[covered[j,inside]])
        A[j,inside] = vals
        covered[j,inside] = True
assert covered.all()

def cyc(a,n):
    t = np.zeros(a*n+1,dtype=I)
    t[::a] = [(-1)**i*comb(n,i) for i in range(n+1)]
    return t
D = (cyc(1,7),np.convolve(cyc(1,2),cyc(5,1)),np.convolve(cyc(1,3),cyc(2,2)))
def transform(f):
    N = np.array([wt[ms==m].T @ f[ms==m] for m in range(7)])
    E,R,S = [np.convolve(N[:,i],D[i])[:7] for i in range(3)]
    return np.array([10*R,E+4*R-5*S,2*(E-R)])
names = ["constant","p","d","u","K"]+[
    "odd("+"+".join(n for i,n in enumerate(("p","d","u","K")) if mask>>i&1)+")"
    for mask in range(1,16)]
def form(j,l):
    # Return 20 times coefficients, with u=H-q and d=q-p.
    B = np.zeros((len(names),len(xx)),dtype=I)
    B[0] = 2
    shear = xx[:,:5].sum(axis=1)-ms
    for a in (1,2,3):
        B[a] -= 2*shear
    for chamber,T in [(j,((1,0,0,0),(0,1,0,0),(0,0,0,1))),
                      (l,((0,0,1,0),(0,1,0,0),(4,4,4,0)))]:
        coeff = A[chamber]@np.array(T,dtype=I)
        B[1:5] += coeff.T
        mask = (coeff%2)@np.array([1,2,4,8],dtype=I)
        for t in range(1,16):
            B[4+t] -= (mask==t)
    return np.array([transform(row) for row in B])

def describe(F):
    for c,rep in enumerate(("rotation trace","sign","each 2D")):
        print(rep,{name:tuple(str(Fraction(int(x),20)) for x in row) for name,row in zip(names,F[:,c]) if np.any(row)})
baseline = form(0,0)
print("Baseline coefficient vectors in degrees 0,...,6:")
describe(baseline)
for j,l,label in [(1,0,"upper p>=d"),(2,0,"upper K<=3*(p+d) and p<=d"),(0,1,"lower u>=d")]:
    print("Additive chamber correction:",label)
    describe(form(j,l)-baseline)
for j,l in product(range(3),range(2)):
    a = form(j,l)
    assert np.array_equal(a,form(j,0)+form(0,l)-baseline)
    want = np.zeros_like(a[:,1])
    want[2,3] = 40
    print("region",j,l,"entire sign polynomial equals 2*d*t^3:",np.array_equal(a[:,1],want))
```
