```python
from functools import cache
from itertools import product
from math import comb, factorial, lcm
import numpy as np
import sympy as sp

@cache
def ga(n,k,s):
    if not 0 <= k <= n: return 0
    if k in (0,n): return 1
    return ga(n-1,k-1,s) + s**k * ga(n-1,k,s)

@cache
def span(q,i,u):
    return comb((q**i-1)//(q-1),u) - sum(
        ga(i,d,q)*span(q,d,u) for d in range(i))

Ds = sorted(((i,j) for i in range(4) for j in range(3) if i+j<4),key=sum)+[(3,2)]
def rank(D): return 5+min(4,sum(D))

@cache
def lower(q,l):
    rows = []
    for I,(i,j) in enumerate(Ds):
        small = {}
        for u in range(9):
            for d in range(i+1):
                n = ga(i,d,q)*span(q,d,u)
                if not n: continue
                for v in range(min(8-u,(0,1,l)[j])+1):
                    k = u+v
                    h = min(4,d+min(v,2))
                    m = n*comb((0,1,l)[j],v)
                    for a in range(min(5,5+h-k)):
                        small[a,k] = small.get((a,k),0)+m
        big = [(J,ga(i,d,q)*(l if (j,h)==(2,1) else 1))
               for J,(d,h) in enumerate(Ds[:I]) if d<=i and h<=j]
        rows.append((tuple(small.items()),big))
    return rows

xs = (0,1,2,-2,-1)
T = sp.Matrix([[x**i*(1+x)**(8-2*i) for i in range(5)] for x in xs]).inv()
den = lcm(*(int(v.q) for v in T))
T = [[int(v*den) for v in row] for row in T.tolist()]

@cache
def weights(p,x):
    A = [(-1)**e*sum(x**i for i in range(e+1)) for e in range(10)]
    B = [(-x)**e for e in range(10)]
    f = {}
    for a in range(5):
        for k in range(9-a):
            f[a,k] = 1 if a+k==0 else -sum(
                ga(a,b,p)*comb(k,h)*A[a+k-b-h]*f[b,h]
                for b in range(a+1) for h in range(k+1) if b+h<a+k)
    # At the overall top combine the last inversion step with multiplication by B.
    W = {R:[(B[e] if R==9 else 0)-A[e] for e in range(10)] for R in range(5,10)}
    return {R:{(a,k):ga(5,a,p)*v*W[R][R-a-k] for (a,k),v in f.items() if a+k<R}
            for R in W},W

def gamma(p,q,l):
    sub = lower(q,l)
    H = []
    for x in xs:
        smallW,W = weights(p,x)
        vals = []
        for D,(small,big) in zip(Ds,sub):
            R = rank(D)
            vals.append(sum(m*smallW[R][ak] for ak,m in small)
                      + sum(m*W[R][R-rank(Ds[J])]*vals[J] for J,m in big))
        H.append(vals[-1])
    out = [sum(v*h for v,h in zip(row,H)) for row in T]
    assert all(v%den==0 for v in out)
    return tuple(v//den for v in out)

assert gamma(2,2,2)==(202267,35323852,460956484,870857308,138654898)

def differences(a):
    a = a.copy()
    for axis in range(3):
        v = np.moveaxis(a,axis,0)
        for k in range(1,len(v)):
            v[k:] = v[k:]-v[k-1:-1]
    return a

def transform(a,M,axis):
    v = np.moveaxis(a,axis,0)
    w = M @ v.reshape(len(v),-1)
    return np.moveaxis(w.reshape(len(M),*v.shape[1:]),0,axis)

def evaluate_grid(c,sizes):
    for axis,n in enumerate(sizes):
        c = transform(c,np.array([[comb(i,j) for j in range(c.shape[axis])]
                                  for i in range(n)],dtype=object),axis)
    return c

def shifted_powers(c):
    for axis,n in enumerate(c.shape[:3]):
        M = np.zeros((n,n),dtype=object)
        f = [1]
        for j in range(n):
            M[:j+1,j] = [v*(factorial(n-1)//factorial(j)) for v in f]
            nxt = [0]*(j+2)
            for k,v in enumerate(f):
                nxt[k] -= j*v
                nxt[k+1] += v
            f = nxt
        c = transform(c,M,axis)
    return c

def stats(c):
    ix,neg = np.argwhere(c!=0),np.argwhere(c<0)
    return (len(ix),len(neg),tuple(map(int,ix.max(axis=0))),
            tuple(map(int,neg[0])) if len(neg) else None)

# A flag crosses from small to saturated flats once. Old and plane Gaussian
# flag degrees are <=10 and <=3. Its largest small subset chooses u<=8
# plane points (degree <=2u) and v<=6 line points (nullity >=v-2).
# If the saturated chain fixes a singleton line point, it uses <=1 line choice total.
sizes = (11,20,7)
grid = np.empty((*sizes,5),dtype=object)
for i,j,k in np.ndindex(sizes):
    grid[i,j,k] = gamma(i+2,j+2,k+2)
c = differences(grid)
print("gamma (support, negatives, degrees, first negative)",
      [stats(c[...,i]) for i in range(5)],flush=True)
big = evaluate_grid(c,tuple(2*n-1 for n in sizes))
for i,j,k in [(11,22,9),(20,38,12),(15,30,7)]:
    assert tuple(big[i,j,k])==gamma(i+2,j+2,k+2)
for i in range(1,4):
    vals = big[...,i]**2-4*big[...,i-1]*big[...,i+1]
    nc = differences(vals)
    print("factor-four",i,"base",vals[0,0,0],
          "Newton",stats(nc),"shifted powers",stats(shifted_powers(nc)),flush=True)

L,t = sp.symbols("L t")
bins = [sp.Poly(sp.prod(L-2-j for j in range(k))/factorial(k),L,domain=sp.QQ)
        for k in range(7)]
def variations(seq):
    s = [sp.sign(v) for v in seq if v]
    return sum(a!=b for a,b in zip(s,s[1:]))
def sweep(p,q):
    vals = [gamma(p,q,l) for l in range(2,10)]
    P = []
    for v in zip(*vals):
        f = sp.Poly(0,L,domain=sp.QQ)
        for b in bins:
            f += v[0]*b
            v = [j-i for i,j in zip(v,v[1:])]
        assert v==[0]
        P.append(f)
    e,d,c,b,a = P
    I,J = 12*a*e-3*b*d+c*c,72*a*c*e+9*b*c*d-27*a*d*d-27*b*b*e-2*c**3
    disc = (4*I**3-J**2).mul_ground(sp.Rational(1,27))
    def isolate(f):
        f = f.clear_denoms(convert=True)[1].primitive()[1]
        assert not f.is_zero
        return [((lo,hi),m) for (lo,hi),m in f.intervals(inf=0,eps=sp.Rational(1,32)) if hi>0]
    roots = [isolate(f) for f in (disc,a)]
    samples = {2}
    for rr in roots:
        for (lo,hi),m in rr:
            samples.update(range(max(2,int(sp.floor(lo))-1),int(sp.ceiling(hi))+2))
    checks = {}
    for l in sorted(samples):
        g = tuple(f.eval(l) for f in P)
        Q = sp.Poly.from_list(g[::-1],gens=t,domain=sp.QQ).sqf_part()
        S = Q.sturm()
        vm = variations([f.LC()*(-1)**f.degree() for f in S])
        v0 = variations([f.TC() for f in S])
        checks[l] = (Q.degree(),vm,v0)
        if vm-v0<Q.degree():
            print("COUNTEREXAMPLE",p,q,l,g,checks[l],flush=True)
    return (disc.degree(),a.degree(),roots,checks)
for p,q in product((2,9,64),repeat=2):
    if max(p,q)==64:
        print("sweep",p,q,sweep(p,q),flush=True)
```
