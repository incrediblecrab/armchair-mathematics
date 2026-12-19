```python
from itertools import permutations, product
from fractions import Fraction as F
from math import isqrt, lcm
import numpy as np
import sympy as sp
from scipy.optimize import linprog

# At matched planar directions (4,3)/5, try the largest third coefficient
# for which the two axes could remain optimal for every Alice tilt.
# Normalize W to diag(4/5,3/5,3/5). At planar length l=0 the e1,e3
# CHSH pair already rules out increasing its last entry.
tail = list(product((-1,1), repeat=2))
def canon(h):
    return h if next(x for x in h if x)>0 else tuple(-x for x in h)
def orb(h):
    return {canon((h[0], y*h[1], *(h[2+tail.index((i*y,j*z))] for i,j in tail))) for y,z in tail}

raw = set()
for typ in ("000011","001111","011112","111111","111113","111122","111223"):
    for v in set(permutations(map(int,typ))):
        ix = [i for i in range(6) if v[i]]
        for signs in product((-1,1), repeat=len(ix)-1):
            h = list(v)
            for i,z in zip(ix[1:],signs):
                h[i] *= z
            raw.add(tuple(h))
R = sorted({min(orb(h)) for h in raw})
S = sorted({min(orb((1,)+s)) for s in product((-1,1),repeat=5)})
A4 = np.array([[4*sum(abs(sum(x*y for x,y in zip(s,h))) for s in orb(t))//len(orb(t))
                for t in S] for h in R], dtype=np.int64)
assert (len(raw),len(R),len(S)) == (3254,848,10)

polys = []
for i,j,*h in R:
    p = sum(h)
    q = sum(x*y for x,(y,z) in zip(h,tail))
    t = sum(x*z for x,(y,z) in zip(h,tail))
    # 625 ||W U^T h||^2 = A+B*l+C*l^2, including l=0 and l=1.
    polys.append((400*i*i+225*j*j+225*t*t, 640*i*p+270*j*q, 256*p*p+81*q*q-225*t*t))

def sqrtup(v):
    assert v>=0
    a,b = isqrt(v.numerator),isqrt(v.denominator)
    if a*a==v.numerator and b*b==v.denominator:
        return F(a,b)
    d = 10**7
    return F(1+isqrt((d*d*v.numerator-1)//v.denominator),d)

def upper(lo,hi):
    result = [[],[]]
    for A,B,C in polys:
        def g(v): return A+(B+C*v)*v
        # Chord for convex norms; tangent for concave norms. The sign of
        # the second derivative in the interior is the sign of 4AC-B^2.
        if 4*A*C>=B*B:
            for a,v in zip(result,(lo,hi)):
                a.append(sqrtup(g(v)/625))
        else:
            t = lo if lo==0 else hi if hi==1 else (lo+hi)/2
            if g(t)==0:
                t=(lo+hi)/2
            assert g(t)>0
            for a,v in zip(result,(lo,hi)):
                num = 2*A+B*(t+v)+2*C*t*v
                assert num>=0
                a.append(sqrtup(num*num/(2500*g(t))))
    return result

def mass(b):
    fb = np.array(list(map(float,b)))
    r = linprog(np.arange(10)/1000, A_ub=-A4/4, b_ub=-fb, A_eq=[np.ones(10)], b_eq=[1.],
                bounds=(0,None),method="highs-ds",
                options=dict(primal_feasibility_tolerance=1e-10,dual_feasibility_tolerance=1e-10))
    if not r.success:
        if r.status==2:
            return None
        raise RuntimeError(r.message)
    w = r.x
    def check(pp):
        if min(pp)<0 or sum(pp)!=1:
            return None
        d=lcm(*(x.denominator for x in pp))
        m=[int(x*d) for x in pp]
        scores=A4@np.array(m,dtype=object)
        if all(int(z)*y.denominator>=4*d*y.numerator for z,y in zip(scores,b)):
            return d,tuple(m)
    for d in (25,50,100,250,1000,10000,10**7):
        pp=[F(round(x*d),d) for x in w]
        pp[np.argmax(w)]+=1-sum(pp)
        out=check(pp)
        if out is not None:
            return out
    # Reconstruct a basic feasible point; only the integer checks accept it.
    rows=[[1]*10]; vals=[F(1)]
    candidates=[([int(k==j) for k in range(10)],F(0)) for j in np.flatnonzero(w<1e-9)]
    slack=A4@w/4-fb
    candidates += [(A4[j].tolist(),4*b[j]) for j in np.argsort(abs(slack)) if abs(slack[j])<2e-8]
    for row,val in candidates:
        if np.linalg.matrix_rank(rows+[row])>len(rows):
            rows.append(row); vals.append(val)
            if len(rows)==10:
                return check(list(map(F,sp.Matrix(rows).inv()*sp.Matrix(vals))))
    return None

def exact_check(lo,hi,m,n):
    d0,a=m; d1,b=n
    v0=A4@np.array(a,dtype=object); v1=A4@np.array(b,dtype=object)
    smallest=None
    for (A,B,C),x,y in zip(polys,v0,v1):
        p=F(int(x),4*d0); q=F(int(y),4*d1)-p
        w=hi-lo
        c0=625*p*p-(A+lo*(B+C*lo))
        c1=1250*p*q-w*(B+2*C*lo)
        c2=625*q*q-C*w*w
        low=min(c0,c0+c1+c2)
        if c2>0 and -2*c2<c1<0:
            low=min(low,c0-c1*c1/(4*c2))
        assert low>=0, (lo,hi,A,B,C,low)
        if low>0 and (smallest is None or low<smallest):
            smallest=low
    return smallest/625 if smallest is not None else None

queue=[(F(0),F(1),0)]
good=[]; bad=[]
while queue:
    lo,hi,depth=queue.pop()
    b0,b1=upper(lo,hi)
    m=mass(b0); n=mass(b1) if m is not None else None
    if n is not None:
        gap=exact_check(lo,hi,m,n)
        good.append((lo,hi,m,n,gap))
    elif depth==8:
        bad.append((lo,hi))
    else:
        mid=(lo+hi)/2
        queue.extend([(mid,hi,depth+1),(lo,mid,depth+1)])
length=sum((hi-lo for lo,hi,*_ in good),F(0))
assert length+sum((hi-lo for lo,hi in bad),F(0))==1
print("Matched slice, normalized last singular value 3/5: certified length",length,
      "intervals",len(good),"unresolved",len(bad),bad[:4])
print("Sign orbit order",S)
for lo,hi,m,n,gap in (good if len(good)<=12 else sorted(good,key=lambda row:row[0]-row[1])[:5]):
    print("l interval",lo,hi,"linearly interpolate these endpoint mass vectors:",m,n,
          "smallest strictly positive ray minimum squared gap",gap)
```
