```python
import itertools as it
import math
from collections import Counter
from fractions import Fraction as F

import numpy as np
from scipy.optimize import linprog

# At perturbed and unrestricted points, distinguish "the optimum is below 1"
# from "the best CHSH pair actually solves the entire 140-ray LP."
S = np.array([(1,)+s for s in it.product((-1,1), repeat=4)], dtype=int)
rays = set()
for shape in [(0,0,0,1,1),(0,1,1,1,1),(1,1,1,1,2)]:
    for pat in set(it.permutations(shape)):
        for sg in it.product((-1,1), repeat=5):
            h = tuple(i*j for i,j in zip(pat,sg))
            if next(k for k in h if k)>0:
                rays.add(h)
R = np.array(sorted(rays))
A = abs(R @ S.T)
pairs = list(it.combinations(range(5),2))
def pairray(i,j,sign):
    h = tuple(int(k==i)+sign*int(k==j) for k in range(5))
    return sorted_rays.index(h)
sorted_rays = list(map(tuple,R))
P = np.array([(pairray(i,j,1),pairray(i,j,-1)) for i,j in pairs])
assert A.shape==(140,16)
opt = dict(primal_feasibility_tolerance=1e-10, dual_feasibility_tolerance=1e-10)
rng = np.random.default_rng(202612046)
counts = Counter()
comparison = Counter()
best_excess = None
best_record = None
one_example = None

def circle(q):
    return ((1-q*q)/(1+q*q),2*q/(1+q*q))

def ratangle(x):
    x = (x+math.pi/2)%math.pi-math.pi/2
    return circle(F(round(math.tan(x/2)*2**22),2**22))

def setup(rows,t):
    L = math.lcm(*(v.denominator for row in rows for v in row))
    U = np.array([[int(v*L) for v in row] for row in rows],dtype=object)
    assert all(x*x+y*y==L*L for x,y in U)
    x,y = (R@U).T
    p,q = t.numerator,t.denominator
    n = q*q*x*x+p*p*y*y
    D = (p*p+q*q)*L*L
    b = np.sqrt(np.array([v/D for v in n],float))
    return n,D,b

def integers(w,K):
    w = [max(F(0),F(float(x))) for x in w]
    total = sum(w)
    if not total:
        raise ArithmeticError("empty probability group")
    w = [v*K/total for v in w]
    v = [math.floor(x) for x in w]
    for i in sorted(range(len(v)),key=lambda i:w[i]-v[i],reverse=True)[:K-sum(v)]:
        v[i]+=1
    assert min(v)>=0 and sum(v)==K
    return np.array(v,dtype=object)

def lp(c,**args):
    z=linprog(c,method="highs-ds",options=opt,**args)
    if not z.success:
        z=linprog(c,method="highs-ipm",options=opt,**args)
    return z

def pair_certificate(n,b,k,K):
    # Give the two sign-parity classes masses b_plus/2 and b_minus/2.
    # Conditional probabilities within each class are integers divided by K.
    # The dual mass then agrees EXACTLY with the CHSH primal score.
    plus,minus=P[k]
    pos=A[plus]==2
    E=np.array([pos,~pos],float)
    keep=np.ones(140,bool)
    keep[[plus,minus]]=False
    G=A[keep]*np.where(pos,b[plus]/2,b[minus]/2)
    res=lp(np.r_[np.zeros(16),-1.],A_ub=np.c_[-G,np.ones(sum(keep))],
           b_ub=-b[keep],A_eq=np.c_[E,np.zeros(2)],b_eq=[1.,1.],
           bounds=[(0,None)]*16+[(None,None)])
    if not res.success or res.x[-1]<-1e-8:
        return None
    v=np.empty(16,dtype=object)
    for mask in [pos,~pos]:
        v[mask]=integers(res.x[:16][mask],K)
    c=A[:,pos]@v[pos]
    d=A[:,~pos]@v[~pos]
    # Compare c sqrt(n+) + d sqrt(n-) with 2K sqrt(n_h), by two squarings.
    T=(2*K)**2*n-c*c*n[plus]-d*d*n[minus]
    tests=(T<=0)|(T*T<=4*(c*c)*(d*d)*n[plus]*n[minus])
    return v.tolist() if all(tests) else None

def subunit_certificate(n,D,b):
    res=lp(np.r_[np.zeros(16),-1.],
           A_ub=np.c_[-A,np.ones(140)],b_ub=-b,
           A_eq=[np.r_[np.ones(16),0.]],b_eq=[1.],
           bounds=[(0,None)]*16+[(None,None)])
    if not res.success:
        return False
    K=2**52
    v=integers(res.x[:16],K)
    return min(D*(A@v)**2-K*K*n)>0

def check_witness(rows,t,weights,ids):
    M=R[ids].T*np.array(weights,dtype=object)
    U=np.array(rows,dtype=object)
    V=[]
    for x,y in (R[ids] @ U):
        x,y=float(x),float(t*y)
        if x==0 and y==0:
            V.append((F(1),F(0)))
        else:
            sign=1 if x>=0 else -1
            q=F(sign*y/(math.hypot(x,y)+sign*x)).limit_denominator(10**9)
            V.append(tuple(sign*z for z in circle(q)))
    assert all(x*x+y*y==1 for x,y in V)
    H=U.T@M@np.array(V,dtype=object)
    hs=sum(v*v for v in H.flat)
    beta=max(abs(S@M).sum(axis=1))
    if hs>beta**2:
        print("EXACT COUNTEREXAMPLE", "M",M.tolist(),"U",rows,"V",V,
              "H",H.tolist(),"norm squared",hs,"classical",beta,flush=True)
        raise SystemExit

def test(rows,t,kind):
    global best_excess,best_record,one_example
    n,D,b=setup(rows,t)
    vals=b[P].sum(axis=1)/2
    k=int(np.argmax(vals))
    primal=lp(-b,A_ub=A.T,b_ub=np.ones(16))
    if not primal.success:
        counts[kind,"solver unresolved"]+=1
        return
    ids=np.flatnonzero(primal.x>1e-12)
    l=[F(float(primal.x[i])).limit_denominator(10**8) for i in ids]
    beta=max(A[ids].T@np.array(l,dtype=object))
    l=[v/beta for v in l]
    scale=2**84
    floors=[math.isqrt(int(x)*scale**2//D) for x in n]
    lower=sum(v*floors[i] for v,i in zip(l,ids))/scale
    pair_upper=F(max(floors[i]+floors[j]+2 for i,j in P),2*scale)
    if lower>1 or -primal.fun>1+5e-13:
        check_witness(rows,t,l,ids)
    if lower>pair_upper:
        comparison[kind,"strictly beats every CHSH pair, exact"]+=1
        exc=lower-pair_upper
        if best_excess is None or exc>best_excess:
            best_excess=exc
            best_record=(kind,str(t),rows,[(tuple(R[i]),str(v)) for i,v in zip(ids,l)],
                         lower,pair_upper)
    v=pair_certificate(n,b,k,2**46)
    if v is not None:
        plus,minus=P[k]
        i,j=pairs[k]
        x,y=rows[i]
        xx,yy=rows[j]
        tight=t*t*x*xx+y*yy==0
        # The exact upper bound is (sqrt(n+) + sqrt(n-))/(2 sqrt(D)).
        # Check strictness without relying on the numerical pair choice.
        rem=4*D-n[plus]-n[minus]
        assert rem>=0 and (rem**2==4*n[plus]*n[minus] if tight else rem**2>4*n[plus]*n[minus])
        counts[kind,"CHSH exactly optimal; "+("equal to 1" if tight else "strictly below 1")]+=1
        if kind=="small rational example":
            for bits in range(2,27):
                vv=pair_certificate(n,b,k,2**bits)
                if vv is not None:
                    one_example=(rows,t,pairs[k],F(n[plus],D),F(n[minus],D),2**bits,vv)
                    break
    elif subunit_certificate(n,D,b):
        counts[kind,"strictly subunit certified; optimum not identified"]+=1
    else:
        counts[kind,"not certified"]+=1

test([circle(F(x)) for x in (F(0),F(2,3),F(1,3),F(-2,5),F(3,5))],
     F(3,4),"small rational example")
for t in map(F,["1","19/20","3/4","5/12","1/4","1/8","1/32","1/128","1/1024"]):
    t0=float(t)
    for j in range(60):
        a,c,f=rng.uniform(-np.pi/2,np.pi/2,3)
        if j%2:
            a,c=np.arctan(t0**rng.uniform(0,2,2)*np.tan([a,c]))
        partner=lambda x: math.atan2(t0*t0*math.cos(x),-math.sin(x))
        ang=np.array([a,partner(a),c,partner(c),f])
        pert=ang+rng.normal(size=5)*10**rng.uniform(-4,-.3)
        test([ratangle(x) for x in pert],t,"perturbed")
        free=rng.uniform(-np.pi/2,np.pi/2,5)
        if j%2:
            free=np.arctan(t0**rng.uniform(0,2,5)*np.tan(free))
        test([ratangle(x) for x in free],t,"unrestricted")
print("exact classification",dict(counts))
print("non-CHSH improvements",dict(comparison))
print("small exact example: rows, tilt, pair (0-based), squared +/- ray norms, conditional denominator and counts",one_example)
if best_record:
    print("largest certified improvement over CHSH, NOT necessarily over 1:",
          best_excess,"approx",float(best_excess),"record",best_record)
```
