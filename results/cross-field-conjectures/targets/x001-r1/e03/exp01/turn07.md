```python
import itertools as it
import math
import random
import time
from collections import Counter
from fractions import Fraction as F

import numpy as np

# Test nearly coincident CHSH pairs, including tilts and perturbations too
# small for double precision. Use integer simplex pivots and outward-rounded
# integer square roots. No floating-point LP decisions or classifications.
S = np.array([(1,)+s for s in it.product((-1,1), repeat=4)], dtype=object)
rays = set()
for shape in [(0,0,0,1,1), (0,1,1,1,1), (1,1,1,1,2)]:
    for pat in set(it.permutations(shape)):
        for sg in it.product((-1,1), repeat=5):
            h = tuple(i*j for i,j in zip(pat,sg))
            if next(v for v in h if v)>0:
                rays.add(h)
rays = sorted(rays)
R = np.array(rays,dtype=object)
A = abs(S@R.T)
assert A.shape==(16,140)
L = abs(R).sum(axis=1)
assert min(A.sum(axis=0))>=16  # implies sum(lambda) <= 1

pairs = list(it.combinations(range(5),2))
P = [(rays.index(tuple(int(i==a)+sg*int(i==b) for i in range(5))))
     for a,b in pairs for sg in (1,-1)]
P = list(zip(P[::2],P[1::2]))
locked = [pairs.index((0,1)), pairs.index((2,3))]
eye = np.eye(16,dtype=int).astype(object)
startT = np.c_[A,eye,np.ones(16,dtype=int)]
K = 1<<640
J = K<<10
rng = random.Random(2611246047)
started = time.monotonic()
stats = Counter()
pivots = []
records = {}

def exact_lp(c):
    # Maximize c.lambda subject to A.lambda <= 1. Fraction-free tableau,
    # including the objective row. Read and independently verify both witnesses.
    T = np.vstack([startT,np.array([*map(lambda a:-int(a),c),*([0]*17)],dtype=object)])
    basis = list(range(140,156))
    seen = set()
    bland = False
    den = 1
    for step in range(3000):
        neg = [i for i in range(156) if T[-1,i]<0]
        if not neg:
            x = np.zeros(140,dtype=object)
            for i,j in enumerate(basis):
                if j<140:
                    x[j]=T[i,-1]
            y = T[-1,140:156]
            obj = T[-1,-1]
            assert min(x)>=0 and max(A@x)<=den
            assert min(y)>=0 and min(y@A-den*c)>=0
            assert c@x==obj==sum(y)
            pivots.append(step)
            return F(obj,den),x,den
        key = tuple(sorted(basis))
        if key in seen:
            bland=True
        seen.add(key)
        j = neg[0] if bland else min(neg,key=lambda k:T[-1,k])
        rows = [i for i in range(16) if T[i,j]>0]
        assert rows
        i = rows[0]
        for k in rows[1:]:
            a,b = T[k,-1]*T[i,j],T[i,-1]*T[k,j]
            if a<b or (a==b and basis[k]<basis[i]):
                i=k
        newden = T[i,j]
        row = T[i].copy()
        T = (newden*T - T[:,j,None]*row)//den
        T[i]=row
        basis[i]=j
        den=newden
    raise ArithmeticError("exact simplex pivot budget")

def floor_root(q):
    return math.isqrt(q.numerator//q.denominator)

def coordinates(t,m):
    # Exact unit rows are (1,m_i)/sqrt(1+m_i^2). Approximate each
    # component of W u_i toward zero, with coordinate error at most 1/J.
    out=[]
    for s in m:
        d=(1+t*t)*(1+s*s)
        out.append((floor_root(J*J/d),
                    (1 if s>=0 else -1)*floor_root(J*J*(t*s)**2/d)))
    return np.array(out,dtype=object)

def bounds(t,m):
    U=coordinates(t,m)
    X,Y=(R@U).T
    r=np.array([math.isqrt(x*x+y*y) for x,y in zip(X,Y)],dtype=object)
    lo=np.maximum(0,(r-2*L)//(J//K))
    hi=(r+1+2*L+(J//K)-1)//(J//K)
    assert max(hi-lo)<=3
    return U,lo,hi

def rational_unit(x,y):
    if not x and not y:
        return F(1),F(0)
    sg=1 if x>=0 else -1
    x,y=sg*x,sg*y
    k=F(y*J,math.isqrt((x*x+y*y)*J*J)+x*J)
    return sg*(1-k*k)/(1+k*k),sg*2*k/(1+k*k)

def witness(t,m,C,x,den):
    ix=np.flatnonzero(x)
    w=np.array([F(x[i],den) for i in ix],dtype=object)
    M=R[ix].T*w
    U=np.array([rational_unit(s.denominator,s.numerator) for s in m],dtype=object)
    V=np.array([rational_unit(*row) for row in R[ix]@C],dtype=object)
    assert all(a*a+b*b==1 for a,b in it.chain(U,V))
    H=U.T@M@V
    hs=sum(a*a for a in H.flat)
    beta=max(abs(S@M).sum(axis=1))
    if hs>beta*beta:
        print("EXACT COUNTEREXAMPLE",flush=True)
        print("columns (h,weight)",[(rays[i],str(v)) for i,v in zip(ix,w)])
        print("Alice",U.tolist(),"Bob",V.tolist(),"H",H.tolist(),
              "squared Frobenius",hs,"classical",beta,flush=True)
        raise SystemExit
    print("Projected violation proved but rational lift needs more precision:",
          "t",t,"slopes",m,"weights",[(rays[i],str(v)) for i,v in zip(ix,w)],flush=True)
    raise ArithmeticError("rational witness unresolved")

def test(t,m,kind):
    C,lo,hi=bounds(t,m)
    if kind=="paired":
        assert m[0]*m[1]==m[2]*m[3]==-t*t
        # A certificate with slack for every non-forced ray. In the auxiliary
        # LP, reserve delta=128/K uniform mass. Prescribe dyadic pair moments
        # ghat nearest to g/(1-delta), where g=(Wu_i).(Wu_j) is enclosed by
        # the integer coordinates. The final distribution is (1-delta)q +
        # delta/16 + sum_e (g_e-(1-delta)ghat_e)*chi_e/16 on each sign.
        # Each moment error is < 2/K (coordinate dot error < 5/J).
        # Thus this correction preserves nonnegativity, and can decrease a ray
        # expectation by at most 6*(128+4)/K < 800/K relative to q.
        costs=hi+800
        for ei in locked:
            a,b=pairs[ei]
            gnum=C[a]@C[b]
            gh=round(F(K*K*gnum,J*J*(K-128)))
            assert abs(F(gnum,J*J) - F((K-128)*gh,K*K)) + F(5,J) < F(2,K)
            plus,minus=P[ei]
            costs[plus],costs[minus]=K+gh,K-gh
        value,_,_=exact_lp(costs)
        assert value>=K
        if value==K:
            stats[kind,"exact optimum 1"]+=1
            return
    value,x,den=exact_lp(hi)
    upper=value/K
    lower=F(lo@x,den*K)
    if lower>1:
        witness(t,m,C,x,den)
    if upper<1:
        assert kind!="paired"
        stats[kind,"strictly below 1"]+=1
        # Dyadic order of the certified deficit. Save the case closest to
        # equality for which the full interval fits between two powers of two.
        g0,g1=1-upper,1-lower
        e=g0.denominator.bit_length()-g0.numerator.bit_length()
        while F(1,2**e)>g0:
            e+=1
        if e>=1 and g1<=F(1,2**(e-1)) and (kind not in records or e>records[kind][0]):
            records[kind]=(e,t,m)
    elif upper==1:
        stats[kind,"upper bound exactly 1"]+=1
    else:
        stats[kind,"interval straddles 1"]+=1
        if stats[kind,"interval straddles 1"]==1:
            print("first unresolved",kind,"tilt",t,"slopes",list(map(str,m)),flush=True)

def signed():
    return rng.choice((-1,1))*F(rng.randint(1,11),rng.randint(1,11))

for t in [F(3,4),F(1,8),F(1,1<<12),F(1,1<<32),F(1,1<<64),1-F(1,1<<32)]:
    for j in range(18):
        if time.monotonic()-started>230:
            break
        d=F(1,1<<[8,24,48][j%3])
        m0=signed()*t**rng.choice((-1,0,1,2,3))
        m1=-t*t/m0
        # Two nearly identical pairs; or two pairs at different angular scales.
        m2=(rng.choice((m0,m1))*(1+d) if j%3!=1
            else signed()*t**rng.choice((-1,0,1,2,3)))
        if m2 in (m0,m1):
            m2*=1+d
        m3=-t*t/m2
        m4=rng.choice((m0,m1,m2,m3))*(1-d) if j%2 else signed()*t**rng.choice((0,1,2))
        if m4 in (m0,m1,m2,m3):
            m4+=d*d
        m=[m0,m1,m2,m3,m4]
        test(t,m,"paired")
        test(t,[s*(1+d*F(k,7)) for s,k in zip(m,(1,3,-2,-4,5))],"perturbed")
        test(t,[signed()*t**rng.choice((-1,0,1,2,3)) for _ in range(5)],"unrestricted")
    print("finished tilt",t,"cumulative exact classifications",dict(stats),flush=True)
    if time.monotonic()-started>230:
        break
for kind,(e,t,m) in records.items():
    print(kind,"example with 2^(-%d) <= 1 - full optimum <= 2^(-%d)"%(e,e-1),
          "tilt",t,"slopes",list(map(str,m)))
print("verified integer LPs",len(pivots),"maximum pivots",max(pivots),flush=True)
```
