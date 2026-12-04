```python
from itertools import product
from math import comb, floor, ceil
from collections import Counter
import time
import numpy as np
import sympy as sp
from scipy.optimize import linprog

# Strengthen the five surviving S5 profiles using the first binary digit
# of the five-face parity moment. This digit is a quadratic on F_2^10.
# Test its weight both before and after adding a known quadratic phase.
def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0
def K(n,k,h):
    return sum((-1)**i*C(h,i)*C(n-h,k-i) for i in range(k+1))

D=(1,3,5,7)
T=sp.Matrix([[K(16,j,d) for d in D] for j in range(9)])
L=T*sp.Matrix([[1,0,0,0]]).col_join(T[:3,:]).inv()
f=np.array(list(product((-1,1),repeat=6)),dtype=np.int64)
mass=np.array([C(11,j) for j in range(6)],dtype=np.int64)
sz=np.array([C(16,j) for j in range(8)],dtype=np.int64)
Zraw=[f@np.array([K(5,h,s) for h in range(6)]) for s in range(6)]
Z=[z//np.gcd.reduce(z) for z in Zraw]
assert np.array_equal(Zraw[5],2*Z[5])

eq=[]
def moments(v,last,d,p):
    for s in range(last,6):
        dd=d+7-s
        if dd>=11: continue
        z=v*Z[s]
        g=np.gcd.reduce(z)
        if not g: continue
        z//=g
        pp=(p+1+s)%2
        for k in range(dd+1,12):
            if k%2!=pp: continue
            u=np.array([K(11,k,j) for j in range(6)])
            eq.append((u//np.gcd.reduce(u))[:,None]*z)
        moments(z,s,dd,pp)
moments(np.ones(64,dtype=np.int64),0,0,0)
nm=len(eq)
pos=np.zeros((8,6,64),dtype=np.int64)
neg=pos.copy()
for j,h in product(range(6),range(6)):
    a=j+h
    if a==8: continue
    r=min(a,16-a)
    p=(f[:,h]==(1 if a<8 else -1))
    pos[r,j]+=C(5,h)*p
    neg[r,j]+=C(5,h)*~p
E=np.array(eq+list(pos)).reshape(-1,384)
cuts=[]; spec=[]
for a,F in enumerate((pos,neg)):
    for h in range(8):
        for d in range(2,12):
            row=F[h]//d
            if row.any() and np.any(d*row!=F[h]):
                cuts.append(row.ravel()); spec.append((a,h,d))
U=np.array(cuts)

# Each antipodal pair of outside assignments contains exactly one point
# of even weight. The even-weight space is a 10-dimensional linear chart.
# Z[5](y) is an integer real polynomial of degree <=2: its integral
# multilinear coefficients follow by finite differences. It is even under
# complement, so its value is unchanged by choosing the even representative.
# On that chart both Z[5] mod 2 and its sum with binom(|y|,2) are quadratics.
# A quadratic on 10 bits has Walsh sum zero or signed 2^(10-r), 0<=r<=5.
weights=np.array(sorted({512}|{512+sg*(1<<(9-r)) for sg in (-1,1) for r in range(6)}))
ye=np.array([j if j%2==0 else 11-j for j in range(6)])
chirp=np.array([C(int(j),2)%2 for j in ye])
phases=[np.broadcast_to(Z[5]%2,(6,64)).copy(),(Z[5]+chirp[:,None])%2]
# Even characters give linear functionals on the same chart. Each Walsh
# coefficient of either quadratic phase is divisible by 32.
integer_forms=[]; names=[]
for a,F in enumerate(phases):
    for k in (2,4,6,8,10):
        row=(1-2*F)*np.array([K(11,k,j) for j in range(6)])[:,None]
        integer_forms.append((row.ravel(),32)); names.append(("phase",a,k))
# 64 times the sum over outside d-sets of Fourier coefficients with fixed
# inside intersection I is integral. Antipodal pairing gives denominator 512.
for s in reversed(range(6)):
    for d in range(8-s):
        if (d+s)%2==0: continue
        row=np.array([K(11,d,j) for j in range(6)])[:,None]*Zraw[s]
        integer_forms.append((row.ravel(),512)); names.append(("Walsh",s,d))
G=np.array([a for a,d in integer_forms])
GD=np.array([d for a,d in integer_forms])
P=np.array(phases).reshape(2,384)
norm=np.repeat(np.eye(6),64,axis=1)
start=time.monotonic()

def case(n2,corner,seconds):
    deadline=time.monotonic()+seconds
    S=L*sp.Matrix([sp.Rational(85,32),-1,14,2*n2-120])
    Ns=[(C(16,j)+S[j])/2 for j in range(8)]
    assert all(t.is_Integer for t in Ns)
    N=np.array(list(map(int,Ns)))
    cap=np.stack((N,sz-N))
    tar=np.r_[np.zeros(nm,dtype=np.int64),N]
    lim=np.array([cap[a,h]//d for a,h,d in spec])
    mask=np.all(pos<=cap[0,:,None,None],axis=0)&np.all(neg<=cap[1,:,None,None],axis=0)
    if not mask[0,corner]: return "corner violates layer capacity",{}
    mask[0]=False; mask[0,corner]=True
    for a,F in enumerate((pos,neg)):
        mask[1:] &= np.all(F[:,1:]<=cap[a,:,None,None]-F[:,0,corner,None,None],axis=0)
    if not np.all(mask.any(axis=1)): return "empty mandatory layer",{}
    ix=np.flatnonzero(mask.ravel())
    groups=ix//64
    ni=len(ix)
    ids=[np.flatnonzero(groups==j) for j in range(6)]
    M=np.vstack((E,-E,U))[:,ix]
    rhs=np.r_[tar,-tar,lim]
    PI=P[:,ix]; GI=G[:,ix]
    hist=np.eye(ni,dtype=np.int64)
    stats=Counter()
    witness=None

    def certify(A,b,scale,marg):
        y=np.maximum(0,-marg)/scale
        sel=np.flatnonzero(y>0)
        if not len(sel): return False
        y=y[sel]/y[sel].max()
        for mag in (10**5,10**8,10**11,10**14):
            z=np.rint(y*mag).astype(np.int64)
            # Fast int64 only when the entire verification provably fits.
            maxentry=max(int(abs(A[sel]).max()),int(abs(b[sel]).max()))
            safe=1024*maxentry*sum(map(int,z)) < 2**61
            if not safe: z=z.astype(object)
            w=z@A[sel]
            lo=sum(int(mass[j])*int(w[I].min()) for j,I in enumerate(ids))
            if lo>int(z@b[sel]): return True
        return False

    def dfs(extra,brhs):
        nonlocal witness
        if time.monotonic()>deadline: return "budget"
        stats["nodes"]+=1
        A=np.vstack([M]+extra) if extra else M
        b=np.r_[rhs,brhs].astype(np.int64) if extra else rhs
        scale=np.maximum(1,abs(A).max(axis=1))
        # One shared violation slack. Every claimed infeasible leaf must pass
        # exact integer verification independent of the optimizer's status.
        r=linprog(np.r_[np.zeros(ni),1.],
            A_ub=np.column_stack((A/scale[:,None],-np.ones(len(A)))),b_ub=b/scale,
            A_eq=np.column_stack((norm[:,ix],np.zeros(6))),b_eq=mass,
            bounds=(0,None),method="highs")
        if not r.success: return "LP inconclusive"
        if r.fun>1e-7:
            if certify(A,b,scale,r.ineqlin.marginals):
                stats["certified leaves"]+=1
                return "excluded"
            return "uncertified leaf"
        x=r.x[:-1]
        cand=[]
        for i,v in enumerate(PI@x):
            if np.min(abs(weights-v))<1e-6: continue
            below=weights[weights<v]; above=weights[weights>v]
            if len(below) and len(above):
                l,h=int(below[-1]),int(above[0])
                cand.append((min(v-l,h-v),PI[i],l,h,"quadratic weight"))
        for i,v in enumerate((GI@x)/GD):
            t=abs(v-round(v))
            if t>1e-6:
                den=int(GD[i])
                cand.append((t*(1.4 if names[i][0]=="Walsh" else 0.6),
                             GI[i],den*floor(v),den*ceil(v),names[i][0]))
        for i,v in enumerate(x):
            t=abs(v-round(v))
            if t>1e-6:
                cand.append((t*(2 if groups[i]<=1 else 0.8),hist[i],
                             floor(v),ceil(v),"histogram"))
        if not cand:
            xx=np.rint(x).astype(np.int64)
            valid=(np.all(xx>=0) and np.all(A@xx<=b) and
                   all(xx[I].sum()==mass[j] for j,I in enumerate(ids)) and
                   np.all((GI@xx)%GD==0) and np.all(np.isin(PI@xx,weights)))
            if not valid: return "rounding inconclusive"
            witness=[(int(ix[i]//64),int(ix[i]%64),int(xx[i])) for i in np.flatnonzero(xx)]
            return "integer relaxation witness"
        _,v,l,h,kind=max(cand,key=lambda q:q[0])
        stats["split "+kind]+=1
        for row,t in ((v,l),(-v,-h)):
            status=dfs(extra+[row],brhs+[t])
            if status!="excluded": return status
        return "excluded"

    out=dfs([],[])
    if witness is not None:
        print("integer histogram (outside weight, table, multiplicity)",witness,flush=True)
    return out,dict(stats)

print("quadratic half-cube weights",weights.tolist(),flush=True)
for n2,corner in [(116,30),(117,30),(118,30),(119,30),(120,30),(120,31)]:
    status,counts=case(n2,corner,36)
    print("S5 profile (85,0,15,%d), corner %d:"%(n2,corner),status,counts,
          "elapsed",round(time.monotonic()-start,1),flush=True)
```
