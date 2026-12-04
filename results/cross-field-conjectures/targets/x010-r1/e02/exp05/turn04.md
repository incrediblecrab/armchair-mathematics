```python
import itertools as it
import numpy as np
import sympy as s
from scipy.optimize import linprog

Q=s.Rational
k=s.symbols('k')
a,b=Q(4,3),Q(17,6)
H=4*k**3-11*k**2-k-4
mu=3*(k-5)*(k+1)/H
var=9*(k-5)*(k-2)*(2*k-1)*(5*k-1)/(2*H**2)
gap=s.factor((mu-a)*(b-mu)-var)
T=[-(k-2)*(16*k**2-125*k+261)/(2*(16*k**3-53*k**2+32*k+29)),
   (k-2)*(544*k**2+43*k-198)/(2*(68*k**3-205*k**2+55*k+22))]
X=s.Matrix([(-3+2*a,-3+a),(-3+2*b,-3+b),(-3+k*a,-3+2*k*a),
            (-3+k*b,-3+2*k*b),(0,-Q(3,2)),(-Q(3,2),0),(0,3)])
conds=[mu-a,b-mu,var,gap]
fun=s.lambdify(k,conds+T,'numpy')
xf=s.lambdify(k,X,'numpy')
def discovery(q):
    xy=np.array(xf(float(q)),dtype=float)
    take=list(range(5))+[i for i,w in [(5,Q(3,2)),(6,3)] if q*a<=w<=q*b]
    take=[i for pos,i in enumerate(take) if not any(np.allclose(xy[i],xy[j]) for j in take[:pos])]
    def solve(ids,sign):
        edges=list(it.combinations(ids,2))
        n=len(ids)
        M=np.zeros((15,n+len(edges)))
        M[0,:n]=1
        for c,i in enumerate(ids): M[1+2*i:3+2*i,c]=-xy[i]*[1,3]
        for c,(i,j) in enumerate(edges,n):
            M[1+2*i:3+2*i,c]=xy[i]-xy[j]
            M[1+2*j:3+2*j,c]=xy[j]-xy[i]
        res=linprog(np.r_[sign*xy[ids,0]**2,np.zeros(len(edges))],
                    A_eq=M,b_eq=np.eye(15)[0],method='highs-ds')
        if not res.success: return None
        keep=[i for i,p in zip(ids,res.x[:n]) if p>1e-8]
        if len(keep)<n: return solve(keep,sign)
        return (sign*res.fun,(tuple(ids),tuple(e for e,j in zip(edges,res.x[n:]) if j>1e-9)))
    return [solve(take,sg) for sg in (1,-1)]

samples={}
bad=[]
for j in range(251,1000):
    q=Q(j,500)
    c=fun(float(q))
    if min(c[:4])<=0: continue
    ans=discovery(q)
    if not all(ans):
        bad.append((q,'infeasible'))
        continue
    if ans[0][0]>min(c[4:])+1e-8 or ans[1][0]<max(c[4:])-1e-8:
        bad.append((q, [round(i[0],8) for i in ans],c[4:]))
    for val,key in ans: samples.setdefault(key,q)
print("reduced-dictionary sample failures",len(bad),bad[:3],bad[-3:])
print("candidate graph count",len(samples),flush=True)

# Exact rational-function solutions of (2.1), not rounded LP vertices.
def cert(key,q):
    I,E=key
    n=len(I); cols=n+len(E)
    M=s.zeros(2*n+1,cols)
    for h,i in enumerate(I):
        M[0,h]=1
        M[1+2*h,h]=-X[i,0]
        M[2+2*h,h]=-3*X[i,1]
    for c,(i,j) in enumerate(E,n):
        for d in (0,1):
            M[1+2*I.index(i)+d,c]=X[i,d]-X[j,d]
            M[1+2*I.index(j)+d,c]=-M[1+2*I.index(i)+d,c]
    rhs=s.eye(2*n+1)[:,0]
    rows=list(M.subs(k,q).T.rref()[1])
    if len(rows)!=cols: return
    mat,r=M[rows,:].to_DM().unify(rhs[rows,:].to_DM())
    yn,yd=mat.solve_den(r)
    y=(yn.to_Matrix()/yn.domain.to_sympy(yd)).applyfunc(s.factor)
    if any(s.cancel(v)!=0 for v in M*y-rhs): return
    membership=[]
    for i,w in [(5,Q(3,2)),(6,3)]:
        if i in I: membership += [w-k*a,k*b-w]
    A=s.factor(sum(y[h]*X[i,0]**2 for h,i in enumerate(I)))
    return list(y)+membership,A

# Partition parameter space at every algebraic root on which membership,
# feasibility, or comparison can change. Signs on open cells are rational.
factors={}
def encode(f):
    n,d=s.fraction(s.factor(f))
    if n==0: return (0,())
    const=1; ids=[]
    for part in (n,d):
        v,fl=s.factor_list(part,k)
        const*=s.sign(v)
        for p,e in fl:
            p=s.Poly(p,k)
            if p.LC()<0:
                const*=(-1)**e
                p=-p
            pp=p.monic()
            if pp not in factors: factors[pp]=len(factors)
            if e%2: ids.append(factors[pp])
    return int(const),tuple(ids)
dom=list(map(encode,conds))
candidates=[]
for key,q in samples.items():
    out=cert(key,q)
    if out is None: continue
    y,A=out
    feas=list(map(encode,y))
    le=[encode(v-A) for v in T]
    ge=[encode(A-v) for v in T]
    candidates.append((key,A,feas,le,ge))
polys=list(factors)
ints=s.polys.polytools.intervals(polys,eps=Q(1,10**9),inf=Q(1,2),sup=Q(2))
intervals=[(Q(1,2),Q(1,2))]+[p for p,idx in ints if p[0]>Q(1,2) and p[1]<2]+[(Q(2),Q(2))]
print("exact candidates",len(candidates),"algebraic cuts",len(intervals)-2,flush=True)
regimes=[]; failures=[]
for left,right in zip(intervals,intervals[1:]):
    q=(left[1]+right[0])/2
    assert left[1]<q<right[0]
    signs=[int(s.sign(p.eval(q))) for p in polys]
    def holds(c):
        sg,ids=c
        for i in ids: sg*=signs[i]
        return sg>=0
    if not all(map(holds,dom)): continue
    active=[(i,le,ge) for i,(_,_,f,le,ge) in enumerate(candidates) if all(map(holds,f))]
    low=[i for i,l,h in active if all(map(holds,l))]
    high=[i for i,l,h in active if all(map(holds,h))]
    if not low or not high:
        failures.append((q,low,high))
        continue
    # Prefer vertex-only graphs and keep an already valid choice.
    old=regimes[-1][2:] if regimes and regimes[-1][1]==left else (-1,-1)
    pick=lambda A,j: old[j] if old[j] in A else min(A,key=lambda i:(max(candidates[i][0][0]),len(candidates[i][0][1])))
    i,j=pick(low,0),pick(high,1)
    if old==(i,j): regimes[-1]=(regimes[-1][0],right,i,j)
    else: regimes.append((left,right,i,j))
print("failed exact cells",len(failures),failures[:5])
for l,r,i,j in regimes:
    print("cells",float(l[0]),float(r[1]),"witnesses",i,j)
used=sorted({n for *_,i,j in regimes for n in (i,j)})
for i in used:
    key,A,*_=candidates[i]
    print("graph",i,key,"A =",A)
print("gap boundaries",s.factor(gap),s.Poly(s.fraction(gap)[0],k).intervals(eps=Q(1,10000000)))
```
