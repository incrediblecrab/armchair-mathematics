```python
import os
for k in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[k] = "1"

import ast
import itertools as it
import math
from collections import Counter
from fractions import Fraction as F
from importlib.util import find_spec
from pathlib import Path
import numpy as np
import sympy as sp
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

work = Path("six_alice_ka_pt70k")
z = np.load(work/"samples.npz")
R,S,G,D,stats = [z[k] for k in ("R","S","G","D","stats")]
A = abs(S @ R.T)
Ac = csc_matrix(A.astype(float))
idx = {tuple(h):i for i,h in enumerate(R)}
E = np.eye(6,dtype=int)
pairs = [(idx[tuple(E[i]+E[j])],idx[tuple(E[i]-E[j])])
         for i,j in it.combinations(range(6),2)]
print("SDP packages:", {p:find_spec(p) is not None
                         for p in ("cvxpy","clarabel","scs","cvxopt")})

def solve(b,mat):
    res = linprog(-b,A_ub=mat,b_ub=np.ones(mat.shape[0]),method="highs-ds")
    if not res.success:
        raise RuntimeError(res.message)
    return res

def exact_matrix(cols):
    J = [i for i,w in cols]
    den = math.lcm(*(w.denominator for i,w in cols))
    weights = np.array([int(w*den) for i,w in cols],dtype=object)
    scores = A[:,J].astype(object) @ weights
    assert min(weights)>0 and max(scores)==den
    return J,den,weights,scores

def full_rank_mod(a, p=1009):
    a = a.copy().astype(np.int64)%p
    r = 0
    for j in range(a.shape[1]):
        piv = np.flatnonzero(a[r:,j])
        if not len(piv):
            return False
        i = r+int(piv[0])
        a[[r,i]] = a[[i,r]]
        a[r] = a[r]*pow(int(a[r,j]),-1,p)%p
        a[r+1:] = (a[r+1:] - a[r+1:,j:j+1]*a[r])%p
        r += 1
    return True

retained = []
for line in (work/"vertices.txt").read_text().splitlines():
    cols,rec = ast.literal_eval(line)
    cols = [(i,F(n,d)) for i,n,d in cols]
    J,den,weights,scores = exact_matrix(cols)
    tight = A[np.ix_(np.flatnonzero(scores==den),J)]
    assert full_rank_mod(tight) or sp.Matrix(tight).rank()==len(J)
    retained.append((cols,rec))
print("exact normalized LP vertices:",len(retained),flush=True)

# Compare a feasible rational vertex with ALL pair scores using integer
# square roots. The upper endpoint for each b_h is strict.
T = 1<<80
def bfloor(g,d):
    l = math.lcm(*map(int,g[:,3]))
    X = np.array([[int(a)*int(j)*(l//int(row[3])) for a,j in zip(row,d)]
                  for row in g],dtype=object)
    n = ((R@X)**2).sum(axis=1)
    den = l*l*int(d@d)
    return [math.isqrt(int(x)*T*T//den) for x in n]

gaps = []
for k in np.flatnonzero(stats[:,2]-stats[:,1]>1e-8):
    g,d = G[k],D[k]
    b = np.linalg.norm((R@(g[:,:3]/g[:,3:]))*d,axis=1)/np.linalg.norm(d)
    res = solve(b,Ac)
    J = np.flatnonzero(res.x>1e-8)
    cols = [(int(i),F(float(res.x[i])).limit_denominator(10**6)) for i in J]
    J,den,w,scores = exact_matrix(cols)
    f = bfloor(g,d)
    vlow = F(sum(int(a)*f[i] for i,a in zip(J,w)),den*T)
    cup = F(max(f[i]+f[j]+2 for i,j in pairs),2*T)
    assert vlow>cup
    gaps.append((vlow-cup,int(k)))
print("exact strict L>C by family:",dict(Counter(k%5 for _,k in gaps)),
      "smallest certified advantage >",int(min(gaps)[0]*10**12),"/10^12",
      "largest >",int(max(gaps)[0]*10**12),"/10^12",flush=True)

# Solve the unperturbed icosahedral starting point with its full symmetry.
# U consists of normalized cyclic shifts of (0,1,+/-phi), minus first.
# Its Gram matrix is I+B/sqrt(5).
phi = (1+math.sqrt(5))/2
U = np.array([np.roll([0.,1.,t*phi],j) for j in range(3) for t in (-1,1)])
U /= np.linalg.norm(U,axis=1,keepdims=True)
B = np.rint((U@U.T-np.eye(6))*math.sqrt(5)).astype(int)
I = np.eye(6,dtype=int)
Bexact = []
for j,t in it.product(range(3),(-1,1)):
    Bexact.append(list(np.roll(np.array([0,1,t*(1+sp.sqrt(5))/2],dtype=object),j)))
UU = sp.Matrix(Bexact)
assert (UU*UU.T/(1+((1+sp.sqrt(5))/2)**2)
        -sp.eye(6)-sp.Matrix(B)/sp.sqrt(5)).applyfunc(sp.simplify)==sp.zeros(6)
group = []
for p in it.permutations(range(6)):
    p = list(p)
    Bp = B[np.ix_(p,p)]
    a = B[0]*Bp[0]
    a[0]=1
    if np.array_equal(a[:,None]*Bp*a,B):
        group.append((p,a))
assert len(group)==60

def orbits(X):
    lookup = {tuple(x):i for i,x in enumerate(X)}
    seen = set()
    out = []
    for i,x in enumerate(X):
        if i in seen:
            continue
        orb=set()
        for p,a in group:
            y=x[p]*a
            y=y*np.sign(y[np.flatnonzero(y)[0]])
            orb.add(lookup[tuple(y)])
        assert not (seen & orb)
        seen.update(orb)
        out.append(sorted(orb))
    return out

so,ro = orbits(S),orbits(R)
si=[v[0] for v in so]
J=[v[0] for v in ro]
K=sp.Matrix([[sp.Rational(int(A[i,v].sum()),len(v)) for v in ro] for i in si])
for ii,ss in enumerate(so):
    for jj,v in enumerate(ro):
        assert np.all(A[np.ix_(ss,v)].sum(axis=1)==int(K[ii,jj]*len(v)))
types=[(int(R[j]@R[j]),int(R[j]@B@R[j])) for j in J]
b=[sp.sqrt((sp.Integer(a)+q/sp.sqrt(5))/3) for a,q in types]
bf=np.array([float(x) for x in b])
res=solve(bf,np.array(K,float))
pr=[j for j,x in enumerate(res.x) if x>1e-8]
lam=sp.Matrix([sp.Rational(F(float(res.x[j])).limit_denominator(10**6)) for j in pr])
assert all(0<=x<=1 for x in K[:,pr]*lam)
L=sum(w*b[j] for j,w in zip(pr,lam))
C=sp.sqrt((1+2/sp.sqrt(5))/3)
print("ico sign/ray orbits:",len(so),len(ro),"sign sizes:",list(map(len,so)))
print("primal orbits: (representative, orbit size, total weight, b^2):",
      [(R[J[j]].tolist(),len(ro[j]),str(w),str(sp.expand(b[j]**2))) for j,w in zip(pr,lam)])
print("ico feasible projected value:",L,"approx",float(L),"CHSH:",C,flush=True)

y=-res.ineqlin.marginals
active_rows=np.flatnonzero(y>1e-8).tolist()
candidate_cols=pr+[j for j in range(len(ro)) if j not in pr and abs(res.lower.marginals[j])<1e-8]
chosen=[]
for j in candidate_cols:
    trial=chosen+[j]
    if K.extract(active_rows,trial).rank()==len(trial):
        chosen=trial
    if len(chosen)==len(active_rows):
        break
assert len(chosen)==len(active_rows)
V=K.extract(active_rows,chosen).T.inv()
yy=V*sp.Matrix([b[j] for j in chosen])

# Exact dyadic enclosures for b_j; symbolic equality only for binding
# constraints whose interval contains zero.
P=1<<100
def sqrt_interval(a):
    t=math.isqrt(a.numerator*P*P//a.denominator)
    return F(t,P),F(t+1,P)
r0,r1=sqrt_interval(F(5))
bounds=[]
for a,q in types:
    v0,v1=sorted((F(q)/r0,F(q)/r1))
    bounds.append((sqrt_interval((a+v0)/3)[0],sqrt_interval((a+v1)/3)[1]))

def cert_nonneg(coeff):
    c=Counter()
    for j,w in coeff:
        c[j]+=F(w)
    lo=sum(w*bounds[j][int(w<0)] for j,w in c.items())
    if lo>0:
        return "positive"
    expr=sum(sp.Rational(w)*b[j] for j,w in c.items() if w)
    return "zero" if sp.simplify(expr)==0 else "unresolved"

checks=[]
for i in range(len(active_rows)):
    checks.append(cert_nonneg(zip(chosen,V[i,:])))
for j in range(len(ro)):
    coef=K.extract(active_rows,[j]).T*V
    checks.append(cert_nonneg(list(zip(chosen,coef))+[(j,-1)]))
checks.append(cert_nonneg(list(zip(pr,lam))+list(zip(chosen,-sp.ones(1,len(active_rows))*V))))
checks.append(cert_nonneg(list(zip(pr,-lam))+list(zip(chosen,sp.ones(1,len(active_rows))*V))))
print("exact dual: (sign representative, mass uniform over orbit):",
      [(S[si[i]].tolist(),str(sp.simplify(w))) for i,w in zip(active_rows,yy)])
print("ico primal-dual checks:",Counter(checks))
Cupper=sqrt_interval((1+F(2)/r0)/3)[1]
Llower=sum(F(w)*bounds[j][0] for j,w in zip(pr,lam))
assert Llower>Cupper
print("exact ico projected advantage >",int((Llower-Cupper)*10**12),"/10^12")
```
