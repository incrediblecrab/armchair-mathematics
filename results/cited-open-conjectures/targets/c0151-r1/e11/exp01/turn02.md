```python
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement
from functools import reduce
from math import gcd,lcm,prod
import numpy as np
import sympy as sp
from scipy.optimize import linprog

rows={}
def add(a,b,label):
    v=[F(x) for x in (*a,b)]
    d=lcm(*(x.denominator for x in v))
    z=[int(x*d) for x in v]
    g=reduce(gcd,map(abs,z))
    if g: rows.setdefault(tuple(x//g for x in z),label)

def trace(M,label):
    add([M[j+5]-M[j+4]-5*M[j+3]-3*M[j+2] for j in range(4)],
        9-(M[4]+2*M[3]+M[2])/16,label)

def mp(s):
    w=[F(4*i,sum(s)) for i in s]
    q=[1]+[(1-k)*sum(prod(c) for c in combinations(w,k)) for k in range(1,len(s)+1)]
    M=[F(len(s))]
    for k in range(1,9):
        M.append(-sum(q[j]*M[k-j] for j in range(1,min(k-1,len(s))+1))
                 -(k*q[k] if k<=len(s) else 0))
    trace(M,('multipartite',s))

def test(stage):
    K=list(rows)
    V=np.array([[float(F(z,max(map(abs,k)))) for z in k] for k in K])
    r=linprog(V[:,4],A_eq=np.vstack((V[:,:4].T,np.ones(len(K)))),
              b_eq=[0,0,0,0,1],bounds=(0,None),method='highs-ds')
    print(stage,len(K),'dual',r.fun,flush=True)
    if not r.success or r.fun>=-1e-10: return
    S=[K[i] for i in np.flatnonzero(r.x>1e-10)]
    N=sp.Matrix([k[:4] for k in S]).T.nullspace()
    assert len(N)==1
    v=N[0]*sp.ilcm(*(t.q for t in N[0]))
    if v[0]<0: v=-v
    total=v.T*sp.Matrix(S)
    assert min(v)>0 and list(total)[:4]==[0]*4 and total[4]<0
    for k,t in zip(S,v): print(rows[k],k,t)
    print("SUM",list(total))
    raise SystemExit

add([1,3,9,27],-F(1,32),"derivative")
for i in range(-32,48):
    x=F(i,16)
    add([(3-x)*x**j for j in range(4)], F(1,16)-(1/(1+x)**2 if x>=0 else 0),('point',str(x)))
for r in range(2,5):
    for s in combinations_with_replacement(range(1,11),r):
        if reduce(gcd,s)==1 and sum(s)<=22: mp(s)

# Four independent parts indexed by F_2^k. Between different parts put
# (i,u)~(j,v) iff u XOR v is in D. The normalized spectrum is 3b/t
# and -b/t three times for each Walsh eigenvalue b, t=2^k.
def dyadic(k,D,label):
    t=2**k
    b=[sum(1-2*((a&x).bit_count()%2) for x in D) for a in range(t)]
    M=[F((3**j+3*(-1)**j)*sum(x**j for x in b),t**j) for j in range(9)]
    trace(M,label)

for k in range(1,7):
    t=1<<k
    for s in range(max(1,t//2),t):
        for start in (0,t-s):
            dyadic(k,range(start,start+s),('XOR interval',k,start,s))
    test(('XOR intervals dimension',k))
    for seed in range(3):
        order=np.random.default_rng(seed).permutation(t).tolist()
        for s in range(max(1,t//2),t):
            D=sorted(order[:s])
            dyadic(k,D,('XOR explicit D',k,tuple(D)))
    test(('XOR general dimension',k))

# Deterministic dense pseudorandom relation: delete the orthogonality
# relation on projective points in F_q^3. Its symmetric matrix L has
# L^2=qI+J. Trace L determines the odd moments as well.
for q in (2,3,5,7,11,13,17,19,23,29,31,37,41,43):
    pts=[(1,i,j) for i in range(q) for j in range(q)]+[(0,1,i) for i in range(q)]+[(0,0,1)]
    t=len(pts)
    tau=sum(sum(x*x for x in v)%q==0 for v in pts)-(q+1)
    # J-L: top q^2; remaining eigenvalues are the negatives of those of L.
    def moment(j):
        return q**(2*j) + ((t-1)*q**(j//2) if j%2==0 else -tau*q**(j//2))
    trace([F((3**j+3*(-1)**j)*moment(j),t**j) for j in range(9)],('projective',q))
test('projective complements')

# Necessary limiting rows for independent thinning of any fixed complete
# multipartite blow-up. Only the second cycle moment has a variance term.
# Print separately: if needed these can be converted to finite examples.
for den in (8,16,32):
    for r in (2,3,4):
        for j in range(1,den):
            d=F(j,den)
            M=[((r-1)**i+(r-1)*(-1)**i)*(F(4,r)*d)**i for i in range(9)]
            M[2]+=16*F(r-1,r)*d*(1-d)
            trace(M,('balanced thinning limit',r,str(d)))
    test(('thinning limits',den))
K=list(rows)
V=np.array([[float(F(z,max(map(abs,k)))) for z in k] for k in K])
# Maximize minimum normalized slack.
a=linprog([0,0,0,0,-1],A_ub=np.column_stack((V[:,:4],np.ones(len(K)))),
          b_ub=V[:,4],bounds=[(None,None)]*5,method='highs')
print('center',a.x)
for i in np.argsort(a.ineqlin.residual)[:10]: print(rows[K[i]],a.ineqlin.residual[i])
```
