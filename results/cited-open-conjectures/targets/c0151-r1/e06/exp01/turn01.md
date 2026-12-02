```python
from fractions import Fraction as F
from itertools import combinations
import numpy as np
import sympy as S
from scipy.optimize import linprog

# y=3x. Parameterize every possible h as
# h(x)=(1+y)^2 [1/9 + (y-2) sum_j a_j y^j].
# The double root follows from nonnegativity at the interior contact.
def ev(y):
    u = (1+y)**2
    return [u/9] + [u*(y-2)*y**j for j in range(4)]

rows = []
def ge(label, v, target=0):
    rows.append((label, tuple([v[0]-target] + list(v[1:]))))

for i in range(-90,121):
    y = F(i,60)
    ge(('point',y), ev(y), int(y>=0))

def trace_row(m):
    # m[k] = tr((3A/n)^k)
    def b(k): return (m[k+2]+2*m[k+3]+m[k+4])/9
    return [b(0)/9]+[b(j+1)-2*b(j) for j in range(4)]

def trace_test(label,m):
    ge(label, [-a for a in trace_row(m)], -F(4,9))

def tri_m(a,b,c):
    n=a+b+c
    u,v=F(9*(a*b+b*c+c*a),n*n),F(54*a*b*c,n**3)
    m=[F(3),F(0),2*u]
    for k in range(3,9): m.append(u*m[k-2]+v*m[k-3])
    return m

for n in range(2,31):
    for c in range(n//3+1):
        for b in range(max(1,c),(n-c)//2+1):
            a=n-b-c
            if np.gcd.reduce([a,b,c])!=1: continue
            trace_test(('multipartite',a,b,c),tri_m(a,b,c))

def core(label,B,v):
    n=sum(v)
    Q=S.Matrix(B)*S.diag(*map(int,v))
    cs=Q.charpoly().all_coeffs()
    m=[S.Integer(len(v))]
    for k in range(1,9):
        m.append(-sum(cs[j]*m[k-j] for j in range(1,min(k,len(v)+1)))
                 -(k*cs[k] if k<=len(v) else 0))
    trace_test(label,[F(t)*F(3,n)**k for k,t in enumerate(m)])

def disjoint_core(label,pairs,v):
    core(label,[[int(not(set(a)&set(b))) for b in pairs] for a in pairs],v)

disjoint_core('eight-cell',[(0,1),(0,4),(1,2),(2,3),(2,5),(3,6),(4,5),(5,6)],
              [4,4,5,1,2,8,5,1])
pairs=list(combinations(range(7),2))
for weights in [(40,40,40),(60,48,36),(1,1,1)]:
    w=dict(zip([(0,1),(2,3),(4,5)],weights))
    disjoint_core(('KG',weights),pairs,[w.get(e,1) for e in pairs])
trace_test('K3xK10',[sum(mult*F(z,10)**k for z,mult in [(18,1),(1,18),(-9,2),(-2,9)]) for k in range(9)])

# Necessary trace tests from independently retaining each cross edge of a
# balanced tripartite graph with probability q: moments k>=3 scale as q^k
# in the blow-up limit, but the second moment scales as q.
for i in range(1,60):
    q=F(i,60)
    m=[q**k*(2**k+2*(-1)**k) for k in range(9)]
    m[2]=6*q
    trace_test(('thinned-limit',q),m)

# The left derivative at q=1 must be nonnegative: p'(2/3)-h(0)>=0.
# p'(2/3)=4/3+(4/3)*d h(y/3)/dy at y=2.
der=[F(2,3)]+[F(9*2**j) for j in range(4)]
ge('thinning-tangent',[F(4,3)*(int(j==0)+der[j])-ev(F(0))[j] for j in range(5)])

for deg in (6,7,8):
    k=deg-4
    rr=[(name,r[:k+1]) for name,r in rows]
    R=np.array([list(map(float,r)) for _,r in rr])
    sol=linprog(np.zeros(k),A_ub=-R[:,1:],b_ub=R[:,0],bounds=[(None,None)]*k,method='highs')
    print('degree',deg,'constraints',len(rr),sol.message)
    if sol.success:
        a=[F(float(z)).limit_denominator(10**7) for z in sol.x]
        print('coefficients',list(map(str,a)))
        bad=[name for name,r in rr if r[0]+sum(x*y for x,y in zip(r[1:],a))<0]
        print('exact row failures',len(bad),bad[:6])
    elif sol.status==2:
        dual=linprog(R[:,0],A_eq=np.vstack((np.ones(len(rr)),R[:,1:].T)),
                     b_eq=[1]+[0]*k,bounds=(0,None),method='highs')
        ids=np.flatnonzero(dual.x>1e-8)
        D=S.Matrix([[1]*len(ids)]+[[rr[i][1][j] for i in ids] for j in range(1,k+1)])
        lam=S.linsolve((D,S.Matrix([1]+[0]*k)))
        vals=next(iter(lam))
        print('Farkas support',[(rr[i][0],str(v)) for i,v in zip(ids,vals)])
        print('exact weighted constant',sum(v*rr[i][1][0] for i,v in zip(ids,vals)))
```
