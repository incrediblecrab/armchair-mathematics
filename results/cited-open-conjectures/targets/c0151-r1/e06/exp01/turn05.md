```python
from fractions import Fraction as F
from itertools import combinations
from math import comb
from importlib.util import find_spec
from shutil import which
import numpy as np
import sympy as S
from scipy.optimize import linprog

print('SDP / enumeration backends:', {k:bool(find_spec(k)) for k in
      ('cvxpy','clarabel','scs','cvxopt','pynauty','igraph','numba','highspy')},
      {k:which(k) for k in ('geng','nauty-geng','csdp','dsdp5','sdpb')}, flush=True)

# Raw cycle coefficients for f(y)=9p(y/3), f evaluated on 3A/n.
y=S.symbols('y')
fs=[y**2*(1+y)**2/9]+[y**(2+j)*(1+y)**2*(y-2) for j in range(4)]
C=[[F(g.expand().coeff(y,k)) for k in range(9)] for g in fs]
R=[]
def add(key,v):
    v=tuple(map(F,v))
    if any(v[1:]) or v[0]<0: R.append((key,v))
def row(m):
    return [4*int(i==0)-sum(c*z for c,z in zip(poly,m)) for i,poly in enumerate(C)]
def bern(poly,X,l,r,d):
    t=S.Dummy()
    c=S.Poly(poly.subs(X,l+(r-l)*t),t)
    return [sum(c.nth(j)*S.Rational(comb(i,j),comb(d,j)) for j in range(i+1))
            for i in range(d+1)]

# Every Bernstein basis term on a closed interval is an interval-SOS term:
# its only nonsquare factors are linear endpoint factors.
H=[S.cancel(g/y**2) for g in fs]
for sign,L,U in [('-',S.Rational(-3,2),0),('+',0,2)]:
    G=([S.cancel(h/(1+y)**2) for h in H] if sign=='-' else
       [S.cancel((h-int(i==0))/(2-y)) for i,h in enumerate(H)])
    for j in range(8):
        l=L+S.Rational(j,8)*(U-L); r=L+S.Rational(j+1,8)*(U-L)
        cols=[bern(g,y,l,r,max(S.degree(v,y) for v in G)) for g in G]
        for k,v in enumerate(zip(*cols)): add(('SOS',sign,j,k),v)

# Certify ALL complete tripartite and bipartite weights at once.
# With sorted parts s,s+t,s+t+u, multiply trace slack by n^8.
s,t,u=S.symbols('s t u')
a,b,c=s,s+t,s+t+u
N=S.Poly(a+b+c,s,t,u)
U=S.Poly(9*(a*b+b*c+c*a),s,t,u)
V=S.Poly(54*a*b*c,s,t,u)
m=[S.Poly(3,s,t,u),S.Poly(0,s,t,u),2*U]
for k in range(3,9): m.append(U*m[k-2]+V*m[k-3])
mom=[(m[k]*N**(8-k)).as_dict() for k in range(9)]
budget=(4*N**8).as_dict()
for i in range(9):
    for j in range(9-i):
        key=(i,j,8-i-j)
        add(('ordered multipartite',key),
            [int(v==0)*budget.get(key,0)-sum(C[v][k]*mom[k].get(key,0) for k in range(2,9))
             for v in range(5)])

# Include all equal-part, two-community thinnings q with contrast
# 0 or +/-(1-q) for q>=1/2 or +/-q for q<=1/2. Handle the tight endpoint q=1.
q=S.symbols('q')
for lo,hi in [(S.Rational(0),S.Rational(1,2)),(S.Rational(1,2),S.Rational(1))]:
    for v in (0,1,-1):
        tau=v*(q if lo==0 else 1-q)
        m=[(2**k+2*(-1)**k)*(q**k+tau**k) for k in range(9)]
        m[2]=6*q
        gs=[sum(S.Rational(C[i][k].numerator,C[i][k].denominator)*m[k] for k in range(2,9))
            for i in range(5)]
        gs=[S.cancel((4*int(i==0)-g)/(1-q if hi==1 else 1)) for i,g in enumerate(gs)]
        for j in range(8):
            cols=[bern(g,q,lo+(hi-lo)*j/8,lo+(hi-lo)*(j+1)/8,8) for g in gs]
            for k,rs in enumerate(zip(*cols)): add(('thinning',lo,v,j,k),rs)

def finite(label, B, weights):
    A=3*S.Matrix(B)*S.diag(*weights)/sum(weights)
    co=A.charpoly().all_coeffs()
    m=[len(weights)]
    for k in range(1,9):
        m.append(-sum(co[j]*m[k-j] for j in range(1,min(k,len(weights)+1)))
                 -(k*co[k] if k<=len(weights) else 0))
    add(label,row(m))
pairs=list(combinations(range(7),2))
def kg(label,ps,ws):
    finite(label,[[int(not(set(a)&set(b))) for b in ps] for a in ps],ws)
kg('eight-cell',[(0,1),(0,4),(1,2),(2,3),(2,5),(3,6),(4,5),(5,6)],[4,4,5,1,2,8,5,1])
for w in [(40,40,40),(60,48,36),(1,1,1)]:
    table=dict(zip([(0,1),(2,3),(4,5)],w))
    kg(('KG',w),pairs,[table.get(e,1) for e in pairs])
add('K3xK10',row([sum(mult*F(z,10)**k for z,mult in [(18,1),(1,18),(-9,2),(-2,9)])
                    for k in range(9)]))

D=np.array([list(map(float,r)) for _,r in R])
D/=np.max(np.abs(D),axis=1)[:,None]
lp=linprog([0]*4+[-1],A_ub=np.c_[-D[:,1:],np.ones(len(D))],b_ub=D[:,0],
           bounds=[(None,None)]*5,method='highs')
print('joint sufficient-conditions LP:',lp.message,lp.x,flush=True)
if lp.success and lp.x[-1]>0:
    for den in range(2,1001):
        par=tuple(F(round(den*z),den) for z in lp.x[:4])
        slack=[r[0]+sum(a*b for a,b in zip(par,r[1:])) for _,r in R]
        if min(slack)>=0: break
    assert min(slack)>=0
    print('rational (a,b,c,d):',tuple(map(str,par)), 'denominator search:',den)
    for group in ('SOS','ordered multipartite','thinning'):
        vals=[z for (key,_),z in zip(R,slack) if isinstance(key,tuple) and key[0]==group]
        print(group, 'certified nontrivial coefficients:',len(vals),'minimum',min(vals))
    for (key,_),z in zip(R[-5:],slack[-5:]): print(key,'4-tr f =',z)
    print('f(y) =',S.factor(fs[0]+sum(z*g for z,g in zip(par,fs[1:]))))
```
