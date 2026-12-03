```python
from fractions import Fraction as F
from math import comb
import numpy as np
from scipy.optimize import linprog

def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def K(n,a,i):
    return sum((-1)**j*C(a,j)*C(n-a,i-j) for j in range(i+1))

# Pad any smaller putative seed to 25 coordinates with dummy variables.
# Try to certify infeasibility without even fixing the opposite-end overlap.
def certify(r,d,t,layer,cost):
    b=25-r
    I=[(i,j) for i in range(5) for j in range(5-i)]
    N=len(I)
    def H(a,c):
        return [F(K(r,a,i)*K(b,c,j), C(r,i)*C(b,j)) for i,j in I]
    G=[]; h=[]; names=[]
    def add(row,rhs,name):
        G.append(row); h.append(rhs); names.append(name)
    def eq(row,rhs,name):
        add(row,rhs,name+'+')
        add([-x for x in row],-rhs,name+'-')
    for k in range(5):
        eq([int(i+j==k) for i,j in I]+[0]*N,2*d[k],f'd{k}')
    eq(H(1,0)+[0]*N,8,'sens')
    if t is not None:
        eq(H(r-1,b)+[0]*N,8*(1-F(2*t,r)),'opp')
    if layer:
        for a in range(r+1):
            for c in range(b+1):
                row=H(a,c)+[0]*N
                add(row,8,f'H({a},{c})+')
                add([-x for x in row],8,f'H({a},{c})-')
    if cost:
        for p,(i,j) in enumerate(I):
            count=C(r,i)*C(b,j)
            for k in range(1 if cost==1 else 1+int(8/count**0.5)):
                for s in (-1,1):
                    row=[0]*(2*N)
                    row[p]=s*(2*k+1)
                    row[N+p]=-1
                    add(row,k*(k+1)*count,f'cost({i},{j},{s},{k})')
        add([0]*N+[1]*N,64,'budget')
    A=np.array(G,dtype=float)
    sol=linprog([0]*(2*N)+[1],A_ub=np.c_[A,-np.ones(len(A))],
                b_ub=np.array(h,dtype=float),
                bounds=[(-64,64)]*N+[(0,64)]*N+[(0,None)],method='highs')
    assert sol.success
    if sol.fun < 1e-8:
        return None
    # The floating solver only proposes weights. Certify the contradiction
    # over Q by minimizing their linear combination over the original box.
    for den in [1,8,64,1000,10**5,10**9,10**13]:
        w=[max(0,round(-float(z)*den)) for z in sol.ineqlin.marginals]
        terms=[(i,v) for i,v in enumerate(w) if v]
        coeff=[sum(v*G[i][j] for i,v in terms) for j in range(2*N)]
        gap=(-64*sum(abs(x) for x in coeff[:N])
             +64*sum(min(0,x) for x in coeff[N:])
             -sum(v*h[i] for i,v in terms))
        if gap>0:
            return (den,len(terms),float(F(gap)/den),[(names[i],v) for i,v in terms])
    raise ArithmeticError("could not certify proposed infeasibility")

for r,d in [(7,(0,9,-1,-13,1)),(8,(0,10,0,-14,0))]:
    for t in [None]+list(range(r+1)):
        for layer,cost in [(0,1),(0,2),(1,0),(1,1),(1,2)]:
            cert=certify(r,d,t,layer,cost)
            if cert is not None:
                print(r,t,layer,cost,cert[:3])
                if t is None or t==0:
                    print(cert[3])
                break
        else:
            print(r,t,'not excluded')
            continue
        if t is None:
            break
```
