```python
import numpy as np
from itertools import combinations
from scipy.optimize import differential_evolution
from scipy.spatial import ConvexHull

# Scale s,w by 1/sqrt(2). T_x then has widths 1+x and 1-x.
# F is the polygon at x=0 in scaled coordinates, moving by x*(k,l).
# The dimensionless saving/cost ratio is hypot(k,l,1/sqrt(2))*integral(gain)/area(F).
axes = np.array([[1.,0.],[-1.,0.],[0.,1.],[0.,-1.]])
def dual(normals):
    # Rectangle represented by its center and two half-widths.
    # Negative half-widths can be allowed: either one nonpositive forces gain <= 0
    # by the two tetrahedral width bounds. This makes the primal always feasible.
    N = np.vstack([axes,normals])
    M = np.column_stack([N,abs(N)])
    c = np.array([0.,0.,2.,2.])
    out=[]
    for I in combinations(range(len(M)),4):
        A=M[list(I)].T
        if abs(np.linalg.det(A))<1e-10: continue
        v=np.linalg.solve(A,c)
        if min(v)<-1e-9: continue
        row=np.zeros(len(M)); row[list(I)]=v
        out.append(row)
    return np.unique(np.round(out,12),axis=0)

def gain_integral(D,N,h,k,l):
    # Upper envelope of the primal objective = lower envelope of affine dual costs.
    intercept=D@np.r_[[.5]*4,h]-1
    slope=D@np.r_[[.5,.5,-.5,-.5], N@np.array([k,l])]
    def half(d):
        m=d*slope-1
        # lower envelope on [0,1], integrated only where positive
        i=np.lexsort((intercept,-m))
        lines=[]; starts=[]
        for j in i:
            if lines and m[j]==m[lines[-1]]: continue
            start=-np.inf
            while lines:
                t=lines[-1]; start=(intercept[j]-intercept[t])/(m[t]-m[j])
                if start>starts[-1]: break
                lines.pop(); starts.pop()
            if not lines: start=-np.inf
            lines.append(j); starts.append(start)
        ans=0.
        for j,a,b in zip(lines,starts,starts[1:]+[np.inf]):
            a=max(a,0.); b=min(b,1.)
            if a>=b: continue
            y=intercept[j]+m[j]*a; z=intercept[j]+m[j]*b
            if max(y,z)<=0: continue
            if min(y,z)>=0: ans+=(b-a)*(y+z)/2
            else: ans+=(b-a)*max(y,z)**2/(2*abs(y-z))
        return ans
    return half(1)+half(-1)

# First search rectangles, including highly eccentric bases and near-edge axes.
# k>=l>=0 by sign flips and the symmetry (x,s,w) -> (-x,w,s).
D=dual(axes)
def rect(z, detail=False):
    k=np.exp(z[0]); l=k*z[1]
    d,e=np.exp(z[2:4]); t,u=z[4:]
    h=np.array([d/2+t,d/2-t,e/2+u,e/2-u])
    g=gain_integral(D,axes,h,k,l)
    ratio=np.sqrt(.5+k*k+l*l)*g/(d*e)
    return (ratio,k,l,d,e,t,u,g) if detail else -ratio
for k0,k1 in [(0.01,2.),(2.,12.),(12.,100.)]:
    sol=differential_evolution(rect,[(np.log(k0),np.log(k1)),(0,1),(-3,np.log(2*k1+3)),(-4,1),
                                      (-k1-1,k1+1),(-2,2)],
                               seed=138,popsize=7,maxiter=95,tol=1e-7,polish=True)
    print("ratio,k,l,widths,center,integrated saving:",rect(sol.x,True),flush=True)
```
