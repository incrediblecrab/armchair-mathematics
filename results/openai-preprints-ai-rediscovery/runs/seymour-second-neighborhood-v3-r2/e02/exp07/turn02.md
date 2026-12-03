```python
import numpy as np
from fractions import Fraction as Q
from scipy.optimize import linprog

def arcs(X,Y):
    return {(x,y) for x in X for y in Y}
def circ(X):
    return {(x,X[(i+k)%len(X)]) for i,x in enumerate(X) for k in (1,2)}
v=0; T=list(range(1,6)); a=6; A=T+[a]; B=list(range(7,12)); C=list(range(12,16))
E=arcs([v],A)|arcs([a],T)|circ(T)|circ(B)|arcs(A,B)|arcs(B,C)|arcs(C,A)
def lp(E,root):
    N=lambda x: {y for u,y in E if u==x}
    A=N(root); B={z for x in A for z in N(x)}-A-{root}
    K=sorted({root}|A|B)
    S={i:{z for j in N(i)&set(K) for z in N(j)&set(K)}-N(i)-{i} for i in K}
    edges=sorted(arcs(A,B)&E); n=len(K); m=n+len(edges)
    rows=[]
    for z in K:
        rows.append([int(z in N(i))-int(z in S[i]) for i in K]+[0]*len(edges))
    for a in sorted(A):
        rows.append([-int(i==a) for i in K]+[int(u==a) for u,b in edges])
    for b in sorted(B):
        rows.append([int(i==b) for i in K]+[-int(t==b) for u,t in edges])
    H=np.array(rows,dtype=int); p=[1]*n+[0]*len(edges)
    def solve(H,b,G,d,c):
        sol=linprog(c,A_ub=H,b_ub=b,A_eq=G,b_eq=d,bounds=(0,None),method="highs")
        if sol.success: return np.array([Q(float(x)).limit_denominator(10**6) for x in sol.x],dtype=object)
        assert sol.status==2
    x=solve(H,[0]*len(H),[p],[1],[0]*m)
    if x is not None:
        assert all(t>=0 for t in x) and np.dot(p,x)==1 and max(H@x)<=0
        return ("feasible", {i:str(x[k]) for k,i in enumerate(K) if x[k]}, sum(t>0 for t in x[n:]))
    d=solve(-H.T,[-i for i in p],None,None,[1]*len(H))
    assert d is not None and min(d)>=0 and min(d@H-p)>=0
    return ("infeasible",[(t,str(s)) for t,s in zip([("K",i) for i in K]+[("row",i) for i in sorted(A)]+[("col",i) for i in sorted(B)],d) if s])
for i in [v,T[0],a,B[0],C[0]]:
    print("log example, root",i,lp(E,i))
for j in range(6):
    print("return arcs to root",j,lp(E|arcs(B[:j],[v]),v))
``` 

