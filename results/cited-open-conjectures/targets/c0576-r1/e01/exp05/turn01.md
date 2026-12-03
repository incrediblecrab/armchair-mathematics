```python
from itertools import combinations
from functools import reduce
from math import lcm
import sympy as sp

# Coordinates are t=(c,b1-c,b2-2c,bk-kc), k=q+1.
# For each flat interval solve min cost.x subject to rows.x >= heights.
def nef_forms(q):
    k,m=q+1,q*q+q+1
    O=(0,0,0,0); C=(1,0,0,0)
    B=(1,1,0,0); T=(2,0,1,0); K=(k,0,0,1)
    def mix(*terms):
        return tuple(sum(d*v[i] for d,v in terms) for i in range(4))
    # Rank-two-flat -> E intervals (four orbit types).
    forms={mix((m-1,B),(1,K)),mix((2*k,B)),mix((2*q,B),(1,T)),
           mix((m-1,B),(q,T),(1,K),(-(m+q-1),C))}
    def project(cost,rows):
        # Dual vertices: independent tight columns, extending degenerate bases by zeros.
        n=len(cost)
        for ix in combinations(range(len(rows)),n):
            lhs=sp.Matrix([rows[i][0] for i in ix]).T
            if lhs.det()==0: continue
            lam=lhs.inv()*sp.Matrix(cost)
            if min(lam)<0: continue
            forms.add(mix(*[(v,rows[i][1]) for v,i in zip(lam,ix)]))
    # Empty -> E: orbit weights of core points and exterior points.
    project((m,m),[((1,0),O),((0,1),O),((1,1),C),
                   ((k,1),B),((k,1),K),((1,2),B),((1,2),T)])
    # Core p -> E: core line blocks, incident exteriors, nonincident exteriors.
    project((k,k,q*q),[((1,0,0),O),((0,1,0),C),((0,0,1),O),
                        ((1,1,0),K),((1,1,0),B),((1,0,1),B),
                        ((0,2,0),T),((0,1,1),B)])
    # Exterior e_l -> E: other exterior points, incident and nonincident core points.
    project((m-1,k,q*q),[((1,0,0),O),((0,1,0),C),((0,0,1),O),
                          ((0,k,0),K),((0,1,q),B),((1,1,0),T),
                          ((1,1,0),B),((1,0,1),B)])
    keep=sorted(f for f in forms if not any(
        g!=f and all(x<=y for x,y in zip(f,g)) for g in forms))
    print("q",q,"a >= each row dotted with t:",keep)
    out=[]
    for f in keep:
        d=reduce(lcm,[int(sp.denom(x)) for x in f],1)
        out.append((*(int(d*x) for x in f),d))
    return out

def P_V(q,a,c,b,t,z):
    k,m=q+1,q*q+q+1
    N=m*k
    h=m+q
    s=a-((m-1)*b+q*t+z)
    def C3(i): return i*(i-1)*(i-2)//6
    P=(C3(a-1)-N*(m-1)*C3(b)-N*q//2*C3(t)-m*C3(z)
       -N*((c*(c-1)//2)*(s-1)+2*(h-1)*C3(c+1)))
    V=(a**3-N*(m-1)*b**3-N*q//2*t**3-m*z**3
       -N*(3*c*c*s+2*(h-1)*c**3))
    return P,V

for q,cap in [(2,100),(3,75),(4,60)]:
    k,m=q+1,q*q+q+1
    fs=nef_forms(q)
    byc={}
    neg=[]; eq=[]
    for c in range(cap//m+1):
        for b in range(c,cap//(m-1)+1):
            for t in range(2*c,cap-2*q*b+1):
                for z in range(k*c,cap-(m-1)*b+1):
                    a=max((i*c+j*(b-c)+u*(t-2*c)+v*(z-k*c)+d-1)//d
                          for i,j,u,v,d in fs)
                    if a>cap: continue
                    p,V=P_V(q,a,c,b,t,z)
                    if V==0 and a<cap:
                        a+=1
                        p,V=P_V(q,a,c,b,t,z)
                    assert V>=0
                    if V==0: continue
                    record=(p,a,c,b,t,z,V)
                    row=byc.setdefault(c,[0,record])
                    row[0]+=1
                    row[1]=min(record,row[1])
                    if p<0: neg.append(record)
                    if p==0: eq.append(record)
    print("minimal big a per height tuple; count and best (P,a,c,b1,b2,bk,V):",byc)
    print("negative:",len(neg),sorted(neg)[:5],"equalities:",len(eq),sorted(eq)[:18])
```
