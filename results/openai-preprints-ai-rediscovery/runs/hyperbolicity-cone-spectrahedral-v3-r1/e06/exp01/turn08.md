```python
import itertools as it
import sympy as S
from sympy.polys.matrices import DomainMatrix as DM

# For split 2 the forced vector from the conic a=0 lies in W.
# In range coordinates it is r=(2u-1,2u-1,2u-4,2u). For u != 0
# we may write the update bivector as r ∧ (q0,q1,q2,0), absorbing
# any scale in q. Only six lifted unknowns q_i q_j remain.
u=S.symbols("u")
data=[
 [(1,1,0,2),(1,4,2,0),(1,5,2,0),(1,6,2,1),(4,4,8,0),(4,5,8,-4),(4,6,8,0),(5,5,8,0),(5,6,8,-4),(6,6,10,0)],
 [(0,0,0,2),(0,2,2,0),(0,3,2,0),(0,6,2,1),(2,2,8,0),(2,3,8,-4),(2,6,8,0),(3,3,8,0),(3,6,8,-4),(6,6,10,0)],
 [(0,0,-2,8),(0,1,-2,7),(0,3,0,4),(0,5,0,4),(0,6,-2,8),(1,1,-2,8),(1,3,0,4),(1,5,0,4),(1,6,-2,8),(3,3,8,0),(3,5,8,0),(3,6,0,4),(5,5,8,0),(5,6,0,4),(6,6,0,8)],
 [(0,0,-2,8),(0,1,-2,7),(0,2,0,4),(0,4,0,4),(0,6,-2,16),(1,1,-2,8),(1,2,0,4),(1,4,0,4),(1,6,-2,16),(2,2,8,0),(2,4,8,0),(2,6,16,4),(4,4,8,0),(4,6,16,4),(6,6,32,24)]
]
A=[S.zeros(7) for _ in data]
for H,entries in zip(A,data):
    for i,j,b,m in entries: H[i,j]=H[j,i]=b+m*u
R=S.eye(7)[:,[0,1,3,6]]
R[:,2]+=S.eye(7)[:,5]
sym=list(it.combinations_with_replacement(range(3),2))
def row(y):
    L=sum((v*H for v,H in zip(y,A)),S.zeros(7))
    p=(y[0]*y[1])**2+4*sum(y)*sum(S.prod(t) for t in it.combinations(y,3))
    a=4*(y[0]*y[1]+(y[0]+y[1])*y[3])
    samples=[]
    for t in it.count(8):
        M=L.subs(u,t)
        D=M.det(method="domain-ge")
        if not D: continue
        G=R.T*M.inv()*R
        r=S.Matrix([2*t-1,2*t-1,2*t-4,2*t])
        v=G*r
        H=D*((r.T*v)[0]*G-v*v.T)
        samples.append((t,[p*(1 if i==j else 2)*H[i,j] for i,j in sym]+[D*a]))
        if len(samples)==8: break
    # Degree <= 7: complementary 5-minors times two copies of r.
    T=[t for t,_ in samples]
    co=S.Matrix([[t**j for j in range(8)] for t in T]).inv()*S.Matrix([s for _,s in samples])
    polys=list(S.Matrix([[u**j for j in range(8)]])*co)
    g=S.gcd_list(polys)
    return [S.cancel(v/g) for v in polys],g

ys=[(1,1,1,1),(1,2,1,1),(2,1,1,1),(1,1,2,1),(1,1,1,2),
    (1,2,3,4),(3,1,4,2),(2,3,1,4),(2,5,4,1),(4,3,2,1),
    (1,4,2,3),(3,2,5,4),(5,1,3,2)]
res=[row(y) for y in ys]
M=S.Matrix([v for v,g in res])
print("removed row factors (monic):",list(dict.fromkeys(str(S.factor(S.Poly(g,u).monic().as_expr())) for _,g in res)))
print("normalized maximum entry degree",max(S.degree(v,u) for v in M if v!=0))
# Select independent rows over Q(u) by a nonsingular integer specialization.
idx=M.subs(u,1).T.rref()[1]
print("row pivots at 1",idx)
if len(idx)==7:
    D=None
    for extra in [None]+[i for i in range(len(ys)) if i not in idx]:
        for j in ([0] if extra is None else range(7)):
            I=list(idx)
            if extra is not None: I[j]=extra
            v=DM.from_Matrix(M[I,:]).det()
            h=S.Poly(M[I,:].to_DM().domain.to_sympy(v),u)
            if h.is_zero: continue
            D=h.monic() if D is None else D.gcd(h).monic()
        print("extra",extra,"cumulative augmented-minor gcd:",S.factor(D.as_expr()),flush=True)
        if D.degree()==0: break
else:
    print("generic augmented rank",DM.from_Matrix(M).rank())
`` report
