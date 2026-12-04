```python
import itertools as it
import numpy as np
import sympy as s
from scipy.optimize import linprog

Q=s.Rational
k,z,m,d=s.symbols("k z m d",real=True)
a,b=Q(4,3),Q(17,6)
P=(-3+2*z,-3+z)
M=(-3+k*z,-3+2*k*z)
fp,fm=4*k*k*z/3-k,5-4*z/3
gp,gm=1-5/k+(1+4/k)*z/3,1-5/k+(11-4*k)*z/3
def expect(f):
    c=s.Poly(f,z)
    return c.nth(0)+c.nth(1)*m+c.nth(2)*d
sol=s.solve([expect(fp*gp),expect(fm*gm)],(m,d),dict=True)[0]
mu,D=[s.factor(sol[i]) for i in (m,d)]
var=s.factor(D-mu**2)
gap=s.factor((mu-a)*(b-mu)-var)
print("mu,variance,available variance slack =",mu,var,gap)
for name,f in [("slack",gap),("mean-a",mu-a),("b-mean",b-mu),("variance",var)]:
    poly=s.Poly(s.fraction(s.factor(f))[0],k)
    print(name, [(str(i),str(j)) for (i,j),_ in poly.intervals(eps=Q(1,100000)) if j>Q(1,2) and i<Q(3,2)])

u2=fp*P[0]**2+fm*M[0]**2
L=fp+fm
def extremal_A(l,h):
    # z^3=(l+h)z^2-lhz on the support of the two-point law.
    c=s.Poly(u2,z)
    return s.factor((expect(u2).subs(sol)+c.nth(3)*((l+h)*D-l*h*mu))/expect(L).subs(sol))
target=[extremal_A(a,s.factor(mu+var/(mu-a))),extremal_A(s.factor(mu-var/(b-mu)),b)]
print("targets",target,"difference",s.factor(target[1]-target[0]))

# Try bracketing on the smaller rational subdictionary; no algebraic
# nonmembership decision can be inferred from failure of this reduced LP.
X=[tuple(f.subs(z,t) for f in rail) for rail,t in [(P,a),(P,b),(M,a),(M,b)]]
X += [(0,-Q(3,2)),(-Q(3,2),0),(0,3)]
X=s.Matrix(X)
pairs=list(it.combinations(range(7),2))
def bracketing(q):
    xy=np.array(X.subs(k,q),dtype=float)
    take=list(range(5))
    if q*a<=Q(3,2)<=q*b: take.append(5)
    if q*a<=3<=q*b: take.append(6)
    # Omit axis crossings coincident with an endpoint.
    take=[i for pos,i in enumerate(take) if not any(np.array_equal(xy[i],xy[j]) for j in take[:pos])]
    E=[(i,j) for i,j in pairs if i in take and j in take]
    names=[("p",i) for i in take]+E
    H=np.zeros((15,len(names)))
    for h,i in enumerate(take):
        H[0,h]=1
        H[1+2*i:3+2*i,h]=-xy[i]*[1,3]
    for h,(i,j) in enumerate(E,len(take)):
        H[1+2*i:3+2*i,h]=xy[i]-xy[j]
        H[1+2*j:3+2*j,h]=xy[j]-xy[i]
    out=[]
    for sign in [1,-1]:
        res=linprog(np.r_[sign*xy[take,0]**2,np.zeros(len(E))],A_eq=H,b_eq=np.eye(15)[0],method="highs-ds")
        if not res.success: return None
        # Kron-eliminate any massless relays before recording the graph.
        p={i:res.x[h] for h,i in enumerate(take)}
        J={e:res.x[h] for h,e in enumerate(E,len(take))}
        for i in take:
            if p[i]>1e-8: continue
            nbr={j if h==i else h:v for (h,j),v in J.items() if i in (h,j) and v>1e-9}
            if not nbr: continue
            for j,h in it.combinations(sorted(nbr),2):
                J[j,h]+=nbr[j]*nbr[h]/sum(nbr.values())
            J={e:v for e,v in J.items() if i not in e}
        out.append((sign*res.fun,"".join(str(i) for i in take if p[i]>1e-8),
                    ".".join(str(i)+str(j) for (i,j),v in J.items() if v>1e-8)))
    return out

func=s.lambdify(k,[mu,var,gap]+target,"numpy")
last=None
mins=np.inf
for j in range(600,1201):
    q=Q(j,1000)
    mean,V,g,l,h=func(float(q))
    if not (a<=mean<=b and V>0 and g>=-1e-12 and float(fp.subs({k:q,z:a}))>0): continue
    ans=bracketing(q)
    ok=ans and ans[0][0]<=min(l,h)+1e-8 and ans[1][0]>=max(l,h)-1e-8
    if ans: mins=min(mins,min(l,h)-ans[0][0],ans[1][0]-max(l,h))
    desc=(bool(ok),tuple((v[1],v[2]) for v in ans) if ans else None)
    if desc!=last:
        print("at",q,"bracket",None if not ans else [round(v[0],8) for v in ans],
              "target",[round(l,8),round(h,8)],desc)
        last=desc
print("smallest sampled containment margin",mins)
```
