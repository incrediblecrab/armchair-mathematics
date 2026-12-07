```python
from itertools import combinations
from fractions import Fraction
from math import lcm
import numpy as np
from scipy.optimize import linprog

pts=[x for x in range(1,64) if x.bit_count()%2==0]
def mask(xs): return sum(1<<x for x in xs)
def el(F):
    while F:
        bit=F & -F
        yield bit.bit_length()-1
        F-=bit
def sub(F,G): return F&G==F
lev=[[0]]
for k in range(5):
    lev.append(sorted({F|(1<<p)|mask(x^p for x in el(F))
                       for F in lev[-1] for p in pts if not F&(1<<p)}))
E=lev[5][0]
flats=sum(lev,[])
up={(F,k):[G for G in lev[k] if sub(F,G)]
    for i in range(5) for F in lev[i] for k in range(i+1,6)}
H=[mask(x for x in pts if not x&(1<<i)) for i in range(6)]
R={(i,j):H[i]&H[j] for i,j in combinations(range(6),2)}
b=dict.fromkeys(flats,0)
b[E]=3
for h in H: b[h]=2
for (i,j),r in R.items():
    b[r]=b[mask(x for x in pts if not ((x>>i)^(x>>j))&1)]=1

gap2=[(F,G,[P for P in up[F,i+1] if sub(P,G)])
      for i in range(4) for F in lev[i] for G in up[F,i+2]]
def slack(z,F,G,mid): return z[G]+2*z[F]-sum(z[P] for P in mid)
def pretty(F): return list(el(F))

# One twist-independent gap-two contradiction proves the whole projection empty.
S=R[0,1]
for name,T in [('13',R[0,2]),('34',R[2,3])]:
    for u in range(1,4):
        for v in range(u,4):
            c={F:sum(max(0,(F&A).bit_count()-1)//2 for A in (S,T))
                 -u*sub(S,F)-v*sub(T,F) for F in flats}
            bad=[(F,G,U) for F,G,U in gap2 if slack(b,F,G,U)==0 and slack(c,F,G,U)<0]
            assert bad
            F,G,U=min(bad,key=lambda cut:(cut[1].bit_count(),cut[0],cut[1]))
            print("offset",name,u,v,"empty; cuts",len(bad),"example",F,G,
                  "heights (P,atoms,B)",[c[X] for X in [F]+U+[G]],
                  [b[X] for X in [F]+U+[G]])
            if (name,u,v)==('34',3,3):
                print("near-miss cut vectors P,B",pretty(F),pretty(G),
                      "atom vectors",[pretty(P) for P in U])

# Gap >=3: aggregate the mass on each atom of [F,G].
# For the min profiles, monotonicity makes all atom masses nonnegative.
intervals=[]
for d in range(3,6):
    for i in range(6-d):
        for F in lev[i]:
            for G in up[F,i+d]:
                atom=[P for P in up[F,i+1] if sub(P,G)]
                mid=[P for k in range(i+1,i+d) for P in up[F,k] if sub(P,G)]
                M=np.array([[int(sub(P,T)) for P in atom] for T in mid],dtype=int)
                db=np.array([b[T]-b[F] for T in mid])
                A=np.vstack([np.column_stack((-M,db)),[1]*len(atom)+[b[F]-b[G]]])
                obj=np.array([0]*len(atom)+[1])
                intervals.append((F,G,mid,A,obj))
print("interval counts gap2, gap>=3",len(gap2),len(intervals))

# HiGHS only proposes certificates. Scale to integers and verify every entry.
def exactvec(v):
    q=[Fraction(float(x)).limit_denominator(10**5) for x in v]
    den=lcm(*(x.denominator for x in q))
    return np.array([int(x*den) for x in q],dtype=object),den
def project(c):
    assert all(c[G]>=c[F] and b[G]>=b[F]
               for i in range(5) for F in lev[i] for G in up[F,i+1])
    lower=Fraction(0)
    for F,G,U in gap2:
        t=slack(c,F,G,U); s=slack(b,F,G,U)
        assert s>=0
        if t<0 and s==0: return None,("gap2",F,G)
        if t<0: lower=max(lower,Fraction(-t,s))
    decisive=None
    nonzero=0
    for F,G,mid,A,obj in intervals:
        rhs=np.array([c[F]-c[T] for T in mid]+[c[G]-c[F]])
        res=linprog(obj,A_ub=A,b_ub=rhs,bounds=(0,None),method="highs")
        if res.status==2:
            B=np.vstack([-A.T,rhs])
            h=np.array([0]*A.shape[1]+[-1])
            alt=linprog(np.zeros(len(rhs)),A_ub=B,b_ub=h,bounds=(0,None),method="highs")
            assert alt.success
            y,den=exactvec(alt.x)
            assert min(y)>=0 and min(A.T@y)>=0 and rhs@y<0
            support=[(T,int(v)) for T,v in zip(mid+[G],y) if v]
            return None,("Farkas",F,G,support)
        assert res.success
        x,den=exactvec(res.x)
        assert min(x)>=0 and np.all(A@x<=den*rhs)
        n=Fraction(x[-1],den)
        if n:
            nonzero+=1
            y,dy=exactvec(-res.ineqlin.marginals)
            assert min(y)>=0 and min(dy*obj+A.T@y)>=0 and Fraction(-(rhs@y),dy)==n
            if n>lower:
                lower=n
                decisive=(F,G,[(T,int(v)) for T,v in zip(mid+[G],y) if v],dy)
    return lower,("positive interval optima",nonzero,"max certificate",decisive)

reps={}
for w in pts:
    for s in range(1,63):
        t=(s&w).bit_count()
        if s.bit_count()>3 or t%2: continue
        if s.bit_count()==3: t=min(t,w.bit_count()-t)
        reps.setdefault((w.bit_count(),s.bit_count(),t),(w,s))
reps[2,1,0]=(3,4)
# Also check the upward direction on every interval, not just at rank gap two.
print("matching ray itself:",project(b),flush=True)
for key in [(2,1,0)]+sorted(set(reps)-{(2,1,0)}):
    w,s=reps[key]
    g={x:x^(w if (x&s).bit_count()%2 else 0) for x in pts}
    c={F:min(b[F],b[mask(g[x] for x in el(F))]) for F in flats}
    print("transvection",key,w,s,"nef projection",project(c),flush=True)
```
