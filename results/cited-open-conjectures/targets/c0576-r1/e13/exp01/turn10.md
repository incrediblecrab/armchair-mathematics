```python
import itertools as it, math
from fractions import Fraction
from collections import Counter
import numpy as np
from scipy import sparse
from scipy.optimize import linprog
import sympy as sp

# Try to eliminate the two packings with slack concentrated on 0,1
# by blowing down to the six-point deletion. In particular test whether
# negative intersection on any center curve obstructs nef descent.
pts=lambda m:[i for i in range(8) if m>>i&1]
E=[m for m in range(256) if m.bit_count()==2]
H=[m for m in range(256) if m.bit_count()==4 and np.bitwise_xor.reduce(pts(m))==0]
core=252
EC=[e for e in E if e&core==e]; lost=[e for e in E if e not in EC]
HC=[h for h in H if (h&core).bit_count()>=3]
bad=[h for h in H if h not in HC]
assert (len(EC),len(lost),len(HC),len(bad))==(15,13,11,3)
# Explicit integral lifting of the six-point realization: choose a
# common direction and three independent base columns, one per pair.
cols=[]
for p in range(2,8):
    u=[p%2,0,0,0];u[p//2]=1;cols.append(u)
A=sp.Matrix(cols).T
minors=Counter()
for I in it.combinations(range(6),4):
    det=int(A[:,I].det()); minors[det]+=1
    assert (det==0)==(sum(1<<(i+2) for i in I) in H)
assert max(map(abs,minors))==1
print("core lift columns",cols,"4-minors",dict(minors))

U=np.eye(107,dtype=np.int64)
a=U[0]; v=dict(zip(E+H,U[1:43])); mu=U[43:51]
z={(p,t):U[51+7*p+i] for p in range(8) for i,t in enumerate(t for t in range(8) if t!=p)}
base=[]; br=[]
def cut(x,d=0):base.append(x);br.append(d)
cut(a,4);cut(a-sum(mu))
for m in E+H:cut(sum(mu[p] for p in pts(m))-v[m])
for h in H:
    cut(a-v[h],3)
    for p in pts(h):cut(v[h]-sum(v[e] for e in E if e&h==e and e>>p&1))
    for e in E:
        if e&h==e and e<(h^e):cut(v[h]-v[e]-v[h^e])
for e in E:cut(a+2*v[e]-sum(v[h] for h in H if h&e==e))
for p in range(8):
    cut(a-sum(z[p,t] for t in range(8) if t!=p))
    for t in range(8):
        if t!=p:cut(z[p,t]-v[(1<<p)|(1<<t)])
    for h in H:
        if h>>p&1:cut(sum(z[p,t] for t in pts(h) if t!=p)-v[h])
prior=[]
for l in range(4):
    for ss in it.combinations(E+H,l):
        use=sum(t.bit_count() for t in ss)
        if use==len(set(p for t in ss for p in pts(t))):
            if l<2 or all(t in E for t in ss) and l==2:key=4
            elif l==2:key=5
            else:key=8
            prior.append((key,1,ss,(3*(8-use)+3)//4))
        elif l==3 and all(i&j for i,j in it.combinations(ss,2)) and not(ss[0]&ss[1]&ss[2]):
            # Only include the line-plus-two-plane orbit 11 here, not
            # arbitrary triples of planes which could come after orbit 12.
            if sorted(t.bit_count() for t in ss)==[2,4,4]:
                pair=[t for t in ss if t in H]; edge=next(t for t in ss if t in E)
                if (pair[0]&pair[1]).bit_count()==2 and all((edge&t).bit_count()==1 for t in pair):
                    prior.append((11,2,ss,(3*(16-use)+3)//4))
def checked(c):
    rr=linprog(c,A_ub=-B,b_ub=-rhs,bounds=(0,None),method="highs-ds")
    assert rr.success,rr.message
    raw=-rr.ineqlin.marginals; ids=np.flatnonzero(raw>1e-10)
    ff=[Fraction(raw[j]).limit_denominator(10000) for j in ids]
    den=math.lcm(*(f.denominator for f in ff)); assert den<10**8
    yy=np.zeros(len(raw),dtype=np.int64);yy[ids]=[int(f*den) for f in ff]
    assert np.all(B.T@yy<=c*den)
    return math.ceil(Fraction(int(rhs@yy),den))
for orb,q,ss,k in [(5,1,[12,240],0),(5,1,[12,240],1),(12,2,[60,204,240],2)]:
    rows=base.copy();vals=br.copy()
    for key,qq,tup,d in prior:
        if key<orb:
            rows.append(qq*a-sum(v[t] for t in tup));vals.append(d)
    for m in ss:rows.append(v[m]);vals.append(2 if m in E else 4)
    off=q*a-sum(v[t] for t in ss)
    rows.extend([off,-off]);vals.extend([k,-k])
    B=sparse.csr_matrix(np.stack(rows));rhs=np.array(vals,dtype=np.int64)
    defect={e:v[e] for e in lost}
    defect.update({h:v[h]-v[h&core] for h in bad})
    db={m:(checked(w),-checked(-w)) for m,w in defect.items()}
    # In the deletion compactification the strict transform of a lost
    # line has degree a minus the point heights on it, counting instead
    # the core line height at each deleted point lying on a core line.
    ds={e:checked(a-sum((v[h] if h in HC else v[h&core]) for h in H if h&e==e))
        for e in lost}
    print("orbit,k",orb,k,"exceptional coefficient bounds",dict(Counter(db.values())),
          "center line intersection lower bounds",ds,flush=True)
    if max(t[1] for t in db.values())==0:
        print("EXACT PULLBACK: strict-transform divisor equals pullback of core divisor")
    elif min(ds.values())>=0:
        print("NEF DESCENT: all line centers nonnegative; core exceptional fibers have degree b_L")
    else:
        print("possible negative center curves",[(e,pts(e),u) for e,u in ds.items() if u<0])

# Exact K comparison for an extra point H on a core line of height b.
# k_L increases by 1 upstairs; first insert c_H=b, then increase by d.
# Other added line terms vanish in P when their coefficients are 0,1.
b,d,n,t=sp.symbols("b d n t")
C2=lambda t:t*(t-1)/2
C3=lambda t:t*(t-1)*(t-2)/6
Pdiff=-C3(b+d)+d*C2(b)+C3(b)
Vdiff=-(b+d)**3+3*d*b*b+b**3
for j in (0,1):
    print("extra point residual",j,"delta P",sp.factor(Pdiff.subs(d,j)),
          "delta V before lost lines",sp.factor(Vdiff.subs(d,j)))
print("lost line P terms at coefficients 0,1:",
      [sp.expand(((1-t)*C2(b)+(n-1)*C3(b)).subs(b,j)) for j in (0,1)])
```
