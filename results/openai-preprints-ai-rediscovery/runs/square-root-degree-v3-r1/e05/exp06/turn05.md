```python
from fractions import Fraction as Q
from collections import defaultdict, Counter
from itertools import combinations
import sympy as sp

N = 64
word = 0xe0ecea7f01a8c8f8
f = [1-2*((word >> (x ^ 24)) & 1) for x in range(N)]
bc = int.bit_count
def s(x,i): return 1-2*((x>>i)&1)
def layer(x): return min(bc(x),6-bc(x))
groups = defaultdict(list)
faces = {}
for m in range(N):
    for v in range(N):
        if v&m != v: continue
        xs = [x for x in range(N) if x&m==v]
        d = bc(m)
        mu = Q(sum(f[x] for x in xs),len(xs))
        g = mu*(d-2*bc(v))
        key = (d,abs(d-2*bc(v)),mu**2,g)
        p = tuple(Q(sum(layer(x)==j for x in xs),len(xs)) for j in range(4))
        groups[key].append((m,v))
        faces[m,v] = (xs,mu,g,p)
        # Exact dual cuts for every face, unsymmetrized.
        assert mu**2 >= sum(a*b for a,b in zip(p,[Q(-5,2),-3,-1,1]))+g
        assert 9*d >= sum(a*b for a,b in zip(p,[8,-78,0,46]))+22*g
print("distinct strata",len(groups),"size of each, keyed by d, |fixed-spin sum|, mu^2, gain:")
for k in sorted(groups): print(tuple(map(str,k)),len(groups[k]))
col = {}
for k,fs in groups.items():
    ps={faces[h][3] for h in fs}
    assert len(ps)==1
    col[k]=list(ps.pop())+[k[-1]]
rhs=sp.Matrix([Q(1,32),Q(3,16),Q(15,32),Q(5,16),Q(3,2)])
dualV=sp.Matrix([Q(-5,2),-3,-1,1,1])
dualD=sp.Matrix([Q(8,9),Q(-26,3),0,Q(46,9),Q(22,9)])
def get_best(dual, target, label, tie):
    keys=[k for k in groups if sp.Matrix(col[k]).dot(dual)==target(k)]
    best=None
    for t in range(1, min(5,len(keys))+1):
        for ks in combinations(keys,t):
            M=sp.Matrix.hstack(*(sp.Matrix(col[k]) for k in ks))
            if M.rank()!=t or M.row_join(rhs).rank()!=t: continue
            w=tuple(map(Q,M.gauss_jordan_solve(rhs)[0]))
            if min(w)<=0: continue
            V=sum(z*k[2] for z,k in zip(w,ks))
            D=sum(z*k[0] for z,k in zip(w,ks))
            ix=(tie(V,D),len(ks),sum(len(groups[k]) for k in ks))
            if best is None or ix<best[0]: best=ix,V,D,ks,w
    _,V,D,ks,w=best
    print(label,"V",V,"D",D)
    joint=Counter(); fixed=Counter(); corr=Counter()
    for k,z in zip(ks,w):
        per=z/len(groups[k])
        print("  key",tuple(map(str,k)),"weight",z,"per face",per)
        for m,v in groups[k]:
            xs,mu,_,_=faces[m,v]
            for x in xs: joint[x]+=per/len(xs)
            for i in range(6):
                if m>>i&1:
                    fixed[i]+=per
                    corr[i]+=per*mu*s(v,i)
    assert all(joint[x]==Q(1,64) for x in range(64))
    assert all(fixed[i]==D/6 and corr[i]==Q(1,4) for i in range(6))
    return V,D
V0,D0=get_best(dualV,lambda k:k[2],"lower endpoint",lambda V,D:D)
V1,D1=get_best(dualD,lambda k:k[0],"upper endpoint",lambda V,D:V)
top=Q(3,D1)
triples=[m for m in range(64) if bc(m)==3 and sum(f[x]*(-1)**bc(m&x) for x in range(64))]
assert len(triples)==10 and all(sum((m>>i)&1 for m in triples)==5 for i in range(6))
# For V0 <= tau <= V1 interpolate linearly. The cut tau*D(tau)<=3
# holds throughout if the concave quadratic is increasing and fits at V1.
slope=(D1-D0)/(V1-V0)
assert slope<=0 and D1+V1*slope>=0 and V1*D1<=3
assert V0<=V1<=top
print("exact feasible interval",V0,top,
      "intermediate D(tau) =",D0-V0*slope,"+",slope,"*tau",
      "minimum derivative of tau*D(tau)",D1+V1*slope)
```
