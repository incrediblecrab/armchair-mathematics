```python
from pathlib import Path
import sys
from importlib.util import find_spec
work = Path("/tmp/fano8_za1stk4v")
sys.path.insert(0,str(work))
from model import *
print("solver availability:", {p:find_spec(p) is not None for p in
      ("ortools","z3","pysat","gurobipy","highspy","pyscipopt")}, flush=True)

(work/"scores.py").write_text(r'''
from model import *
from math import factorial, prod, comb
from itertools import combinations_with_replacement
L=[x for x in F if rk[x]==2]
H=[x for x in F if rk[x]==4]
above={x: [g for g in F if x!=g and sub(x,g)] for x in F}
RH={r:[h for h in H if sub(r,h)] for r in R}
LR={l:[r for r in R if sub(l,r)] for l in L}
LH={l:[h for h in H if sub(l,h)] for l in L}
LRH={(l,h):[r for r in LR[l] if sub(r,h)] for l in L for h in LH[l]}
def C(t,k): return prod(range(t-k+1,t+1))//factorial(k)

def scores(z):
    # Successive blowups of points, lines and planes. At the step for F,
    # its normal bundle is a sum of rk(F) copies of O(1-sum E_G), G>F.
    a=z[E]
    V=a**4-sum(z[h]**4 for h in H)
    Q=C(a-1,4)-sum(C(z[h],4) for h in H)
    for r in R:
        c=z[r]
        if not c: continue
        x=a-sum(z[h] for h in RH[r]); y=len(RH[r])-1
        V-=4*x*c**3+3*y*c**4
        Q+=sum(C(t-1,2)*(1-x-y*t) for t in range(3,c+1))
    for l in L:
        d=z[l]
        if not d: continue
        x=a-sum(z[r] for r in LR[l]); y=len(LR[l])-1
        uv=[(z[h]-sum(z[r] for r in LRH[l,h]),len(LRH[l,h])-1) for h in LH[l]]
        def vol(u,v): return 6*u*u*d*d+8*u*v*d**3+3*v*v*d**4
        V-=vol(x,y)-sum(vol(u,v) for u,v in uv)
        Q-=sum((t-1)*(C(x+y*t-1,2)-sum(C(u+v*t,2) for u,v in uv))
               for t in range(2,d+1))
    return V,Q

def from_y(y):
    return [sum(v for f,v in y.items() if sub(f,s)) for s in range(256)]
def llpp(y):
    # h_F=alpha-sum_{G>=F, G proper} x_G. Multiplicities passing
    # dragon Hall-Rado contribute to the Snapper and volume polynomials.
    supp=sorted(f for f,v in y.items() if v)
    V,Q=0,1
    for k in range(1,5):
        for fs in combinations_with_replacement(supp,k):
            m=Counter(fs)
            def ok(gs):
                j=0
                for g in gs: j|=g
                return sum(m[g] for g in gs)<rk[j]
            if not all(ok(gs) for n in range(1,len(m)+1) for gs in combinations(m,n)):
                continue
            Q+=(-1)**k*prod(C(y[f],n) for f,n in m.items())
            if k==4:
                V+=24//prod(factorial(n) for n in m.values())*prod(y[f]**n for f,n in m.items())
    return V,Q

def triangle_seed(t,v,A,q):
    # The triangle term has z(S)=q*max(0,|S intersect A|-1).
    y={x:q for x in L if sub(x,A)}
    y[A]=-q
    y.update({r:c-q for r,c in zip(t,v)})
    y[E]=8-sum(v)+q
    return y

def seed_interval(t,v,A,q,P,B):
    mass=[0]*8
    new=A&B&~P
    if not (P&A): new &= new-1
    for j in range(8):
        if new>>j&1: mass[j]+=q
    for f,w in list(zip(t,[c-q for c in v]))+[(E,8-sum(v)+q)]:
        if sub(f,B) and not sub(f,P):
            i=(f&~P)&-(f&~P)
            mass[i.bit_length()-1]+=w
    return mass
''')
from scores import *
from random import Random
rng=Random(261041631)
for _ in range(32):
    y={x:rng.randint(1,4) for x in rng.sample(L+R+H+[E],7)}
    z=from_y(y)
    assert scores(z)==llpp(y), (y,scores(z),llpp(y))

summary=defaultdict(list)
verified_intervals=0
for i,(t,n,anchors) in enumerate(reps):
    assert len(anchors)==1
    A,X=anchors[0]
    assert A.bit_count()==3 and set(X)=={s for s in L if sub(s,A)}
    for v in profiles(t):
        for q in range(sum(v)-8,min(v)+1):
            y=triangle_seed(t,v,A,q)
            z=from_y(y)
            assert z[E]==8 and tuple(z[r] for r in t)==v
            V,Q=scores(z)
            assert (V,Q)==llpp(y)
            # Verify integer witnesses on every interval, allowing conservative
            # positive rank-two costs, not just the minimum forced by overload.
            for P,B,mid in intervals:
                m=seed_interval(t,v,A,q,P,B)
                w=lambda s:sum(m[j] for j in range(8) if s>>j&1)
                assert w(B^P)==sum(m)==z[B]-z[P]
                assert all(w(g^P)>=z[g]-z[P] for g in mid)
            verified_intervals+=len(intervals)
            summary[tuple(sorted(v)),q].append((V,Q))
for key,S in sorted(summary.items()):
    big=[(V,Q) for V,Q in S if V>0]
    print(key,"seeds",len(S),"distinct (V,Q)",sorted(set(S)),
          "min Q if big",min((Q for V,Q in big),default=None))
print("exact interval certificates checked:",verified_intervals,flush=True)
```
