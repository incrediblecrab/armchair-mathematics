```python
from fractions import Fraction
from itertools import combinations
from functools import cache
import numpy as np
import sympy as sp

q,x,y = sp.symbols("q x y")
Q = q*q+q+1
D = (q+1)*(q*q+1)
P = q**4+D
N,d1,d3 = sp.symbols("N d1 d3")
A = N*q**6
U = A+q**3*d1
T = N*q**2*(q*q+1)*Q+q**3*d3
J = N*q**2*(q*q+1)*Q+q*Q*(d1+d3)
assert sp.expand(q*q*Q*U*T-P*A*J-q**7*Q*(q*d1-N*D)*(q*N+d3))==0
print("Full hyperplane: relative margin = q^7 Q (q D1-N D)(q N+D3)",flush=True)

am = (1<<16)-1
lin = {am}
for d in range(1,16):
    h = sum(1<<p for p in range(16) if (p&d).bit_count()%2==0)
    lin.update([l&h for l in lin])
masks = np.arange(1,65536,dtype=np.int64)
ns = np.array([int(m).bit_count() for m in masks])
ds = []
for k in (1,3):
    flats = {sum(1<<(p^v) for p in range(16) if l>>p&1)
             for l in lin if l.bit_count()==1<<k for v in range(16)}
    ds.append(sum(((masks&l)!=0).astype(np.int64) for l in flats))
aa,uu,tt,jj = sp.lambdify((q,N,d1,d3),(A,U,T,J),"numpy")(2,ns,*ds)
assert np.all(28*uu*tt-31*aa*jj == 2**7*7*(2*ds[0]-15*ns)*(2*ns+ds[1]))
rat = [Fraction(int(u*t),int(a*j)) for a,u,t,j in zip(aa,uu,tt,jj)]
v0 = min(rat)
print("q=2 full-hyperplane sets, minimum, multiplicity, next ratio:",
      len(rat),v0,rat.count(v0),min(v for v in rat if v>v0),flush=True)

# For plane deletions count chains according to the last member lying in P.
# Use formal counts of internal subchains so the symbolic operations stay linear.
@cache
def g(m,k):
    if not 0<=k<=m: return 0
    if k==0 or k==m: return 1
    return sp.expand(g(m-1,k-1)+q**k*g(m-1,k))
sub = [s for z in range(5) for s in combinations(range(1,5),z)]
c = {():sp.S.One}
c.update({s:sp.Symbol("c"+"".join(map(str,s))) for s in sub if s and max(s)<=3})
def alpha(S):
    ans = 0
    for j in range(len(S)+1):
        inside = S[:j]
        if inside not in c: break
        v = inside[-1] if inside else 0
        m = 1
        if j<len(S):
            k = S[j]
            m = g(5-v,k-v)-g(3-v,k-v)
            for i,k in zip(S[j:],S[j+1:]):
                m *= g(5-i,k-i)
        ans += c[inside]*sp.expand(m)
    return ans
alphas = {s:alpha(s) for s in sub}
def W(S):
    return sp.expand(sum((-1)**len(s)*v for s,v in alphas.items() if set(S)<=set(s)))
formal = [W(S) for S in ((),(1,),(3,),(1,3))]
a,e,t = sp.symbols("a e t")
def vals(spans,deleted,empty,single):
    n = Q-deleted
    ls = Q-empty-single
    inc = n*(q+1)-single
    counts = {c[s]:(spans if 3 in s else 1)*
              (inc if 1 in s and 2 in s else n if 1 in s else ls if 2 in s else 1)
              for s in c if s}
    return tuple(sp.expand(f.xreplace(counts)) for f in formal)
def rel(vals):
    aa,uu,tt,jj = vals
    return sp.expand(q*q*Q*uu*tt-P*aa*jj)
K = q**4+2*q**3+2*q**2+q+1
expect = q**5*Q*(P-a)*(q**3*D*a-K*e-q**4*t)+q**4*(q+1)*Q*e*t
assert sp.expand(rel(vals(1,a,e,t))-expect)==0
print("Spanning plane: relative-margin identity verified; q^4(q^2+1)-K at q=2+x:",
      sp.Poly((q**4*(q**2+1)-K).subs(q,2+x),x).all_coeffs()[::-1],flush=True)

k = sp.symbols("k")
collinear = (Q-k,q*(q+1-k),q*k)
assert all(sp.expand(f-h)==0 for f,h in zip(vals(1,*collinear),vals(0,*collinear)))
print("Collinear k>=2: same four flag formulas as spanning case",flush=True)
for label,pars in [("empty",(Q,Q,0)),("singleton",(Q-1,q*q,q+1))]:
    r = rel(vals(0,*pars))
    v = sp.Poly(r.subs(q,2+x),x)
    print(label,"relative margin:",sp.factor(r),
          "; min shifted coefficient incl. constant:",min(v.all_coeffs()),flush=True)
    assert min(v.all_coeffs())>0
```
