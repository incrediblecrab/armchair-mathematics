```python
from collections import Counter
from fractions import Fraction
import sympy as sp

a,b,c,d,e,f = x = sp.symbols("a b c d e f")
P = b*(c+e) + d*(a+c)
Q = b*e*f + (a+c)*(c+d*f)
R = e*f*(b+c) + a*(c+d*f+c*e)

def mutate(B, k, v=None):
    k -= 1
    if v is not None:
        p = sp.prod(v[i]**max(B[i,k],0) for i in range(6))
        m = sp.prod(v[i]**max(-B[i,k],0) for i in range(6))
        v[k] = sp.cancel((p+m)/v[k])
    return sp.Matrix(6,6,lambda i,j: -B[i,j] if k in (i,j) else
                     B[i,j]+max(B[i,k],0)*B[k,j]+B[i,k]*max(-B[k,j],0))

path = sp.Matrix(6,6,lambda i,j: int(j==i+1)-int(i==j+1))
B = mutate(mutate(path,2),4)
v = list(x)
for k in (4,2):
    B = mutate(B,k,v)
assert B == path
for k in (1,2,3,4,5,6,2,4,3):
    B = mutate(B,k,v)
for i,expr in ((1,P/(b*c*d)),(2,Q/(b*c*e)),(5,R/(a*c*e*f))):
    assert sp.cancel(v[i]-expr) == 0
print("Mutation identities for y2,y3,y6: verified", flush=True)

# Pack only (A,B,D,E,F); layer L determines the omitted c exponent.
units = [256**i for i in range(5)]
def terms(poly):
    items = sp.Poly(poly.subs(c,1),a,b,d,e,f).terms()
    assert all(v==1 for _,v in items)
    return [sum(z*u for z,u in zip(exp,units)) for exp,_ in items]
p,q,z = map(terms,(P,Q,R-a*c*e))
ae = units[0]+units[3]

def mul(h,T):
    out = {}
    for u in T:
        for k,v in h.items():
            n=k+u
            out[n]=out.get(n,0)+v
    return out

layers = (mul(mul({0:1},z),z),mul({ae:2},z),{2*ae:1})
limit = 16
tot = Counter()
best = None
witness = {}
for r in range(limit+1):
    hs = layers
    for s in range(limit-r+1):
        lo,mid,hi = hs
        assert [sum(h.values()) for h in hs] == [4**r*5**s*k for k in (16,8,1)]
        tot['monomials'] += 1
        tot['nonempty_slices'] += len(lo.keys() | mid.keys() | hi.keys())
        for k,H in hi.items():
            U=lo.get(k,0)
            if not U: continue
            V=mid.get(k,0)
            tot['positive_endpoints'] += 1
            lhs,rhs = V*V,U*H
            bad = lhs<rhs
            valley = V<min(U,H)
            tot['LC_failures'] += bad
            tot['strict_valleys'] += valley
            record = best is None or lhs*best[1]<rhs*best[0]
            if record or (bad and 'lc' not in witness) or (valley and 'valley' not in witness):
                A,Bb,D,E,F = [(k//u)%256 for u in units]
                first = 2*(r+s+2)-A-Bb-D-E-(r+s+2)
                data = (r,s,2,(A-2,Bb-r-s,D-r,E-s-2,F-2),first,(U,V,H))
                if record: best = (lhs,rhs,data)
                if bad: witness.setdefault('lc',data)
                if valley: witness.setdefault('valley',data)
        if s<limit-r:
            hs = tuple(mul(h,q) for h in hs)
    if r<limit:
        layers = tuple(mul(h,p) for h in layers)
print("t=2, all r,s>=0 with r+s<=",limit,dict(tot))
print("Smallest middle^2/(left*right):",Fraction(best[0],best[1]))
print("Witness format (r,s,t,(alpha_a,alpha_b,alpha_d,alpha_e,alpha_f),first Laurent c exponent,entries)")
print("Minimum:",best[2])
print("Failures:",witness)
```
