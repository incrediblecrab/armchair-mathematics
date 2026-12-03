```python
from itertools import product, combinations_with_replacement
from math import comb
from fractions import Fraction as F
from collections import Counter
import sympy as S

# Check also the potentially smaller threshold when either bias polynomial
# has degree < 3. Its polynomial degree is a lower bound for gate degree.
def coeff(k):
    e,h,s,r=k
    A=(1-2*e)*s
    B=(2*h-1)*r
    return (e,A,3*(h-e)-2*A-B,A+B-2*(h-e))

def feasible(c,n):
    if any(c[n+1:]): return False
    return all(0<=sum(c[j]*comb(n-j,k-j) for j in range(min(k,3)+1))
               <=comb(n,k) for k in range(n+1))

allowed={s for s in range(13) if any(feasible(coeff((0,h,s,r)),s)
                for h in range(2) for r in range(s+1))}
keys=[k for k in product(range(2),range(2),allowed,allowed) if feasible(coeff(k),12)]
x=S.symbols('x')
X=S.Poly(x,x,domain=S.QQ)
ps={k:S.Poly.from_list(coeff(k)[::-1],x,domain=S.QQ) for k in keys}
keys=[k for k in keys if ps[k].degree()>=1]

def flip(k,i,j):
    e,h,s,r=k
    if i: e,h,s,r=h,e,r,s
    return e^j,h^j,s,r
def canon(k,t):
    pairs=[(flip(k,i,j),flip(t,j,i)) for i,j in product(range(2),repeat=2)]
    return min(q for p in pairs for q in (p,p[::-1]))

def sqbounds(d,l,u):
    a=b=F(0)
    for c in d:
        v=(a*l,a*u,b*l,b*u)
        a,b=min(v)+c,max(v)+c
    return (0 if a<=0<=b else min(a*a,b*b)),max(a*a,b*b)

reps=sorted({canon(k,t) for k,t in combinations_with_replacement(keys,2)})
summary={}
counts=Counter()
winners={}
equal=Counter()
above=[]
for k,t in reps:
    g=ps[t].compose(ps[k])
    d=g.diff()
    degs=tuple(sorted((int(ps[k].degree()),int(ps[t].degree()))))
    thresh=degs[0]*degs[1]
    pair=k,t
    def record(lo,hi):
        old=summary.get(degs,(-1,-1))
        if lo>old[0]: winners[degs]=pair
        summary[degs]=(max(lo,old[0]),max(hi,old[1]))
    h=g-X
    if h.is_zero:
        assert thresh==1
        record(F(1),F(1))
        equal[degs]+=1
        continue
    h=h.sqf_part()
    for b in (X,X-1):
        h=h.exquo(h.gcd(b))
    if h.degree()<=0: continue
    eq=h.gcd(d*d-thresh)
    if eq.degree()>0 and eq.count_roots(0,1)>0:
        equal[degs]+=1
        record(F(thresh),F(thresh))
    h=h.exquo(eq)
    if h.degree()<=0: continue
    dc=[F(v) for v in d.all_coeffs()]
    for (a,b),m in h.intervals(inf=0,sup=1,eps=S.Rational(1,10**12)):
        while True:
            lo,hi=sqbounds(dc,F(a),F(b))
            if hi-lo<F(1,10**6) and (lo>thresh or hi<thresh): break
            a,b=h.refine_root(a,b,steps=6)
        counts[degs]+=1
        record(lo,hi)
        if lo>thresh: above.append((k,t,a,b))

print("nonconstant candidate counts by bias degree:",Counter(int(ps[k].degree()) for k in keys))
print("strictly amplifying representatives at degree-aware thresholds:",above)
for degs,(lo,hi) in sorted(summary.items()):
    scale=10**5
    print(degs,"max squared multiplier enclosed in",
          F(int(lo*scale//1),scale),F(int(-((-hi*scale)//1)),scale),
          "lower-bound witness",winners[degs],"equality reps",equal[degs])
```
