```python
from math import comb
from fractions import Fraction
import sympy as sp

a,b,c,d,e,f = sp.symbols("a b c d e f")
Z,W,K,H,U,I = e/c, a*d/(b*e), c/a, d*f/c, b/c, e
D = 1 + W*(1+K)
J = 1 + H + H/W
Q0 = (1+K)*(1+H) + H/W
P = b*(c+e) + d*(a+c)
Q = b*e*f + (a+c)*(c+d*f)
R = e*f*(b+c) + a*(c+d*f+c*e)
assert all(sp.cancel(v)==0 for v in (
    P/(b*c)-(1+Z*D), Q/(a*c)-Q0, R/(a*c)-(I+J+H/(W*U))))
T = sp.Matrix([[v.as_powers_dict().get(x,0) for v in (Z,W,K,H,U,I)]
               for x in (a,b,c,d,e,f)])
assert abs(T.det()) == 1 and sp.cancel(I/Z-c)==0

# Select i copies of ZD, g copies of H/(WU), L copies of I, m=t-g-L copies of J.
# Along a c-slice, i and m move together, g and the residual (W,K,H) target stay fixed.
# The entries are binom(r,i) binom(t,g) binom(t-g,m) [W^w K^k H^h] D^i Q0^s J^m.
# The constant terms in D,J make the residual supports nested along this diagonal.
# The infimum of the two varying binomials' combined LC ratio over all ambient r,t
# is (i+1)(m+1)/(i*m). Thus one residual triple tests unboundedly many r,t.
NW,NK,NH = 1,256,256**2
dt = (0,NW,NW+NK)
qt = (0,NK,NH,NK+NH,NH-NW)
jt = (0,NH,NH-NW)
def mul(poly, terms):
    out = {}
    for u in terms:
        for x,v in poly.items():
            n=x+u
            out[n]=out.get(n,0)+v
    return out

limit = 24
base = {0:1}
best_raw = best_eff = None
triples = failures_raw = failures_eff = cells = 0
for s in range(limit+1):
    row0 = base
    prev = prev2 = None
    for i in range(limit+1):
        row = [row0]
        for m in range(1,limit+1):
            row.append(mul(row[-1],jt))
            if i<2 or m<2: continue
            ii,mm=i-1,m-1
            X,Y,V=prev2[m-2],prev[m-1],row[m]
            cells += 1
            triples += len(X)
            for x,left in X.items():
                mid,right=Y[x],V[x]
                n,dn=mid*mid,left*right
                ne,de=n*(ii+1)*(mm+1),dn*ii*mm
                failures_raw += n<dn
                failures_eff += ne<de
                br=best_raw is None or n*best_raw[1]<dn*best_raw[0]
                be=best_eff is None or ne*best_eff[1]<de*best_eff[0]
                if br or be:
                    w=(x+128)%256-128
                    k=((x-w)//256)%256
                    h=(x-w-256*k)//(256**2)
                    data=(ii,s,mm,(w,k,h),(left,mid,right))
                    if br: best_raw=(n,dn,data)
                    if be: best_eff=(ne,de,data)
        assert sum(row[-1].values())==3**i*5**s*3**limit
        prev2,prev=prev,row
        row0=mul(row0,dt)
    base=mul(base,qt)
    if s in (0,8,16,24):
        print("through s =",s,"triples",triples,"raw failures",failures_raw,
              "effective failures",failures_eff,flush=True)
print("cells",cells,"triples",triples)
for name,best in (("raw",best_raw),("ambient-uniform",best_eff)):
    print(name,"minimum",Fraction(best[0],best[1]),
          "(i,s,m,(w,k,h),(left,mid,right))",best[2])
```
