```python
from collections import Counter
from itertools import product
from math import prod
import sympy as S

# Check the closed product ratios with q^k and q^(3h+1) indeterminate.
q, K, U = S.symbols("q K U")
def R(num, den=()):
    return prod((1-x)/(1-q) for x in num) / prod((1-x)/(1-q) for x in den)

a1 = R([K**2/q, K**2*q**2, K**3], [K*q, K*q**3, K**3/q])
a2 = R([K/q**2, K, K**2/q, K**3*q**3], [K*q, K**2/q**2, K**2*q**4])
a3 = R([K, K**3/q**2, K**5*q], [K**2/q**2, K**3/q, K**4*q**2])
a_closed = R([K/q, K*q**4, K**3*q**2, K**4*q**3],
             [K*q**3, K**2*q**4, K**4*q**2])
b1 = R([q**5, q**9, U*q**11], [q**4, q**8, U*q**13])
b2 = R([q**3, q**5, U*q**7], [q**4, q**4, U*q**9])
b3 = R([q**3, q**7, U*q**3], [q**4, q**8, U*q**5])
b_closed = q*R([q**2, U*q**4, U*q**8, U*q**12], [U*q**5, U*q**9, U*q**13])
for label, diff in [("A", a1+q*a2+(K/q)*(a3-1)-a_closed),
                    ("B", b1+q*b2+q**2*b3-1-b_closed)]:
    residual = S.cancel(diff)
    print(label, "symbolic product residual:", residual)
    assert residual == 0

def cell_data(shape,k):
    return {(i,b): (w-b+k*(1+l), w-b+1+k*l)
            for i,w in enumerate(shape,1) for b in range(1,w+1)
            for l in [sum(v>=b for v in shape[i:])]}

def terms(mu,k,signs):
    M = cell_data(mu,k)
    for nu in product(*(range(v,min(w,k)+1) for w,v in zip(mu,mu[1:]+(0,)))):
        j = sum(mu)-sum(nu)
        if j not in signs:
            continue
        N = cell_data(nu,k)
        strip = M.keys()-N.keys()
        rows,cols = {i for i,b in strip},{b for i,b in strip}
        f = Counter(a for a,d in M.values())
        shift = 0
        for (i,b),(a,d) in N.items():
            f[a] -= 1
            f[k*i-b+1] += 1
            shift += b-1
            if i in rows and b not in cols:
                A,D = M[i,b]
                f.update([a,D])
                f.subtract([d,A])
        yield signs[j],shift,f

def certify(label,mu,k,signs,shift,cert):
    # Prove equality of the raw signed strip sum and the claimed polynomial:
    # clear all bracket denominators, bound the degree, and use distinct
    # integer evaluation points. No reciprocal or positivity assumption.
    assert all(v>=0 for v in cert.values())
    expr = list(terms(mu,k,signs))+[(-1,shift,cert)]
    keys = sorted({a for _,_,f in expr for a in f if a>1})
    adj = {a:max(0,-min(f[a] for _,_,f in expr)) for a in keys}
    cleared = [(sg,s,[(a,f[a]+adj[a]) for a in keys if f[a]+adj[a]])
               for sg,s,f in expr]
    bound = max(s+sum((a-1)*e for a,e in exps) for _,s,exps in cleared)
    for x in range(2,bound+3):
        br = {a:(x**a-1)//(x-1) for a in keys}
        assert sum(sg*x**s*prod(br[a]**e for a,e in exps)
                   for sg,s,exps in cleared)==0, (label,x)
    print(label, "degree bound after clearing",bound, "matching points",bound+1,
          "support", (shift,shift+sum((a-1)*e for a,e in cert.items())),
          "F(1)",prod(a**e for a,e in cert.items()))

for k in (2,3,4):
    cert = Counter(range(1,2*k+1))
    cert.update(range(1,3*k+2))
    cert.subtract(range(1,2*k+5))
    cert.update([k-1,k,k+4,3*k,3*k+2,4*k+3])
    certify(("A",k),(k+2,k,k-1,1),k,{3:1,2:-1},(k-1)*(3*k-4)//2,cert)

for h in (0,1,2):
    cert = Counter(range(1,3*h+1))
    cert.update(range(1,6))
    cert.update(3*h+i for i in (2,3,5,6,9,13))
    certify(("B",h),(6,)+(3,)*h+(2,1),3,{5:1,6:-1},3*h+2,cert)

certify("C",(7,4,3,2,1),4,{5:1,4:-1,3:1},11,
        Counter([2,3,3,4,4,5,6,6,7,8,10,11,12,15,16,20,25]))
```
