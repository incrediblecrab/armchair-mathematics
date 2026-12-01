```python
from math import comb, factorial
from fractions import Fraction
from itertools import product
import sympy as sp

def shuffle_gamma(k, p, n):
    blocks = [(2,p), (3,n)] + [(2,3)]*k
    r = sum(d for d,m in blocks)
    full = (1 << r)-1
    bits = (factorial(r)*p*comb(n,2)*2**k).bit_length()+1
    offset = 0
    blockmask, weight = [], []
    for d,m in blocks:
        blockmask.extend([((1<<d)-1)<<offset]*d)
        weight.extend(comb(m-j,d-j) for j in range(1,d+1))
        offset += d
    dp = {0: {}}
    for size in range(1,r+1):
        nxt = {}
        for mask, ends in dp.items():
            unused = full ^ mask
            while unused:
                b = unused & -unused
                unused -= b
                j = b.bit_length()-1
                new = mask | b
                mult = weight[j] if new & blockmask[j] == blockmask[j] else 1
                down = int(not mask)
                up = 0
                for i,(D,A) in ends.items():
                    if i > j:
                        down += D+A
                    elif size < r:
                        up += D
                nxt.setdefault(new,{})[j] = (mult*down, (mult*up)<<bits)
        dp = nxt
    v = sum(D for D,A in dp[full].values())
    g = [(v>>(bits*i)) % (1<<bits) for i in range((r-1)//2+1)]
    assert g[0] == (p-1)*comb(n-1,2)*2**k
    return g

def basis(k):
    V = {(a,b):shuffle_gamma(k,2+a,3+b) for a,b in product(range(2),range(3))}
    return [[sum((-1)**(a-i+b-j)*comb(a,i)*comb(b,j)*V[i,j][h]
                 for i in range(a+1) for j in range(b+1))
             for h in range(k+3)] for a,b in product(range(2),range(3))]

def combine(B,p,n):
    return [sum(c[h]*comb(p-2,a)*comb(n-3,b)
                for c,(a,b) in zip(B,product(range(2),range(3))))
            for h in range(len(B[0]))]

def ev(c,t):
    v = 0
    for a in reversed(c):
        v = v*t+a
    return v

def separators(B):
    d = len(B[0])-1
    mesh = sorted({Fraction(j,8)*2**max(i,0)/2**max(-i,0)
                   for i in range(-2*d-12,9) for j in range(8,16)})
    runs = []
    for t in mesh:
        vals = [ev(c,-t) for c in B]
        sig = 1 if min(vals)>0 else -1 if max(vals)<0 else 0
        if not runs or runs[-1][0]!=sig:
            runs.append((sig,[]))
        runs[-1][1].append(t)
    rr = [(s,min(ts,key=lambda t:(max(t.numerator,t.denominator),sum((t.numerator,t.denominator)))))
          for s,ts in runs if s]
    return rr

z = sp.symbols("z")
for k in (2,3,4):
    B = basis(k)
    print("k",k,"common-sign runs (+t denotes evaluation at -t):",separators(B),flush=True)
    if k==2:
        print("Newton coefficients B_ab, ascending in z:",B)
        for n in (3,8,32,1000):
            p = comb(n,2)
            c = combine(B,p,n)
            F = sp.Poly.from_list(c[::-1],z)
            Q = F.sqf_part()
            S = Q.sturm()
            def variations(s):
                s = [a for a in s if a]
                return sum(a!=b for a,b in zip(s,s[1:]))
            vm = variations([sp.sign(q.LC())*(-1)**q.degree() for q in S])
            v0 = variations([sp.sign(q.eval(0)) for q in S])
            print("balanced (p,n)",(p,n),"gamma",c,"sqf-degree, V(-inf), V(0):",Q.degree(),vm,v0)
```

