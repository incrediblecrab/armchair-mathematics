```python
from functools import cache
from itertools import product
from sympy import ZZ
from sympy.polys.rings import ring

R, z, s = ring("z,s", ZZ)
q = 2 + z

@cache
def G(n, k):
    if k < 0 or k > n:
        return R.zero
    if k == 0 or k == n:
        return R.one
    return G(n-1, k-1) + q**k * G(n-1, k)

def tri(k):
    return k*(k-1)//2

def add(out, f, n, d, length):
    for k in range(3):
        out[k] += (-1)**(d+1)*n*sum(f[k-j] for j in range(min(k,length)+1))

types = sorted((p for p in product(range(3), range(6), range(6)) if sum(p)<=5), key=sum)
F = {}
for H,I,J in types:
    r = H+I+J
    v = [R.one if r==0 else R.zero, R.zero, R.zero]
    for (h,i,j), f in F.items():
        d = r-h-i-j
        if d>0 and h<=H and i<=I and j<=J:
            n = G(H,h)*q**((H-h)*(i+j))*G(I,i)*G(J,j)
            add(v, f, n, d, d)
    F[H,I,J] = v

def prod(xs):
    ans = R.one
    for a in xs:
        ans *= a
    return ans

L = q**10 * prod(q**k-1 for k in range(1,6))

def scaled_gamma(t):
    # L*[m choose i]_q*[m choose j]_q for t=q^m; i+j<=5.
    N = [prod(t-q**a for a in range(k)) for k in range(6)]
    @cache
    def projected(i,j):
        return (N[i]*N[j]*G(i+j,i)*q**(10-tri(i)-tri(j))
                *prod(q**k-1 for k in range(i+j+1,6)))
    v = [R.zero for _ in range(3)]
    for (h,i,j), f in F.items():
        d = 6-h-i-j
        n = G(2,h)*q**((2-h)*(i+j))*projected(i,j)
        add(v, f, n, d, d-1)
    a = v[0]
    b = v[1]-5*a
    return a,b,v[2]-10*a-3*b

def certificate(t, label):
    g = scaled_gamma(t)
    D = g[1]**2 - 4*g[0]*g[2]
    neg = [(e,c) for e,c in D.items() if c<0]
    print(label, "degrees(z,s)", (D.degree(z), D.degree(s)), "nonzero", len(D),
          "negative", len(neg), "constant", D.get((0,0),0))
    if neg:
        print("first negative:", min(neg))
    else:
        print("by increasing s-degree: (number of terms, minimum nonzero coefficient)",
              [(len(cs), min(cs)) if cs else (0,0) for cs in
               ([c for (i,j),c in D.items() if j==k] for k in range(D.degree(s)+1))])
    return g,D,not neg and D.get((0,0),0)>0

g,D,ok = certificate(q*q+s, "FULL: z=q-2, s=q^m-q^2")
L0 = L[(0,0)]
print("gamma at q=2,m=2:", tuple(f[(0,0)]//L0 for f in g))
if not ok:
    for m in range(2,7):
        _,_,single = certificate(q**m, "fixed m="+str(m))
        _,_,tail = certificate(q**(m+1)+s, "tail m>="+str(m+1))
        if tail:
            break
```
