```python
from collections import defaultdict, Counter
from itertools import product
from math import comb
import sympy as S
import numpy as np

L = [[u for u in range(16) if u.bit_count()==j] for j in range(5)]
M = [sum(1<<u for u in row) for row in L]
W = [sum(1<<u for u in range(16) if (s&u).bit_count()%2==0) for s in range(16)]
# For a cubic cofactor retain its layers and its quadratic and cubic Walsh levels.
G4 = defaultdict(set)
for t in range(65536):
    k = t.bit_count()
    if 2*(t&W[15]).bit_count()!=k:
        continue
    a = tuple((t&m).bit_count() for m in M)
    def wal(j):
        return tuple(2*(t&W[s]).bit_count()-k for s in L[j])
    G4[wal(3)].add((wal(2),a))
def join(a,b):
    return (a[0],)+tuple(x+y for x,y in zip(a[1:],b[:-1]))+(b[-1],)
G5 = defaultdict(set)
for w,vals in G4.items():
    for (q,a),(r,b) in product(vals, repeat=2):
        top = tuple(2*c for c in w)+tuple(x-y for x,y in zip(q,r))
        G5[top].add(join(a,b))
six = {join(a,b) for vals in G5.values() for a,b in product(vals, repeat=2)}
print("Five-bit cubic signatures:", len(G5),"six-bit degree <= 3 profiles:", len(six))

x=S.symbols('x')
def pol(e):
    return S.Poly(e,x,domain=S.QQ)
X=pol(x)
def variation(seq,z):
    signs=[S.sign(v) for f in seq if (v:=f.eval(z))!=0]
    return sum(a!=b for a,b in zip(signs,signs[1:]))
def idx(a,b):
    seq=[a]; b=b.rem(a)
    while not b.is_zero:
        seq.append(b); a,b=b,-a.rem(b)
    return variation(seq,0)-variation(seq,1)
def haswin(h,d):
    e=h-X
    if e.is_zero: return d<1
    a=e.sqf_part()
    for z in [0,1]:
        if not a.eval(z): a=a.exquo(X-z)
    q=h.diff()**2-d
    a=a.exquo(a.gcd(q))
    return a.degree()>0 and idx(a,a.diff())+idx(a,a.diff()*q)>0

basis=[X**j*(1-X)**(6-j) for j in range(7)]
wins=[]
for c in six:
    h=sum((a*b for a,b in zip(c,basis)),pol(0))
    if haswin(h,3): wins.append((c,h.as_expr()))
print("six-bit cubic wins:",wins)

# What cubics could win even in principle? Use the degree-3 junta bound 12,
# corner sensitivity <= 6 at either end, and layer feasibility at n=12.
def layercounts(h,n):
    return tuple(sum(int(h.nth(k))*comb(n-k,j-k) for k in range(min(j,3)+1))
                 for j in range(n+1))
potential=[]
for u,v,s,t in product(range(2),range(2),range(7),range(7)):
    a=(1-2*u)*s
    b=(2*v-1)*t
    h=u+a*X+(3*(v-u)-2*a-b)*X**2+(b+a-2*(v-u))*X**3
    c=layercounts(h,12)
    if all(0<=z<=comb(12,j) for j,z in enumerate(c)) and haswin(h,3):
        potential.append((u,v,s,t,str(h.as_expr())))
print("possible cubic winners at n<=12 after layer filter:",potential)

# Numerical reconnaissance only: extremal slopes for ANY randomized table
# at fixed points with these arities, optimizing over layers by a greedy fill.
for n in range(6,13):
    p=np.linspace(0.00001,0.99999,10001)
    probs=[comb(n,j)*p**j*(1-p)**(n-j) for j in range(n+1)]
    ans=[]
    for order in [range(n,-1,-1), range(n+1)]:
        rem=p.copy(); mom=np.zeros_like(p)
        for j in order:
            mass=np.minimum(rem,probs[j]); mom+=j*mass; rem-=mass
        slope=(mom-n*p*p)/(p*(1-p))
        z=np.argmax(np.abs(slope))
        ans.append((round(float(p[z]),5),round(float(slope[z]),6)))
    print("relaxed fixed-point max/min slopes",n,ans)
```
