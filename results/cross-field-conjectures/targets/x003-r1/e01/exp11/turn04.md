```python
from fractions import Fraction
from itertools import product

M = ((3,-2,1), (1,3,-2), (-2,1,3))  # columns
def cross(a,b):
    return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])
def cof(B):
    a,b,c = B
    return cross(b,c),cross(c,a),cross(a,b)
def dot(a,b):
    return sum(x*y for x,y in zip(a,b))
def norm(x):
    return sum(map(abs,x))
def box(B):
    H = cof(B)
    D = abs(dot(H[0],B[0]))
    w = min(B,key=norm)
    U = best = norm(w)
    bounds = tuple((U-1)*max(map(abs,h))//D for h in H)
    for t in product(*(range(-d,d+1) for d in bounds)):
        if t <= (0,0,0):
            continue
        x = tuple(dot(t,row) for row in zip(*B))
        if norm(x)<best:
            best,w = norm(x),x
    return best,(U,bounds,w)

# Stay in the same cyclic-cover family, but follow individual shapes as r
# increases: T=sI+C, s=2^r. Nilpotence fixes det(T)=s^3; rank(C mod 2)=2
# makes the cokernel cyclic, since its order is a power of two.
def shifts(K):
    I = range(-K,K+1)
    for a,b,c,d,e,f in product(I,repeat=6):
        k = -a-e
        if abs(k)>K:
            continue
        P = a*e+(a+e)*k-b*d
        G,H,J = b*f-c*e,c*d-a*f,(a*e-b*d)*k
        for g in I:
            if f:
                h,rem = divmod(P-c*g,f)
                if rem or abs(h)>K:
                    continue
                hs = (h,)
            elif c*g!=P:
                continue
            else:
                hs = I
            for h in hs:
                if G*g+H*h+J:
                    continue
                C = ((a,b,c),(d,e,f),(g,h,k))  # ordinary rows
                if any(x%2 for t in cof(C) for x in t):
                    yield C

def instance(C,s):
    T = tuple(tuple(C[i][j]+s*(i==j) for i in range(3)) for j in range(3))
    A = tuple(tuple(dot(t,row) for row in zip(*M)) for t in T)
    D = 38*s**3
    assert dot(cof(A)[0],A[0])==D
    a,pc = box(A)
    b,dc = box(cof(A))
    return a*b,(a,b,pc,dc,A,T)

def character(T,N):
    row = next(h for h in cof(T) if any(x%2 for x in h))
    e = next(x for x in row if x%2)
    q = tuple(x*pow(e,-1,N)%N for x in row)
    assert all(dot(q,t)%N==0 for t in T)
    return q

K = 4
scales = (64,128,256,512,1024,2048,4096)
best = {s:-1 for s in scales}
winners = {}
ties = {s:0 for s in scales}
above = {s:0 for s in scales}
count = 0
for C in shifts(K):
    count += 1
    for s in scales:
        z,data = instance(C,s)
        above[s] += z>114*s**3
        height = sum(norm(row) for row in C)
        if z>best[s]:
            best[s],ties[s],winners[s] = z,0,(height,C,data)
        if z==best[s]:
            ties[s] += 1
            if (height,C)<winners[s][:2]:
                winners[s] = height,C,data

print("Nilpotent shifts examined:",count,flush=True)
for s in scales:
    _,C,(a,b,pc,dc,A,T) = winners[s]
    D = 38*s**3
    print(dict(s=s,N=s**3,above=above[s],ties=ties[s],maximum=str(Fraction(best[s],D)),
               scaled_gap=str(Fraction(s*(3*D-best[s]),D)),shift_rows=C,
               character=character(T,s**3),F=a,F_cofactor=b),flush=True)
    if s in (scales[0],scales[-1]) or above[s]:
        print("columns",A,"initial bounds, coefficient boxes, witnesses:",pc,dc,flush=True)
```
