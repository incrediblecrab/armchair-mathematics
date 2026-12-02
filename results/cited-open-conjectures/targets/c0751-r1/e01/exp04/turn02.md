```python
from itertools import combinations, product
from collections import Counter

q, r = 60091, 18847
assert all(q % k for k in range(2, 246))
assert (r**4-r**3-4*r**2+4*r+1) % q == 0
I = [i for i in range(15) if i % 5]
D = (1, 2, 3, 4, 6)
x = [2, r]
for _ in range(13):
    x.append((r*x[-1]-x[-2]) % q)

def slope_row(i,j):
    t = pow((x[j]-x[i]) % q, -1, q)
    return tuple(t*(int(h==j)-int(h==i)) % q for h in I[3:])

opts = []
for d in D:
    pairs = [(i,j) for i,j in combinations(I,2) if (i+j)%15 == d]
    print("class", d, "ordered pairs", pairs)
    v = [slope_row(*e) for e in pairs]
    def eq(a,b): return tuple((s-t)%q for s,t in zip(v[a],v[b]))
    opts.append([(eq(0,k), eq(*[j for j in (1,2,3) if j!=k]))
                 for k in (1,2,3)])

def det(rows):
    a = [list(v) for v in rows]
    s = 1
    for j in range(len(a)):
        k = next((k for k in range(j,len(a)) if a[k][j]),None)
        if k is None: return 0
        if k != j:
            a[k],a[j] = a[j],a[k]
            s = -s
        s = s*a[j][j] % q
        inv = pow(a[j][j],-1,q)
        for k in range(j+1,len(a)):
            t = a[k][j]*inv % q
            for b in range(j+1,len(a)):
                a[k][b] = (a[k][b]-t*a[j][b]) % q
    return s

dropped, checksum = Counter(), 1
for choice in product(*opts):
    rows = sum(choice, ())
    for k in range(10):
        minor = det(rows[:k]+rows[k+1:])
        if minor:
            dropped[k] += 1
            checksum = checksum*minor % q
            break
    else:
        raise AssertionError("rank-deficient matching")
print("243 matchings: first nonsingular minor by zero-based deleted row",
      sorted(dropped.items()), "product mod 60091:", checksum)

Z,O,T = (0,0,0,0),(1,0,0,0),(0,1,0,0)
def add(a,b): return tuple(s+t for s,t in zip(a,b))
def sub(a,b): return tuple(s-t for s,t in zip(a,b))
def scale(n,a): return tuple(n*s for s in a)
def mul(a,b):
    v = [0]*7
    for i,s in enumerate(a):
        for j,t in enumerate(b): v[i+j] += s*t
    for i in (6,5,4):
        for j,c in enumerate((-1,-4,4,1)): v[i-4+j] += c*v[i]
    return tuple(v[:4])
P = [(scale(2,O),Z),(T,O)]
for i in range(1,15):
    P.append(tuple(sub(mul(T,a),b) for a,b in zip(P[i],P[i-1])))
assert P[15]==P[0]
print("step-5 triangles:", [[i for i in I if i%5==h] for h in (1,2,3,4)])
dx,dy = (sub(b,a) for a,b in zip(P[1],P[6]))
print("p6-p1:", dx,dy)
for lengths,alpha,expected in [((8,1,1,1),O,89), ((2,2,2,2),(1,1,1,1),191)]:
    H = list(product(*(range(n) for n in lengths)))
    for M in range(1000):
        u = sub(alpha,scale(M,dy)),scale(M,dx),dx
        values = {add(add(mul(u[0],P[i][0]),mul(u[1],P[i][1])),mul(dx,h))
                  for i in I for h in H}
        if len(values)==expected:
            print("common box lengths",lengths,"points",12*len(H),
                  "M",M,"normal in coefficient tuples",u,"distinct levels",len(values))
            break
    else:
        raise AssertionError("no isolated chord witness found")
```
