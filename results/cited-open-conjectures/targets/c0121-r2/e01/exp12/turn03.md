```python
from collections import Counter, defaultdict
from functools import cache
from itertools import product
from math import comb

arrows = ((1,2),(3,2),(3,4),(4,7),(7,3),(5,4),(5,6))
paths = ((1,2,3,4,5,6),(1,2,3,7),(6,5,4,7),(1,2,3,4))
B = [[0]*7 for _ in range(7)]
for i,j in arrows:
    B[i-1][j-1], B[j-1][i-1] = 1,-1
E = [64**j for j in range(7)]
def pack(v):
    return sum(a*e for a,e in zip(v,E))
def apply(v):
    return tuple(sum(b*h for b,h in zip(row,v)) for row in B)
def g(p):
    r,s,t,d = p
    return (-r-s-d,r+s+d,-r-d,r,-r-t,0,-s)
def step(P, offsets):
    Q = defaultdict(int)
    for k,c in P.items():
        for h in offsets:
            Q[k+h] += c
    return Q
eps, images = [], []
for path in paths:
    vv = []
    for bits in product(range(2),repeat=len(path)):
        e = dict(zip(path,bits))
        if all(e[i]>=e[j] for i,j in arrows if i in e and j in e):
            vv.append(tuple(e.get(i,0) for i in range(1,8)))
    eps.append([pack(v) for v in vv])
    images.append([pack(apply(v)) for v in vv])
def path_product(p, projected):
    P = {pack(g(p)) if projected else 0: 1}
    for terms,m in zip(images if projected else eps,p):
        for _ in range(m):
            P = step(P,terms)
    return P
@cache
def C(n,k):
    return comb(n,k) if 0<=k<=n else 0

def color_product(p):
    # U,V,W select x3,x4,x7 respectively in the four Ptolemy numerators.
    # In a color assignment i = V + S_U - T_V, c = D_U.
    r,s,t,d = p
    L,R = r+s+d,r+t
    A = Counter({(0,0,0,0):1})
    for group,m in enumerate(p):
        for _ in range(m):
            N = Counter()
            for (u,v,i,c),n in A.items():
                N[u+1,v,i+(group==1),c+(group==3)] += n
                N[u,v+1,i+(group!=2),c] += n
                N[u,v,i,c] += n
            A = N
    frozen = defaultdict(Counter)
    for (u,v,i,c),m in A.items():
        f = R-u-v+i+c
        assert 0<=f<=R and 0<=i<=L
        for a in range(L-i+1):
            for b in range(f+1):
                frozen[u,v,a,b][i] += m*C(L-i,a)*C(f,b)
    out = Counter()
    for (u,v,a,b),row in frozen.items():
        w = sum(p)-u-v
        for i,m in row.items():
            origin = pack((a-L,i-L,u+a-L,v+b-R-d,u+v-i-R,b-R,w-s-t))
            for j in range(L-a+1):
                z = m*C(L-a,j)
                for k in range(R-b+1):
                    out[origin+E[1]*j+E[4]*k] += z*C(R-b,k)
    return out, len(frozen)

examples = (
    ((4,2,1,1),2,(-7,0,-4,-3,0,-5,-1),(6,0,1,0,5,5,-1)),
    ((3,1,3,1),5,(-5,0,-2,-4,1,-6,-2),(6,0,-1,0,6,7,-2)),
)
powers = [p for p in product(range(1,5),repeat=4) if sum(p)<=7]
powers += [e[0] for e in examples]
nf = ns = 0
for p in powers:
    H,n = color_product(p)
    assert H==path_product(p,True), p
    nf += n
    ns += len(H)
print("color-count formula versus path Laurent expansion: powers, nonempty grids, coefficients",len(powers),nf,ns)

w = (-1,0,1,1,0,-1,1)
for p,j,alpha,v0 in examples:
    assert tuple(a+b for a,b in zip(g(p),apply(v0)))==alpha
    K = path_product(p,False)
    maxima = tuple(sum(m for m,path in zip(p,paths) if i in path) for i in range(1,8))
    direction = (-1,0,0,0,0,0,0) if j==2 else (0,0,0,0,0,1,0)
    full = []
    terms = {}
    for q in range(-18,19):
        col = {}
        # w_4=1, v0_4=0 and neither lift changes v_4.
        for h in range(maxima[3]+1):
            v = tuple(x+h*y+q*z for x,y,z in zip(v0,w,direction))
            if all(0<=x<=cap for x,cap in zip(v,maxima)):
                val = K.get(pack(v),0)
                if val:
                    col[h] = val
        if abs(q)<=1:
            terms[q] = col
        full.append(sum(col.values()))
    lo = next(i for i,v in enumerate(full) if v)
    hi = max(i for i,v in enumerate(full) if v)
    print("powers,j,alpha,v0:",p,j,alpha,v0)
    print("h contributions at relative q=-1,0,1:",terms)
    print("first absolute exponent and full slice:",alpha[j-1]+lo-18,full[lo:hi+1])
```
