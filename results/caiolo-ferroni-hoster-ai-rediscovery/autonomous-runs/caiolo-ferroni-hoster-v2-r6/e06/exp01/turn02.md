```python
from itertools import product
from math import comb, gcd
import numpy as np
import sympy as S

x = S.symbols("x")
seeds = [
    ([36,11497,269440,1461494,2502775], [54,16417,376386,2019229,3446072]),
    ([44,14655,346537,1883082,3225510], [66,21151,491741,2649041,4525157]),
    ([46,15355,361663,1961592,3358135], [69,22195,514076,2764357,4719623]),
    ([48,16209,381558,2067542,3538252], [72,23474,543748,2921903,4987197]),
]
def poly(coeff):
    return S.Poly.from_list(list(reversed(coeff)), x, domain=S.ZZ)

# A short sign certificate for the entire pencil, independent of discriminants.
probes = [0, -S.Rational(1,64), -S.Rational(1,8), -S.Rational(1,2), -1]
for signs,(a,b) in zip(product((1,-1),repeat=2),seeds):
    a,b = [v+v[-2::-1] for v in (a,b)]
    polys = (poly(a),poly(b)-poly(a))
    print("pencil H2 and slope signs", signs,
          [[int(S.sign(p.eval(z))) for z in probes] for p in polys], flush=True)

def theta(lengths, gains, anchors, double_last=False):
    edges = []
    v = 2
    for k,(length,g) in enumerate(zip(lengths,gains)):
        path = [0,*range(v,v+length-1),1]
        v += length-1
        for i,j in zip(path,path[1:]):
            edges.append((i,j,g if j==1 else 1))
            if double_last and k==len(lengths)-1:
                edges.append((i,j,-1))
    A = {"both":[0,1], "all":list(range(v)), "none":[]}[anchors]
    return v,edges,A

def ranks(v, edges, anchors):
    # A basis of the annihilator: each vector is one free component
    # amplitude. Impose y_i=g*y_j by fraction-free elimination.
    ne, na = len(edges), len(anchors)
    table = np.empty((1<<na,1<<ne),dtype=np.int8)
    masks = np.arange(1<<na)
    hit = [(masks & a != 0).astype(np.int8) for a in range(1<<na)]
    def walk(k, mask, B):
        if k==ne:
            if not na:
                table[0,mask] = v-len(B)
            else:
                col = table[:,mask]
                col[:] = v-len(B)
                for b in B:
                    bits = sum(1<<i for i,j in enumerate(anchors) if b[j])
                    if bits:
                        col += hit[bits]
            return
        i,j,g = edges[k]
        walk(k+1, mask, B)
        c = [b[i]-g*b[j] for b in B]
        h = next((h for h,a in enumerate(c) if a), None)
        if h is not None:
            pivot = B[h]
            new = []
            for t,b in enumerate(B):
                if t==h:
                    continue
                if c[t]:
                    b = tuple(c[h]*a-c[t]*z for a,z in zip(b,pivot))
                    d = gcd(*b)
                    b = tuple(a//d for a in b)
                new.append(b)
            B = new
        walk(k+1,mask+(1<<k),B)
    walk(0,0,[tuple(int(i==j) for j in range(v)) for i in range(v)])
    return table.ravel()

def gamma_from_ranks(rk):
    N = len(rk)
    n = N.bit_length()-1
    r = int(rk[-1])
    flat = np.ones(N,dtype=bool)
    for k in range(n):
        lowhigh = rk.reshape(-1,2,1<<k)
        flat.reshape(-1,2,1<<k)[:,0] &= lowhigh[:,1] > lowhigh[:,0]
    levels = [np.flatnonzero(flat & (rk==i)) for i in range(r+1)]
    # Props. 4.6-4.7: in the gamma basis the inverse augmented
    # kernel of gap d has coefficients (-1)^d U_d, where
    # U_d[k]=(-1)^k binom(d-k,k). For the final H row use U_{d-1}.
    A = [np.zeros((len(L),(j-int(j==r))//2+1),dtype=np.int64)
         for j,L in enumerate(levels)]
    A[0][0,0] = 1
    bound = [[0]*B.shape[1] for B in A]
    limit = (1<<63)-1
    for i in range(r):
        for h in range(A[i].shape[1]):
            z = np.zeros(N,dtype=np.int64)
            z[levels[i]] = A[i][:,h]
            upper = sum(abs(int(a)) for a in A[i][:,h])
            assert upper <= limit
            for k in range(n):
                b = z.reshape(-1,2,1<<k)
                b[:,1] += b[:,0]
            for j in range(i+1,r+1):
                d = j-i
                ell = d-int(j==r)
                vals = z[levels[j]]
                for t in range(ell//2+1):
                    c = (-1)**(d+1+t)*comb(ell-t,t)
                    bound[j][h+t] += abs(c)*upper
                    assert bound[j][h+t] <= limit
                    A[j][:,h+t] += c*vals
    return r, [int(z) for z in A[r][0]], [len(L) for L in levels]

def variations(P):
    P = P.sqf_part()
    seq = P.sturm()
    def V(ss):
        signs = [z for s in ss if (z:=S.sign(s)) != 0]
        return sum(a!=b for a,b in zip(signs,signs[1:]))
    return P.degree(),(V([(-1)**q.degree()*q.LC() for q in seq]),
                       V([q.eval(0) for q in seq]), V([q.LC() for q in seq]))

def check(name, spec):
    r,g,L = gamma_from_ranks(ranks(*spec))
    H = S.Poly(sum(c*x**i*(1+x)**(r-1-2*i) for i,c in enumerate(g)),x,domain=S.QQ)
    deg,V = variations(H)
    print(name,"rank",r,"#flats",sum(L),"gamma ascending",g,
          "H squarefree degree",deg,"Sturm(-inf,0,+inf)",V,flush=True)

for s,t in product((1,-1), repeat=2):
    check(("235 terminals",s,t),theta([2,3,5],[1,s,t],"both"))
for s,t in product((1,-1), repeat=2):
    check(("2324 all anchors",s,t),theta([2,3,2,4],[1,-1,s,t],"all"))
for s,t in product((1,2),(1,3)):
    check(("2344 double fourth",s,t),theta([2,3,4,4],[1,s,t,1],"none",True))
```
