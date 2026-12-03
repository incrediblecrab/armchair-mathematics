```python
from math import gcd
from functools import reduce
from itertools import combinations
import networkx as nx
import numpy as np
import sympy as sp

names = r"""I?LT]^u}W I@UmfZr~_ Isiu^AX{? I]l}fbaBw IMl~fQipW IMd~fQiJW IMk|fRFx_ IMl~fQiDw IMl^fRFz? Ikl~FaNl_ IMl~fRFi_ IKk}fRF\_ IKl\fRF\_ IMd~fRFj_ IMl~fRFsO IMl~fRFho IKl~fRFTo IMl~fRDhg IMlne^gVG IMl~E^gUg I]dne]kV?""".split()
eye = np.eye(10,dtype=int)

# Split by sign, S=S_+-S_-. The full stationarity equations imply
# (S_+^2)_ii=p*w_i. For every a>=0, x_+^2 <= (R/(R+a))^2*(x+a)^2
# on spec(S), where R=2/3 by Wilf. Optimizing a=w_i*d_i/R gives
# p <= R^2*d_i/(R^2+w_i*d_i). Thus a crossing requires
# d_i > (4/9)/(1-w_i), simultaneously for all i. Use rational tangents
# at w_i=0 and 1/4 to obtain a polyhedral outer approximation.
def primitive(q):
    d = reduce(gcd,q,0)
    return tuple(i//d for i in q)

def clip(V,H,h):
    if not V:
        return [],H
    h = tuple(map(int,h))
    f = [sum(a*b for a,b in zip(h,v)) for v,M in V]
    lo = [k for k,s in enumerate(f) if s<0]
    if not lo:
        return V,H
    hi = [k for k,s in enumerate(f) if s>0]
    bit = 1<<len(H)
    out = [(v,M|(bit if f[i]==0 else 0)) for i,(v,M) in enumerate(V) if f[i]>=0]
    if not hi:
        return out,H+[h]
    incidence = [0]*len(H)
    for k,(v,m) in enumerate(V):
        while m:
            b = m&-m
            incidence[b.bit_length()-1] |= 1<<k
            m ^= b
    for i in lo:
        v,m = V[i]
        for j in hi:
            w,o = V[j]
            shared = m&o
            if shared.bit_count()<8:
                continue
            # A segment is an edge iff its endpoints are the only vertices
            # on their smallest common face (valid for nonsimple vertices).
            u = shared
            on = None
            while u:
                b = u&-u
                s = incidence[b.bit_length()-1]
                on = s if on is None else on&s
                if on.bit_count()==2:
                    break
                u ^= b
            if on is None or on.bit_count()!=2:
                continue
            q = primitive(tuple(f[j]*a-f[i]*b for a,b in zip(v,w)))
            out.append((q,shared|bit))
    return out,H+[h]

def outer(A):
    V = [(tuple(map(int,eye[i])),1023^(1<<i)) for i in range(10)]
    H = [tuple(map(int,row)) for row in eye]
    for a,b in [(0,1),(1,4)]:
        for i in sorted(range(10),key=lambda j:sum(A[j])):
            # 9(b-a)^2*d_i >= 4[b(b-2a)+b^2*w_i]
            h = 9*(b-a)**2*A[i]-4*b*(b-2*a)-4*b*b*eye[i]
            V,H = clip(V,H,h)
    return V,H

Q,G = 1024,64
def grid(V):
    return np.array([[(Q*x+sum(v)-1)//sum(v) for x in v] for v,_ in V],dtype=np.int64)

def gram(A,w):
    r = np.sqrt(w)
    lam,U = np.linalg.eigh((r[:,None]*A)*r)
    Z = np.rint(G*(U*np.sqrt(np.maximum(0,-lam)))/r[:,None]).astype(np.int64)
    K = (G*G*A+Z@Z.T)**2
    return K

def check(V,A):
    if not V:
        return True,0,0
    P = grid(V)
    w = np.mean(P,axis=0)+0.01
    w /= sum(w)
    K = gram(A,w)
    assert (Q+10)**2*int(K.max())*9 < 2**63
    # All K_ij and weights nonnegative. Upper rounding of vertex weights
    # gives an integer upper bound for every polarized quadratic value.
    B = 0
    for k in range(0,len(V),150):
        B = max(B,int(((P[k:k+150]@K)@P.T).max()))
    return 9*B <= 4*Q**2*G**4, B, Q**2*G**4

for name in names:
    A = nx.to_numpy_array(nx.from_graph6_bytes(name.encode()),nodelist=range(10),dtype=np.int64)
    V,H = outer(A)
    ok,B,D = check(V,A)
    print(name,"stationarity polytope vertices",len(V),"Gram closed",ok,
          "rational p upper",str(sp.Rational(B,D)) if D else "empty",flush=True)

    if name=="I@UmfZr~_":
        x = sp.Symbol("x",real=True)
        b = sp.Matrix([184,8,8,184,184,184,184,13,13,x])
        N = sum(b)
        d = sp.Matrix(A.tolist())*b
        gaps = [sp.expand(9*d[i]*(N-b[i])-4*N**2) for i in range(10)]
        feasible = sp.reduce_inequalities([x>0]+[v>0 for v in gaps],x)
        print("identically rank-deficient fiber: necessary region",feasible,flush=True)
        for k in (1,2,3):
            hit = next((I for I in combinations(range(10),k)
                        if sp.reduce_inequalities([x>0]+[gaps[i]>0 for i in I],x)==False),None)
            if hit is not None:
                print("fiber exclusion cells and integer polynomials",[(i,gaps[i]) for i in hit],flush=True)
                break
```
