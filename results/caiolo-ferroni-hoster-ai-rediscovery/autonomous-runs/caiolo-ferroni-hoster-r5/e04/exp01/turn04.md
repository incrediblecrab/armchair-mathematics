```python
# Independently audit both depth-four minimum-gap examples: use all modular
# pairs to build the cuts, then the defining incidence inverse, not EL labels.
import numpy as np
import sympy as sp
from scipy.sparse import csr_matrix
from itertools import combinations
from math import comb

examples = [
    (3, [(3089,785), (145,1125,5032), (4042,4372,6853), (6176,25988)],
     (556,119764,1797823,3830433,680812)),
    (4, [(7184,784), (1832,7274,8387), (11878,16720,19081),
         (11436,12305,36099)], (414,169641,4474284,18729423,11382556))
]

def flats(R):
    a = np.arange(len(R), dtype=np.int32)
    cl = a.copy()
    for i in range((len(R)-1).bit_length()):
        b = 1 << i
        cl |= (R[a|b] == R).astype(np.int32)*b
    return a[cl == a], cl

def upward(c):
    c = c.copy()
    for i in range((len(c)-1).bit_length()):
        b = 1 << i
        v = c.reshape(-1,2*b)
        v[:,b:] |= v[:,:b]
    return c

def close(R,f,gen):
    assert set(gen) <= set(map(int,f))
    assert all((u&v) not in (u,v) for u,v in combinations(gen,2))
    c = np.zeros(len(R), bool)
    c[list(gen)] = True
    c = upward(c)
    while True:
        cf = f[c[f]]
        add = np.zeros(len(R), bool)
        for j,u in enumerate(cf):
            v = cf[:j]
            meet = u&v
            modular = R[u]+R[v] == R[meet]+R[u|v]
            add[meet[modular]] = True
        if not np.any(add & ~c):
            break
        c = upward(c|add)
    cf = f[c[f]]
    minimal = tuple(int(u) for u in cf if np.sum((cf&u)==cf)==1)
    assert len(minimal) > 1
    return c, minimal

def rank_axioms(R):
    n = (len(R)-1).bit_length()
    a = np.arange(len(R),dtype=np.int32)
    assert R[0]==0
    for i in range(n):
        d = R[a|(1<<i)]-R
        assert d.min()>=0 and d.max()<=1
        for j in range(n):
            assert np.all(d >= d[a|(1<<j)])

def absmax(a):
    return int(np.abs(a).max())

def defining_H(R,f):
    # Z[j,k] is containment from rank k to rank j. Let
    # B[i,k](u) = sum_{s<=u, rank(s)=i} H_{0s} mu(s,u), rank(u)=k.
    # B[i,i]=H_i and B[i,j]=-sum_{k<j} Z[j,k] B[i,k].
    # In H_{0t}=sum_{s<t} H_{0s} lambda_st/(x-1), the contribution
    # of Z[j,k] B[i,k] is (-1)^(j-i) (x^(k-i)-x^(j-i))/(x-1).
    # Thus the following computes the defining inverse over Z[x].
    r = int(R[-1])
    ff = [f[R[f]==k] for k in range(r+1)]
    B = {(0,0):np.ones((1,1), dtype=np.int64)}
    bound = 0
    for j in range(1,r+1):
        H = np.zeros((len(ff[j]),j), np.int64)
        for i in range(j):
            B[i,j] = np.zeros((len(ff[j]),max(i,1)),np.int64)
        for k in range(j):
            u,v = ff[k],ff[j]
            # Bound peak dense temporary size, independent of rank sizes.
            row,col = [],[]
            for b in range(0,len(v),96):
                a,z = np.nonzero((v[b:b+96,None]&u[None,:])==u)
                row.append(a+b); col.append(z)
            row,col = np.concatenate(row),np.concatenate(col)
            Z = csr_matrix((np.ones(len(row),dtype=np.int64),(row,col)),
                           shape=(len(v),len(u)))
            maxrow = int(np.diff(Z.indptr).max())
            for i in range(k+1):
                old = B[i,k]
                bound = max(bound,maxrow*absmax(old))
                assert bound < 2**62
                A = Z @ old
                m = absmax(A)
                bound = max(bound,absmax(B[i,j])+m)
                assert bound < 2**62
                B[i,j] -= A
                sign = (-1)**(j-i+1)
                for power in range(k-i,j-i):
                    dest = H[:,power:power+A.shape[1]]
                    bound = max(bound,absmax(dest)+m)
                    assert bound < 2**62
                    dest += sign*A
        assert np.all(H==H[:,::-1]) and H.min()>=0
        B[j,j] = H
    return tuple(map(int,B[r,r][0])),bound

x = sp.Symbol("x")
def sturm(a):
    p = sp.Poly.from_list(a[::-1],x,domain=sp.QQ).sqf_part()
    seq = p.sturm()
    def V(ss):
        ss = [z for z in ss if z]
        return sum(a!=b for a,b in zip(ss,ss[1:]))
    return (p.degree(), (V([sp.sign(q.LC())*(-1)**q.degree() for q in seq]),
                         V([sp.sign(q.eval(0)) for q in seq]),
                         V([sp.sign(q.LC()) for q in seq])))

for s,path,expected in examples:
    n0 = 9+s
    R = np.array([min(3,(u&15).bit_count())+min(3,((u>>4)&15).bit_count())+
                  min(s,(u>>8).bit_count()) for u in range(1<<n0)],dtype=np.int8)
    for depth,gen in enumerate(path,1):
        f,cl = flats(R)
        c,key = close(R,f,gen)
        prev = (1<<(n0+depth-1))-(1<<n0)
        print("s/depth",s,depth,"generators",gen,
              "previous bits in each generator",tuple((u&prev)>>n0 for u in gen),
              "cut size",int(c[f].sum()),"minimal ranks",
              tuple(sorted(map(int,R[list(key)]))),flush=True)
        R = np.concatenate((R,R+(~c[cl]).astype(np.int8)))
        rank_axioms(R)
    f,_ = flats(R)
    h,bound = defining_H(R,f)
    deg = len(h)-1
    g = []
    for j in range(1+deg//2):
        g.append(h[j]-sum(a*comb(deg-2*i,j-i) for i,a in enumerate(g)))
    assert tuple(g)==expected
    print("INDEPENDENT DEFINITIONS AUDIT: s",s,"flats",len(f),"H ascending",h,
          "G ascending",g,"Sturm(H)",sturm(h),"Sturm(G)",sturm(g),
          "largest certified arithmetic bound",bound,flush=True)
```
