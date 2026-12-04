```python
from itertools import permutations, product, combinations
from collections import Counter, defaultdict
from functools import lru_cache
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import connected_components

def mul(x,y):
    r=0
    while y:
        if y&1:r^=x
        x=(x<<1)^(11 if x&4 else 0);y>>=1
    return r
def pw(x,n):
    r=1
    for _ in range(n):r=mul(r,x)
    return r
def mob(a,b,c,d,e):
    return tuple(mul(n,pw(h,6)) if h else 8 for n,h in
                 [(mul(a,pw(x,e))^b,mul(c,pw(x,e))^d) for x in range(8)]+[(a,c)])
L={mob(a,b,c,d,e) for a,b,c,d in product(range(8),repeat=4)
   if mul(a,d)!=mul(b,c) for e in (1,2,4)}
def parity(q):
    return sum(a>b for i,a in enumerate(q) for b in q[i+1:])%2
lab={}; rep=[[],[]]
for p in permutations(range(9)):
    if p not in lab:
        s=parity(p); idx=len(rep[s]); rep[s].append(p)
        for l in L:lab[tuple(p[i] for i in l)]=idx
assert len(lab)==362880 and all(len(a)==120 for a in rep)

I=tuple(range(16)); J=tuple(range(9))
def K(u,v,b):return tuple((mul(u,x%8)^v)+8*((x//8)^b) for x in I)
trans={(u,v,b):K(u,v,b) for u in range(1,8) for v in range(8) for b in range(2)}
@lru_cache(None)
def norm(P):
    x=P[0]%8; y=next(a%8 for a in P if a%8!=x)
    u=pw(x^y,6); h=trans[u,mul(u,x),P[0]//8]
    return tuple(h[a] for a in P),h
@lru_cache(None)
def rest(P):return tuple(i for i in I if i not in P)
@lru_cache(None)
def sig(P):return parity(rest(P)+P)
def arcs(P):
    S=rest(P)
    for i,a in enumerate(P):
        for b in P[i+1:]+S:
            t=tuple(b if x==a else a if x==b else x for x in I)
            Q,h=norm(tuple(t[x] for x in P)); R=rest(Q)
            q=tuple(R.index(h[t[x]]) for x in S)
            yield Q,q
@lru_cache(None)
def amap(q,s):
    return np.array([lab[tuple(q[x] for x in p)] for p in rep[s]],dtype=np.int32)
def edge(P,Q,q):
    # Return the odd row labels at P in the order of the even phase variables at Q.
    a=amap(q,1^sig(P));assert parity(q)^sig(P)^1==sig(Q)
    return np.argsort(a).astype(np.int32)
core=sorted({norm(tuple(z for i in range(3) for z in (v[i]+8*b[i],v[i]+8*(1-b[i])))+
                  (v[3]+8*b[3],))[0]
             for v in permutations(range(8),4) for b in product(range(2),repeat=4)})
assert len(core)==240
ci={P:i for i,P in enumerate(core)}
def analyze(C,name):
    nbr=defaultdict(list)
    for i,P in enumerate(C):
        aa=list(arcs(P)); assert len(aa)==84
        for Q,q in aa:nbr[Q].append((i,q))
    inn=set(C)
    print(name,'core',len(C),'internal arc multiplicities',
          sorted(Counter(len(nbr[P]) for P in C).items()),'exterior degrees',
          sorted(Counter(len(a) for Q,a in nbr.items() if Q not in inn).items()),flush=True)
    # A two-core-neighbor exterior column covers two exact odd rows. Find all
    # row sums which remove such columns modulo two by equal endpoint weights.
    E=[];F=[]
    for Q,ar in nbr.items():
        if Q in inn or len(ar)!=2:continue
        (i,q),(j,r)=ar
        E.append(i*120+edge(C[i],Q,q));F.append(j*120+edge(C[j],Q,r))
    N=120*len(C)
    if E:
        a=np.concatenate(E); b=np.concatenate(F)
        n,cl=connected_components(coo_matrix((np.ones(len(a),dtype=bool),(a,b)),shape=(N,N)),
                                  directed=False)
    else:n,cl=N,np.arange(N)
    print('two-endpoint components: size -> number',
          sorted(Counter(np.bincount(cl)).items()),flush=True)
    if n>30000:return
    # Express each selected column's covered component parities as a bitset.
    # Eliminate the one-choice equation for each placement by taking differences.
    bits=[1<<i for i in range(n)]
    def encode(v):
        x=0
        for k in v:x^=bits[k]
        return x
    rhs=encode(cl); piv={}
    def red(x,add):
        while x:
            k=x.bit_length()-1
            if k not in piv:
                if add:piv[k]=x
                break
            x^=piv[k]
        return x
    for Q,ar in nbr.items():
        if Q not in inn and len(ar)==2:continue
        terms=[cl[120*i+edge(C[i],Q,q)] for i,q in ar]
        if Q in inn:
            i=C.index(Q)
            for x,y in combinations(J,2):
                q=list(J);q[x],q[y]=q[y],q[x]
                terms.append(cl[120*i+amap(tuple(q),sig(Q))])
        V=[encode(v) for v in zip(*terms)]
        rhs^=V[0]
        for x in V[1:]:red(x^V[0],True)
    residual=red(rhs,False)
    print('exact mod-2 rank after endpoint identifications',len(piv),'of',n,
          'augmented rank',len(piv)+bool(residual),flush=True)

analyze(core,'all vertically paired triples plus singleton')
# A smaller exact-row subsystem: hold the four pair labels fixed up to AGL(1,8),
# but allow arbitrary orientations and choices of the singleton's abscissa.
small=[P for P in core if tuple(x%8 for x in P[:6:2])==(0,1,2)]
analyze(small,'normalized triple 0,1,2')
```
