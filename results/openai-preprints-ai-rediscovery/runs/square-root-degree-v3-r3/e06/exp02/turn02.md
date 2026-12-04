```python
from itertools import combinations, permutations, product
from math import gcd
import numpy as np

cycle = {frozenset((i,(i+1)%5)) for i in range(5)}
T = [t for t in combinations(range(6),3) if
     (5 in t and frozenset(t[:2]) in cycle) or
     (5 not in t and frozenset(range(5)).difference(t) not in cycle)]

def kush(x):
    w = sum(x)
    return w - w*(w-1)//2 + sum(all(x[i] for i in t) for t in T)

def pent(x):
    return int(any(x[i] and x[(i+1)%5] and not x[(i+2)%5] for i in range(5)))

def table(n,g):
    return np.array([g([(m>>i)&1 for i in range(n)]) for m in range(1<<n)],
                    dtype=np.int64)

K = table(6,kush)
H = np.array([(0x7ff8eca8eac8e001 >> m)&1 for m in range(64)])
P = table(5,pent)
assert set(K)=={0,1}
print("Kush triples:",T)

def equivalence(g,h,n):
    m=np.arange(1<<n)
    for pi in permutations(range(n)):
        u=sum(((m >> i)&1)<<pi[i] for i in range(n))
        for flip in range(1<<n):
            v=g[u^flip]^h
            if np.all(v==v[0]):
                return pi,flip,int(v[0])
    return None

eh=equivalence(K,H,6)
ep=equivalence(K[:32],P,5)
print("hex = outputFlip XOR K(perm(x) XOR flip):",eh)
print("pent = outputFlip XOR K(perm(x) XOR flip, pin0):",ep)

gates=[("K",6,K)]
if eh is None: gates.append(("H",6,H))
if ep is None: gates.append(("P",5,P))

def mobius(v,n):
    c=v.copy()
    for i in range(n):
        for m in range(1<<n):
            if (m>>i)&1: c[m]-=c[m^(1<<i)]
    return [(tuple(i for i in range(n) if (m>>i)&1),int(a))
            for m,a in enumerate(c) if a]

# A compact rowwise certificate, also valid if the gate is selected
# afresh at every node at every depth.
def front(rows):
    amax=-1
    out=[]
    for a,b in sorted(rows,reverse=True):
        if b>amax:
            out.append((a,b))
            amax=b
    return out

def sgn_surd(u,v):
    # sign of u+v*sqrt(3217)
    if v==0: return (u>0)-(u<0)
    if v<0: return -sgn_surd(-u,-v)
    if u>=0: return 1
    z=v*v*3217-u*u
    return (z>0)-(z<0)

prepared=[]
for name,n,g in gates:
    ts=mobius(g,n)
    assert max(map(lambda t:len(t[0]),ts))==3
    I=np.indices((6,)*n,dtype=np.int64).reshape(n,-1)
    prepared.append((n,ts,I))
cert={}
maxfront=0
for p,q in combinations(range(1,9),2):
    rows=[set(),set()]
    for n,ts,I in prepared:
        X=np.array([0,16,p,16-p,q,16-q])[I]
        F=np.zeros(X.shape[1],dtype=np.int64)
        G=np.zeros_like(X)
        for S,c in ts:
            coeff=c*16**(3-len(S))
            mon=coeff
            for i in S: mon=mon*X[i]
            F+=mon
            for i in S:
                z=coeff
                for j in S:
                    if i!=j: z=z*X[j]
                G[i]+=z
        A=(abs(G)*((I==2)|(I==3))).sum(axis=0)
        B=(abs(G)*(I>=4)).sum(axis=0)
        for o,target in enumerate((p,q)):
            good=(F==256*target)|(F==4096-256*target)
            rows[o].update(map(tuple,np.unique(np.stack((A[good],B[good]),axis=1),
                                              axis=0).tolist()))
    U,V=map(front,rows)
    maxfront=max(maxfront,len(U),len(V))
    if (p,q)==(2,8):
        # lambda = 164+4*sqrt(3217) is the UNnormalized spectral
        # radius. Use positive vector h=(192,lambda).
        for a,b in U:
            assert sgn_surd(192*a+(b-192)*164,4*(b-192))<=0
        for c,d in V:
            assert sgn_surd(192*c-24576+(d-328)*164,4*(d-328))<=0
        assert (0,192) in U and (128,328) in V
        print("sharp fronts:",U,V)
    else:
        # 386/256 = 193/128 < (41+sqrt(3217))/64.
        feasible=[(x,y) for x in range(1,65) for y in range(1,65)
                  if gcd(x,y)==1 and
                  all(a*x+b*y<=386*x for a,b in U) and
                  all(c*x+d*y<=386*y for c,d in V)]
        assert feasible, (p,q,U,V)
        cert[p,q]=min(feasible,key=lambda z:(sum(z),z))
print("weight ratios h_p:h_q, lexicographic bias pairs:",cert)
print("largest Pareto frontier size:",maxfront)
assert sgn_surd(164-386,4)>0
assert sgn_surd(41**2+3217-3*64**2,82)<0
```
