```python
from itertools import permutations, product, combinations_with_replacement
from math import comb
from functools import lru_cache
import numpy as np
from scipy.optimize import linprog

# Audit the apparent turn-8 hit against its actual turn-1 masks.
reps=[(609,262),(101,274),(353,14),(201,518),(293,138),(117,258),(603,128)]
def rot(x,k,n):
    return ((x<<k)|(x>>(n-k)))&((1<<n)-1)
rows=[(rot(a,k,11),rot(b,k,11)) for a,b in reps for k in range(11)]
assert all((a&d)|(b&c) for j,(a,b) in enumerate(rows) for c,d in rows[:j])
q=[sum(b.bit_count()==r for a,b in rows) for r in range(4)]
print("actual (q0,q1,q2,q3)",q,"turn-8 input was (0,11,33,11)",
      "best subset numerators /128",
      [sum(2*max(0,7-2*r+s)*v for r,v in enumerate(q))-128*s for s in (-1,1)],
      flush=True)

# Delsarte packing bound for the outstanding pure profile: m rows of type
# (5 positive,2 negative). Pair orbits T are 3x3 joint sign tables.
# h[T] = (number of ordered pairs in orbit T)/m. Thus h[diag]=1,
# h[T]=h[T^transpose], sum h=m, h>=0. Only conflicting pairs occur.
# Every joint kernel made by averaging a Gram matrix over coordinates
# gives the necessary PSD constraint sum_T h[T] K[T] >= 0.
def C(n,k):
    return comb(n,k) if 0<=k<=n else 0
def tables(n):
    g=(5,2,n-7)
    ret=[tuple(np.diag(g).ravel())]
    for a,b,c,d in product(range(6),range(3),range(3),range(3)):
        if not b+c: continue
        t=(a,b,5-a-b,c,d,2-c-d,5-a-c,2-b-d,n-14+a+b+c+d)
        if min(t)<0: continue
        if t<=tuple(np.reshape(t,(3,3)).T.ravel()):
            ret.append(t)
    return np.array(ret).reshape(-1,3,3)

# Use products of alternating color-pattern indicators on disjoint tuples
# of two or three coordinates. For a column colored I on the left and J
# on the right, contraction over its positions gives det((z_ij)_{I,J}).
# Products are evaluated with falling factorials rather than powers,
# since the tuples use distinct positions. Omitted |I|! and sampling
# denominators depend only on the common block shape, not its entry.
double=[(0,1),(0,2),(1,2)]
triple=(0,1,2)
@lru_cache(None)
def terms(I,J):
    v=[]
    for perm in permutations(range(len(J))):
        inv=sum(x>y for i,x in enumerate(perm) for y in perm[i+1:])
        v.append((tuple(3*a+J[k] for a,k in zip(I,perm)),(-1)**inv))
    return v

@lru_cache(None)
def polynomial(X,Y):
    if not X: return {(0,)*9:1}
    out={}
    for e,v in polynomial(X[:-1],Y[:-1]).items():
        for indices,c in terms(X[-1],Y[-1]):
            u=list(e)
            for i in indices: u[i]+=1
            u=tuple(u)
            out[u]=out.get(u,0)+c*v
    return {e:v for e,v in out.items() if v}

def kernels(T,n):
    U=T.reshape(-1,9)
    @lru_cache(None)
    def fall(i,e):
        if not e: return np.ones(len(T),dtype=np.int64)
        return fall(i,e-1)*(U[:,i]-e+1)
    @lru_cache(None)
    def mono(e):
        v=np.ones(len(T),dtype=np.int64)
        for i,p in enumerate(e):
            if p: v*=fall(i,p)
        return v
    def entry(X,Y):
        return sum(c*mono(e) for e,c in polynomial(X,Y).items())
    blocks=[]
    for s in range(3):
        for t in range(8-2*s):
            if not t+s: continue
            words=[]
            for z in combinations_with_replacement(double,t):
                X=(triple,)*s+z
                if all(sum(j in col for col in X)<=g for j,g in enumerate((5,2,n-7))):
                    words.append(X)
            if not words: continue
            k=len(words)
            H=np.empty((k,k,len(T)),float)
            for i,X in enumerate(words):
                for j in range(i+1):
                    Y=words[j]
                    H[i,j]=H[j,i]=(entry(X,Y)+entry(Y,X))/2
            D=np.sqrt(np.diag(H[:,:,0]))
            assert (D>0).all()
            blocks.append(H/(D[:,None,None]*D[None,:,None]))
    return blocks

def bound(n):
    T=tables(n); Hs=kernels(T,n)
    cons=[]; rhs=[]
    def add(a,b):
        cons.append(a[1:]); rhs.append(b-a[0])
    # Condition on a uniformly chosen row as pivot. Each 3-block point
    # layer is covered at most once; transpose-paired types split evenly.
    g=(5,2,n-7)
    for K in product(*(range(v+1) for v in g)):
        def cover(T):
            z=np.ones(len(T))
            for j,(v,k) in enumerate(zip(g,K)):
                z*=np.array([C(v-int(a+b),k-int(b))/C(v,k)
                             for a,b in T[:,j,:2]])
            return z
        add((cover(T)+cover(T.transpose(0,2,1)))/2,1.)
    for H in Hs:
        for i in range(len(H)):
            add(-H[i,i],0.)
    status="iteration limit"
    for it in range(70):
        res=linprog(-np.ones(len(T)-1),A_ub=np.array(cons),b_ub=rhs,
                    bounds=(0,None),method="highs")
        assert res.success,res.message
        ub=1-res.fun
        if ub<53-1e-6:
            status="numerical exclusion"; break
        h=np.r_[1.,res.x]
        ncut=0
        for H in Hs:
            E,V=np.linalg.eigh(H@h)
            for j in np.flatnonzero(E < -1e-7):
                v=V[:,j]
                add(-np.einsum("i,ijt,j->t",v,H,v),0.)
                ncut+=1
        if not ncut:
            status="PSD relaxation feasible"; break
    print("n",n,"pair classes",len(T),"blocks",len(Hs),"iterations",it+1,
          "numerical upper",round(ub,6),status,flush=True)

for n in [20,21,22,23,24,25,26,27,28,29]:
    bound(n)
```
