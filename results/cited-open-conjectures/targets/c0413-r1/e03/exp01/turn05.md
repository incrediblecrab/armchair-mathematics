```python
from itertools import permutations
from collections import Counter
import numpy as np

E = tuple(range(5))
S = list(permutations(E))
A = [g for g in S if sum(g[i]>g[j] for i in E for j in range(i+1,5))%2 == 0]
def mul(g,h): return tuple(g[i] for i in h)
def conj(x,g): return tuple(g[x[g.index(i)]] for i in E)
K = sorted({conj((0,2,1,4,3),g) for g in A})
n = len(K)
T = np.array([[K.index(conj(x,y)) for y in K] for x in K])
pre = np.argsort(T,axis=0)
acts = [np.array([K.index(conj(x,g)) for x in K]) for g in S]
def sq(U): return np.einsum('bzy,by->bz',U[:,pre],U)
def jac(p):
    J = np.vstack((-np.eye(n,dtype=int),np.ones(n,dtype=int)))
    for j in range(n):
        np.add.at(J[:,j],T[:,j],p)
        np.add.at(J[:,j],T[j,:],p)
    return J

# The rational permutation module on K is 1 + 4 + 5 + 5.
# Obtain the 4 component from the natural action on five letters, and
# the two 5 components from independent orbit-sum maps to the six Sylow-5s.
c = (1,2,3,4,0)
C = {E}
for _ in range(4): C.add(mul(c,max(C)) if False else E)
C = {E,c,mul(c,c),mul(mul(c,c),c),mul(mul(c,c),mul(c,c))}
Cs = sorted({tuple(sorted(conj(x,g) for x in C)) for g in A})
assert len(Cs)==6
def cact(i,g): return Cs.index(tuple(sorted(conj(x,g) for x in Cs[i])))
D = [g for g in A if cact(0,g)==0]
O = sorted({tuple(sorted(conj(x,g) for g in D)) for x in []})
O = sorted({tuple(sorted({conj(x,g) for g in D})) for x in K})
assert list(map(len,O)) == [5,5,5]
F = np.array([[int(g[i]==i) for g in K] for i in E])
L = np.zeros((6,3,n),dtype=int)
for i in range(6):
    g = next(g for g in A if cact(0,g)==i)
    for j,orb in enumerate(O):
        for x in orb: L[i,j,K.index(conj(x,g))]=1
# Matrices on sum-zero lattices in bases e_i - e_last.
def representation(actions):
    a = len(actions[0])
    P = np.stack([np.eye(a,dtype=int)[:,s] for s in actions])
    return P[:,:-1,:-1] - P[:,:-1,-1,None]
R4 = representation(K)
R5 = representation([tuple(cact(i,g) for i in range(6)) for g in K])

def rank_lower(B,p,M):
    # Number of nonzero Smith entries over Z/M, lower bound on rational rank
    # for any integral matrix with these residues.
    B = np.asarray(B,dtype=np.int64)%M
    r = 0
    while B.size:
        nz = np.argwhere(B%p)
        if not len(nz):
            if M==p: break
            B,M=B//p,M//p
            continue
        i,j=nz[0]
        B[[0,i]]=B[[i,0]]
        B[:,[0,j]]=B[:,[j,0]]
        B=(B[1:,1:]-(B[1:,0,None]*B[0,None,1:])*pow(int(B[0,0]),-1,M))%M
        r+=1
    return r
def signature(u,p,M):
    W4 = F @ u
    W5 = L @ u
    B4 = np.tensordot(u,R4,axes=1) - np.eye(4,dtype=int)
    B5 = np.tensordot(u,R5,axes=1) - np.eye(5,dtype=int)
    assert np.all((B4 @ W4[:-1])%M==0) and np.all((B5 @ W5[:-1])%M==0)
    return (rank_lower(W4[:,None],p,M),min(1,4-rank_lower(B4,p,M)),
            rank_lower(W5,p,M),min(2,5-rank_lower(B5,p,M)))
def types(s):
    l,h,L,H = s
    return {(i,j) for i in range(l,h+1) for j in range(L,H+1) if i+j}

# Exact sweep over the 3^14 vectors of augmentation zero. Filter individual
# coefficients before evaluating the full square, to avoid large tensors.
pows = 3**np.arange(n-1)
sol=set()
for start in range(0,3**(n-1),4096):
    V=(np.arange(start,min(start+4096,3**(n-1)))[:,None]//pows%3).astype(np.int16)
    V=np.column_stack((V,(-V.sum(axis=1)%3).astype(np.int16)))
    for i in range(5):
        V=V[(np.einsum('bi,bi->b',V[:,pre[i]],V)-V[:,i])%3==0]
    V=V[np.all((sq(V)-V)%3==0,axis=1)]
    sol.update(tuple(map(int,v)) for v in V if v.any())
todo=set(sol)
orbs=[]
while todo:
    u=np.array(min(todo))
    orb={tuple(map(int,u[a])) for a in acts}
    assert orb<=todo
    todo-=orb
    orbs.append((u,len(orb)))
tern=Counter()
for u,sz in orbs: tern[signature(u,3,3)]+=sz
tern_types=set().union(*(types(s) for s in tern))
print("mod 3: vectors tested",3**(n-1),"nonzero solutions",len(sol),"S5 orbits",len(orbs),
      "signature distribution (lower4,upper4,lower5,upper5)",dict(tern),
      "possible rational component ranks",sorted(tern_types),flush=True)

def binary_lifts(mask,depth):
    ix=np.arange(n)
    v=(mask>>ix)&1
    piv,ker={},[0]
    for j,c in enumerate(map(int,(1<<np.arange(n+1)) @ (jac(v)%2))):
        h=1<<j
        while c and (i:=c.bit_length()-1) in piv:
            a,b=piv[i]
            c,h=c^a,h^b
        if c: piv[c.bit_length()-1]=(c,h)
        else: ker += [t^h for t in ker]
    U=v[None,:]
    for k in range(1,depth):
        M=1<<k
        diff=U-sq(U)
        assert np.all(diff%M==0) and np.all(U.sum(axis=1)%M==0)
        rhs=(((diff//M)&1) @ (1<<ix)) | (((-U.sum(axis=1)//M)&1)<<n)
        h=np.zeros_like(rhs)
        for i in sorted(piv,reverse=True):
            on=(rhs>>i)&1
            rhs ^= on*piv[i][0]
            h ^= on*piv[i][1]
        ok=rhs==0
        H=(h[ok,None]^np.array(ker)).ravel()
        U=np.repeat(U[ok],len(ker),axis=0)+M*((H[:,None]>>ix)&1)
    return U
for mask in [0x7f7,0x1573,0x28c,0x9]:
    U=binary_lifts(mask,10)
    bins=np.unique(U%64,axis=0)
    hist=Counter(signature(u,2,64) for u in bins)
    print("binary mask",hex(mask),"mod-64 balls from mod-1024",len(bins),
          "signatures",dict(hist),"cross-prime viable balls",
          sum(v for s,v in hist.items() if types(s)&tern_types),flush=True)
```

