```python
from itertools import permutations, combinations_with_replacement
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
acts = [tuple(K.index(conj(x,g)) for x in K) for g in S]
def sq(U): return np.einsum('bzy,by->bz',U[:,pre],U)
def jac(p):
    J = np.vstack((-np.eye(n,dtype=int),np.ones(n,dtype=int)))
    for j in range(n):
        np.add.at(J[:,j],T[:,j],p)
        np.add.at(J[:,j],T[j,:],p)
    return J

c = (1,2,3,4,0)
C = [E]
for _ in range(4): C.append(mul(c,C[-1]))
Cs = sorted({tuple(sorted(conj(x,g) for x in C)) for g in A})
def cact(i,g): return Cs.index(tuple(sorted(conj(x,g) for x in Cs[i])))
F = np.array([[int(g[i]==i) for g in K] for i in E])
def representation(actions):
    a = len(actions[0])
    P = np.stack([np.eye(a,dtype=int)[:,s] for s in actions])
    return P[:,:-1,:-1] - P[:,:-1,-1,None]
R4 = representation(K)
R5 = representation([tuple(cact(i,g) for i in range(6)) for g in K])

def rank(B,M):
    B=np.asarray(B,dtype=np.int64)%M
    r=0
    while B.size:
        nz=np.argwhere(B%5)
        if not len(nz):
            if M==5: break
            B,M=B//5,M//5
            continue
        i,j=nz[0]
        B[[0,i]]=B[[i,0]]
        B[:,[0,j]]=B[:,[j,0]]
        B=(B[1:,1:]-(B[1:,0,None]*B[0,None,1:])*pow(int(B[0,0]),-1,M))%M
        r+=1
    return r
def signature(u,M):
    W=F@u
    B4=(u@R4.reshape(n,-1)).reshape(4,4)-np.eye(4,dtype=int)
    B5=(u@R5.reshape(n,-1)).reshape(5,5)-np.eye(5,dtype=int)
    assert np.all((B4@W[:-1])%M==0)
    return (int(np.any(W%M)),4-rank(B4,M),5-rank(B5,M))

def solver(J):
    B=J.copy()%5
    d,n=B.shape
    P=np.eye(d,dtype=int)
    piv=[]
    for j in range(n):
        i=len(piv)
        nz=np.flatnonzero(B[i:,j])
        if not len(nz): continue
        z=i+nz[0]
        B[[i,z]]=B[[z,i]]
        P[[i,z]]=P[[z,i]]
        b=pow(int(B[i,j]),-1,5)
        B[i],P[i]=b*B[i]%5,b*P[i]%5
        v=B[:,j].copy()
        v[i]=0
        B=(B-v[:,None]*B[i])%5
        P=(P-v[:,None]*P[i])%5
        piv.append(j)
    r=len(piv)
    free=[j for j in range(n) if j not in piv]
    ker=np.zeros((len(free),n),dtype=np.int16)
    ker[:,free]=np.eye(len(free),dtype=int)
    ker[:,piv]=(-B[:r,free].T)%5
    assert np.all((ker@J.T)%5==0)
    return piv,P,ker
def span(ker,chunk=8192):
    k=len(ker)
    pw=5**np.arange(k)
    for i in range(0,5**k,chunk):
        digits=(np.arange(i,min(5**k,i+chunk))[:,None]//pw%5).astype(np.int16)
        yield digits@ker

# F sends the basis involution g to its unique fixed letter, equivariantly.
# For f=Fu, the necessary equations Fu=f and sum_g u_g g.f=f are linear.
# Sort f by S5 only; no symmetry of u is assumed.
sol=set()
tested=0
fs=Counter()
for f in combinations_with_replacement(range(5),5):
    if sum(f)%5: continue
    f=np.array(f)
    J=np.vstack((F,f[np.array(K)].T))
    piv,P,ker=solver(J)
    rhs=(P@np.tile(f,2))%5
    if np.any(rhs[len(piv):]): continue
    u0=np.zeros(n,dtype=np.int16)
    u0[piv]=rhs[:len(piv)]
    fs[len(ker)]+=1
    for V in span(ker):
        V=(V+u0)%5
        tested+=len(V)
        for i in range(5):
            V=V[(np.einsum('bi,bi->b',V[:,pre[i]],V)-V[:,i])%5==0]
        V=V[np.all((sq(V)-V)%5==0,axis=1)]
        for row in V:
            if row.any(): sol.add(tuple(map(int,row)))
todo=set(sol)
orbs=[]
while todo:
    u=np.array(min(todo))
    orb={tuple(map(int,u[list(a)])) for a in acts}
    todo-=orb
    orbs.append((u,len(orb)))
print("mod 5: feasible sorted f by fiber dimension",dict(fs),"linear-fiber vectors squared",tested,
      "nonzero idempotents with sorted f",len(sol),"all nonzero idempotents",sum(s for _,s in orbs),
      "S5 orbits",len(orbs),flush=True)

hist=Counter()
for u,sz in orbs: hist[signature(u,5)]+=sz
print("signatures (natural vector nonzero, upper natural nullity, upper six-point nullity):",
      dict(hist),flush=True)
for u,sz in orbs:
    sg=signature(u,5)
    if sg[2]<2: continue
    piv,P,ker=solver(jac(u))
    k=len(ker)
    print("compatible orbit",''.join(map(str,u)),"size",sz,"signature",sg,"lift nullity",k,flush=True)
    U=u[None,:]
    M=5
    for _ in range(3):
        if not len(U) or len(U)*5**k>200000: break
        H0=next(span(ker,5**k))%5
        ch=[]
        for start in range(0,len(U),64):
            V=U[start:start+64]
            rhs=np.column_stack((V-sq(V),-V.sum(axis=1)))
            assert np.all(rhs%M==0)
            W=(rhs//M@P.T)%5
            ok=~np.any(W[:,len(piv):],axis=1)
            if np.any(ok):
                H=np.zeros((sum(ok),n),dtype=int)
                H[:,piv]=W[ok,:len(piv)]
                ch.append((V[ok,None,:]+M*((H[:,None,:]+H0[None,:,:])%5)).reshape(-1,n))
        U=np.concatenate(ch) if ch else np.empty((0,n),dtype=int)
        M*=5
        print("  modulus",M,"lifts",len(U),end=" ",flush=True)
        if len(U)<=4000:
            sgs=[signature(v,M) for v in U]
            print("signatures",dict(Counter(sgs)),flush=True)
            U=U[[i for i,s in enumerate(sgs) if s[2]>=2]]
        else:
            print("not rank-filtered",flush=True)
```
