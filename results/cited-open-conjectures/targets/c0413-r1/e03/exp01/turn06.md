```python
from itertools import permutations, product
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
D = [g for g in A if cact(0,g)==0]
O = sorted({tuple(sorted({conj(x,g) for g in D})) for x in K})
F = np.array([[int(g[i]==i) for g in K] for i in E])
L = np.zeros((6,3,n),dtype=int)
for i in range(6):
    g = next(g for g in A if cact(0,g)==i)
    for j,orb in enumerate(O):
        for x in orb: L[i,j,K.index(conj(x,g))]=1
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
        nz=np.argwhere(B%3)
        if not len(nz):
            if M==3: break
            B,M=B//3,M//3
            continue
        i,j=nz[0]
        B[[0,i]]=B[[i,0]]
        B[:,[0,j]]=B[:,[j,0]]
        B=(B[1:,1:]-(B[1:,0,None]*B[0,None,1:])*pow(int(B[0,0]),-1,M))%M
        r+=1
    return r
def types(u,M):
    W4,W5=F@u,L@u
    B4,B5=u@R4.reshape(n,-1),u@R5.reshape(n,-1)
    B4=B4.reshape(4,4)-np.eye(4,dtype=int)
    B5=B5.reshape(5,5)-np.eye(5,dtype=int)
    assert np.all((B4@W4[:-1])%M==0) and np.all((B5@W5[:-1])%M==0)
    if rank(B5,M)>3: return ()
    return tuple(i for i in [0,1] if (i or not np.any(W4%M)) and (not i or rank(B4,M)<4))

def diff_basis(act):
    seen=set()
    cols=[]
    for i in range(n):
        if i not in seen:
            seen.add(i)
            j=act[i]
            while j!=i:
                seen.add(j)
                b=np.zeros(n,dtype=int)
                b[i],b[j]=-1,1
                cols.append(b)
                j=act[j]
    return np.array(cols).T if cols else np.empty((n,0),dtype=int)
bases=[diff_basis(a) for a in acts]
masks=[0x7f7,0x1573,0x28c,0x9]
binstabs={}
for mask in masks:
    I=[i for i in range(n) if (mask>>i)&1]
    orbit={sum(1<<a[i] for i in I) for a in acts}
    binstabs[mask]=[{j for j,a in enumerate(acts) if all(((m>>i)^(m>>a[i]))&1==0 for i in range(n))} for m in orbit]

def viable(p,M,stab):
    typ=types(p,M)
    if not typ: return ()
    J=jac(p)
    forced={j for j in stab if np.array_equal(p,p[list(acts[j])]) and rank(J@bases[j],M)==bases[j].shape[1]}
    return tuple(hex(m) for m in masks if int(m!=0x1573) in typ and any(forced<=h for h in binstabs[m]))

def solver(J):
    B=J.copy()%3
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
        b=pow(int(B[i,j]),-1,3)
        B[i],P[i]=b*B[i]%3,b*P[i]%3
        v=B[:,j].copy()
        v[i]=0
        B=(B-v[:,None]*B[i])%3
        P=(P-v[:,None]*P[i])%3
        piv.append(j)
    r=len(piv)
    free=[j for j in range(n) if j not in piv]
    ker=np.zeros((3**len(free),n),dtype=int)
    for i,j in enumerate(free): ker[:,j]=np.arange(len(ker))//(3**i)%3
    ker[:,piv]=(-ker[:,free]@B[:r,free].T)%3
    assert np.all((ker@J.T)%3==0)
    return piv,P,ker

pows=3**np.arange(n-1)
sol=set()
for start in range(0,3**(n-1),8192):
    V=(np.arange(start,min(start+8192,3**(n-1)))[:,None]//pows%3).astype(np.int16)
    V=np.column_stack((V,(-V.sum(axis=1)%3).astype(np.int16)))
    for i in range(5):
        V=V[(np.einsum('bi,bi->b',V[:,pre[i]],V)-V[:,i])%3==0]
    V=V[np.all((sq(V)-V)%3==0,axis=1)]
    sol.update(tuple(map(int,v)) for v in V if v.any())
todo=set(sol)
while todo:
    u=np.array(min(todo))
    orb={tuple(map(int,u[list(a)])) for a in acts}
    assert orb<=todo
    todo-=orb
    stab=[j for j,a in enumerate(acts) if np.array_equal(u,u[list(a)])]
    piv,P,ker=solver(jac(u))
    U=u[None,:]
    M=3
    counts=[1]
    while M<729 and len(U) and len(U)*len(ker)<=300000:
        children=[]
        for start in range(0,len(U),256):
            V=U[start:start+256]
            rhs=np.column_stack((V-sq(V),-V.sum(axis=1)))
            assert np.all(rhs%M==0)
            W=(rhs//M@P.T)%3
            ok=~np.any(W[:,len(piv):],axis=1)
            if np.any(ok):
                H=np.zeros((sum(ok),n),dtype=int)
                H[:,piv]=W[ok,:len(piv)]
                children.append((V[ok,None,:]+M*((H[:,None,:]+ker[None,:,:])%3)).reshape(-1,n))
        U=np.concatenate(children) if children else np.empty((0,n),dtype=int)
        M*=3
        counts.append(len(U))
    print("ternary representative",''.join(map(str,u)),"orbit size",len(orb),"kernel size",len(ker),
          "lift counts from mod 3",counts,flush=True)
    for m in [3,9,27,81]:
        if not len(U) or m>M: break
        bins={tuple(map(int,p)) for p in U%m}
        if len(bins)>1200: break
        hist=Counter()
        while bins:
            p=np.array(min(bins))
            orbit={tuple(map(int,p[list(acts[j])])) for j in stab}
            assert orbit<=bins
            bins-=orbit
            hist[viable(p,m,stab)]+=len(orbit)
        print("  projected modulus",m,"balls by compatible binary reps",dict(hist),flush=True)
        if not any(hist): break
```
