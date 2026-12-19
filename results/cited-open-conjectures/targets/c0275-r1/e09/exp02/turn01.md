```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
import numpy as np

# Resolve XYZ in the Pappus configuration, then add a negative and a
# positive parallel copy of A. Label order: A B C D E F X Y Z a b g.
names = "ABCDEFXYZab"
pts = [(0,0,1),(1,0,1),(3,0,1),(0,1,1),(2,1,1),(7,1,1),
       (2,1,3),(21,3,10),(19,2,7)]
n = len(names)
I = (1 << n)-1
g = n
def sg(x): return (x > 0) - (x < 0)
def parity(t):
    return (-1)**sum(x > y for i,x in enumerate(t) for y in t[i+1:])
@lru_cache(None)
def cn(t):
    a = tuple(x if x < 9 else 0 for x in t)
    if len(set(a)) != 3: return 0
    if sorted(a) == [6,7,8]: v = parity(a)
    else:
        (x,y,z),(u,vv,w),(h,j,k) = [pts[i] for i in a]
        v = sg(x*(vv*k-w*j)-y*(u*k-w*h)+z*(u*j-vv*h))
    return (-1)**t.count(9) * v
@lru_cache(None)
def cm(t):
    if len(set(t)) < 4: return 0
    if g in t:
        j = t.index(g)
        return (-1)**(3-j)*cn(t[:j]+t[j+1:])
    # Lexicographic lift: the smallest-label nonzero height cofactor wins.
    for j in sorted(range(4),key=t.__getitem__):
        v = (-1)**(3-j)*cn(t[:j]+t[j+1:])
        if v: return v
    return 0
def gp(ch,m,d):
    count = 0
    for A in combinations(range(m),d-1):
        for B in combinations(range(m),d+1):
            s = {(-1)**j*ch(A+(x,))*ch(B[:j]+B[j+1:])
                 for j,x in enumerate(B)}
            assert (1 in s) == (-1 in s), (A,B,s)
            count += 1
    return count
def cocircuits(ch,m,d):
    out = set()
    for B in combinations(range(m),d-1):
        s = [ch(B+(i,)) for i in range(m)]
        u = sum(1<<i for i,x in enumerate(s) if x)
        p = sum(1<<i for i,x in enumerate(s) if x>0)
        if u: out.update([(p,u),(p^u,u)])
    return sorted(out)
def subs(u):
    v=u
    while True:
        yield v
        if not v: break
        v=(v-1)&u
def covered(p,cc):
    z=0
    for a,s in cc:
        if p&s==a: z |= s
    return z
def mask(t): return sum(1<<i for i in t)
def label(z): return ''.join(x for i,x in enumerate(names) if z>>i&1) or "empty"

print("strong GP tests N,M:",gp(cn,n,3),gp(cm,n+1,4))
nc = cocircuits(cn,n,3)
mc = cocircuits(cm,n+1,4)
bases = [mask(t) for t in combinations(range(n),3) if cn(t)]
rk = [max((s&b).bit_count() for b in bases) for s in range(I+1)]
assert all((I^(s&I)).bit_count()==rk[I^(s&I)]==3
           for a,s in mc if a>>g)
F = sorted(p for p in subs(I) if covered(p|1<<g,mc)==I|(1<<g))
U = [p for p in F if any(p&s==a for a,s in nc)]
B = sorted(set(F)-set(U))
ui = {u:i for i,u in enumerate(U)}
cyclic = [k for k in range(I) if all(
    rk[k^(1<<i)] == rk[k] if k>>i&1 else rk[k|(1<<i)]>rk[k]
    for i in range(n))]
print("feasible, unbounded, bounded:",len(F),len(U),len(B))
print("proper cyclic flats:",[label(k) for k in cyclic])

# Exact residue-field arithmetic and transverse first derivatives.
P = 65521
weights = [2,3,5,7,11,13,17,19,23,29,31]
def rr(A,cols=None):
    A = A.copy()%P
    piv=[]
    for j in range(A.shape[1] if cols is None else cols):
        i=len(piv)
        h=np.flatnonzero(A[i:,j])
        if not len(h): continue
        k=i+int(h[0]); A[[i,k]]=A[[k,i]]
        A[i]=A[i]*pow(int(A[i,j]),-1,P)%P
        v=A[:,j].copy(); v[i]=0
        A=(A-v[:,None]*A[i])%P
        piv.append(j)
    return A,piv
def inv(A):
    d=len(A)
    R,piv=rr(np.hstack((A,np.eye(d,dtype=np.int64))),d)
    assert len(piv)==d, ("singular denominator",d)
    return R[:,d:]
def trans(A,D):
    R,piv=rr(A)
    free=sorted(set(range(len(A)))-set(piv))
    H=np.zeros((len(A),len(free)),dtype=np.int64)
    H[free,:]=np.eye(len(free),dtype=np.int64)
    H[piv,:]=-R[:len(piv),free]
    assert not np.any(A@H%P)
    return len(free),len(rr((H.T@D%P)@H%P)[1])
def gram(a,b,mon):
    return mon[np.bitwise_xor.outer(np.asarray(a,dtype=np.int64),
                                    np.asarray(b,dtype=np.int64))]
def invs(k):
    j=I^k; d=3-rk[k]; s=k.bit_count()-rk[k]
    beta=(-1)**(d-1)*sum((-1)**a.bit_count()*(3-rk[a|k]) for a in subs(j))
    mu=(-1)**s*sum((-1)**a.bit_count() for a in subs(k)
                     if a.bit_count()+rk[k^a]-rk[k]==s)
    return beta,mu

degree=0
for k in cyclic:
    j=I^k
    if j.bit_count()<=1: continue
    beta,h=invs(k)
    degree+=2*(j.bit_count()-1)*beta*h
    local=sorted({p&k for p in F})
    lu=[p for p in local if any(s&k and p&s&k==a&k for a,s in nc)]
    lb=sorted(set(local)-set(lu))
    assert len(lb)==h
    cc=[(a,s) for a,s in nc if not s&k]
    T=sorted(p for p in subs(j) if covered(p,cc)==j)
    assert all((t|v) in ui for t in T for v in local)
    witnesses={}
    shapes=Counter()
    for q in U:
        if q&k not in lb: continue
        a,s=next((a,s) for a,s in cc if q&s==a)
        L=j^s
        assert L!=j
        little=tuple(sorted({t&L for t in T}))
        assert all((a|t) in T for t in little)
        witnesses[q]=(a,L,little)
        shapes[(L.bit_count(),(q&L) not in little)]+=1
    pivot=j&-j
    pi=pivot.bit_length()-1
    tt={t:i for i,t in enumerate(T)}
    print("K",label(k),"beta,h",beta,h,"central/local(B,U)",len(T),(h,len(lu)),
          "survivors (|L|,needs interpolation):",sorted(shapes.items()),flush=True)
    for sign in [1,-1]:
        w=weights[:]
        other=1
        for i in range(n):
            if (j^pivot)>>i&1: other=other*w[i]%P
        w[pi]=sign*pow(other,-1,P)%P
        mon=np.ones(I+1,dtype=np.int64)
        for z in range(1,I+1):
            e=z&-z
            mon[z]=mon[z^e]*w[e.bit_length()-1]%P
        assert mon[j]==sign%P
        V=gram(U,U,mon)
        C=gram(T,T,mon)
        proj=gram(lb,lu,mon)@inv(gram(lu,lu,mon))%P
        localpair=(gram(lb,[q&k for q in U],mon)-
                   proj@gram(lu,[q&k for q in U],mon))%P
        # Interpolation inverse uses weights in L only.
        coeff=np.zeros((len(T),len(U)),dtype=np.int64)
        cache={}
        for q,(a,L,little) in witnesses.items():
            if L not in cache: cache[L]=inv(gram(little,little,mon))
            z=cache[L]@gram(little,[q&L],mon)%P
            coeff[[tt[a|t] for t in little],ui[q]]=z[:,0]
        for bidx,b in enumerate(lb):
            block=V[[ui[t|b] for t in T],:].copy()
            for u,c in zip(lu,proj[bidx]):
                block=(block-c*V[[ui[t|u] for t in T],:])%P
            assert np.array_equal(block,C@(coeff*localpair[bidx]%P)%P)
        def tangent(words,A):
            v=np.array(words,dtype=np.int64)
            return A*((np.bitwise_xor.outer(v,v)&pivot)!=0)
        cr=trans(C,tangent(T,C))
        ur=trans(V,tangent(U,V))
        fullnull=len(F)-len(rr(gram(F,F,mon))[1])
        print(" sign",sign,"central(null,derivRank)",cr,
              "unbounded(null,derivRank)",ur,"full null",fullnull,flush=True)
        assert cr==(beta,beta) and ur==(beta*h,beta*h) and fullnull==0
print("predicted q-degree, actual leading diagonal degree:",degree,6*len(B))
assert degree==6*len(B)
```
