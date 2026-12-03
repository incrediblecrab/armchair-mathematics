```python
from collections import Counter, deque
from fractions import Fraction as F
from itertools import product
from math import gcd, lcm, prod
from random import Random
import numpy as np

# Keep BOTH independent voltage solutions from turn 4. Test every
# linear combination, including zero; do not assume one is the cover.
M = np.array([[0,0,0,0],[0,1,2,3],[0,2,3,1],[0,3,1,2]], dtype=np.uint8)
sq = np.array([0,1,3,2], dtype=np.uint8)
I = np.eye(6,dtype=np.uint8)
bits = 4**np.arange(6)
V = np.array([v for v in product(range(4),repeat=6) if any(v)
              and next(x for x in v if x)==1 and sum(map(bool,v))%2==0],dtype=np.uint8)
def mul(A,B):
    return np.bitwise_xor.reduce(M[A[:,:,None],B[None,:,:]],axis=1)
def adj(A):
    return sq[A.T]
code = np.full(4096,-1,dtype=int)
for c in [1,2,3]:
    code[M[c,V]@bits] = np.arange(693)
vecids = np.arange(4096)
vecs = ((vecids[:,None] >> (2*np.arange(6))) & 3).astype(np.uint8)
maps = np.empty((693,4096),dtype=np.uint16)
for j,v in enumerate(V):
    dot = np.bitwise_xor.reduce(M[vecs,sq[v]],axis=1)
    maps[j] = vecids ^ (M[dot[:,None],v]@bits)
def generators(i):
    vs = [I[j]^I[j+1] for j in range(i,5)]
    vs += [I[i]^M[2,I[i+1]], I[i]^I[i+1]^I[i+2]^I[i+3]]
    return [int(code[v@bits]) for v in vs]

gs = generators(0)
P = code[maps[gs][:,V@bits]]
roots = np.where((np.count_nonzero(V,axis=1)==2) |
                 ((np.count_nonzero(V,axis=1)==6) &
                  (np.sum((V==2).astype(int)+2*(V==3),axis=1)%3==0)))[0]
def key(v):
    return np.sort(v).astype("<u2").tobytes()
seen={key(roots)}; todo=deque([roots])
while todo:
    b=todo.popleft()
    for p in P:
        k=key(p[b])
        if k not in seen:
            seen.add(k); todo.append(np.frombuffer(k,dtype="<u2"))
assert len(seen)==1408
keys=sorted(seen)
index={k:i for i,k in enumerate(keys)}
blocks=np.stack([np.frombuffer(k,dtype="<u2") for k in keys])
Q=np.array([[index[key(p[b])] for b in blocks] for p in P])
N=len(blocks); ng=len(gs); idN=np.arange(N)
q=Q.tolist()
tree=set(); visited={0}; todo=deque([0])
while todo:
    b=todo.popleft()
    for j in range(ng):
        c=q[j][b]
        if c not in visited:
            visited.add(c); todo.append(c); tree.add((j,min(b,c)))
assert len(visited)==N
var=[[0]*N for _ in gs]; nv=0
for j in range(ng):
    for b,c in enumerate(q[j]):
        if b<c and (j,b) not in tree:
            var[j][b]=var[j][c]=1<<nv; nv+=1
words={gs[0]:()}; todo=deque(words)
while todo:
    a=todo.popleft()
    for j,p in enumerate(P):
        b=int(p[a])
        if b not in words:
            words[b]=words[a]+(j,); todo.append(b)
assert len(words)==693
rw={a:w[::-1]+(0,)+w for a,w in words.items()}
def cancel(w):
    s=[]
    for j in w:
        if s and s[-1]==j: s.pop()
        else: s.append(j)
    return tuple(s)
rels={cancel((j,)+rw[a]) for j,a in enumerate(gs)}
for a,w in rw.items():
    for j in range(ng):
        rels.add(cancel((j,)+w+(j,)+rw[int(P[j,a])]))
rels.discard(())
rels=sorted(rels,key=lambda w:(len(w),w))
basis={}
def constrain(w,b):
    v=0; start=b
    for j in w:
        v^=var[j][b]; b=q[j][b]
    assert b==start
    while v:
        k=v.bit_length()-1
        if k not in basis:
            basis[k]=v; break
        v^=basis[k]
rng=Random(3510)
for full in (False,True):
    for w in rels:
        if len(basis)==nv-2: break
        for b in (range(N) if full else rng.sample(range(N),128)):
            constrain(w,b)
free=sorted(set(range(nv))-set(basis))
assert len(free)==2
signs=np.zeros((ng,N),dtype=np.uint8)
for i,f in enumerate(free):
    x=1<<f
    for k,row in sorted(basis.items()):
        if (row&x).bit_count()%2: x|=1<<k
    signs|=np.array([[bool(x&v) for v in vv] for vv in var],dtype=np.uint8)<<i
def basic_word(w):
    p=idN; s=np.zeros(N,dtype=np.uint8)
    for j in w:
        s^=signs[j,p]; p=Q[j,p]
    return p,s
rp=np.empty((693,N),dtype=np.int32); rs=np.empty((693,N),dtype=np.uint8)
for a,w in rw.items():
    rp[a],rs[a]=basic_word(w)
for j,a in enumerate(gs):
    assert np.array_equal(rp[a],Q[j]) and np.array_equal(rs[a],signs[j])
for a in range(693):
    for j in range(ng):
        b=P[j,a]; u=rp[a,Q[j]]
        assert np.array_equal(Q[j,u],rp[b])
        assert np.array_equal(signs[j]^rs[a,Q[j]]^signs[j,u],rs[b])
print("Full verified voltage solution space: dimension",len(free),flush=True)

# Factor every SU matrix into projective root transvections without GAP:
# reduce its first two columns, then use an exact SU4(2) transversal.
sm={a:maps[a].tolist() for i in range(3) for a in generators(i)}
def vector_transversal(i):
    e=4**i; W={e:()}; todo=deque([e]); gens=generators(i)
    while todo:
        b=todo.popleft()
        for a in gens:
            c=sm[a][b]
            if c not in W:
                W[c]=W[b]+(a,); todo.append(c)
    return W
vecword=[vector_transversal(i) for i in range(2)]
e4=tuple(4**i for i in range(2,6))
last={e4:()}; todo=deque([e4]); gg=generators(2)
while todo:
    b=todo.popleft()
    for a in gg:
        c=tuple(sm[a][t] for t in b)
        if c not in last:
            last[c]=last[b]+(a,); todo.append(c)
assert len(last)==25920
def factor(U):
    cols=U.T@bits; out=[]
    for i,W in enumerate(vecword):
        for a in reversed(W[int(cols[i])]):
            cols=maps[a,cols]; out.append(a)
    for a in reversed(last[tuple(cols[2:])]):
        cols=maps[a,cols]; out.append(a)
    assert np.array_equal(cols,bits)
    return out[::-1]

def pmul(a,b):
    t=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            t[i+j]^=int(M[x,y])
    return tuple(t)
def divides(b,a):
    a=list(a)
    for i in range(len(a)-len(b),-1,-1):
        c=a[i+len(b)-1]
        for j,y in enumerate(b):
            a[i+j]^=int(M[c,y])
    return not any(a)
irrs=[]
for d in range(1,6):
    for c in product(range(4),repeat=d):
        h=c+(1,)
        if c[0] and not any(len(f)-1<=d//2 and divides(f,h) for f in irrs):
            irrs.append(h)
species=[]
for h in irrs:
    dual=tuple(int(M[int(sq[c]),h[0]]) for c in reversed(h))
    if h<=dual:
        pair=(h,) if h==dual else (h,dual)
        d=(len(h)-1)*len(pair)
        if d<=6: species.append((pair,d))
def partitions(n,lo=1):
    if n==0: yield ()
    for i in range(lo,n+1):
        for r in partitions(n-i,i):
            yield (i,)+r
def types(n,start=0):
    if not n: yield []
    for i in range(start,len(species)):
        pair,d=species[i]
        for k in range(1,n//d+1):
            for lam in partitions(k):
                for rest in types(n-d*k,i+1):
                    yield [(pair,d,lam)]+rest
def rep(typ):
    det=1; off=0; C=F(1); A=np.zeros_like(I)
    for pair,d,lam in typ:
        C*=2**(d*sum(sum(k>=i for k in lam)**2 for i in range(1,max(lam)+1)))
        for m in Counter(lam).values():
            for j in range(1,m+1):
                C*=1-F((-1)**(d*j),2**(d*j))
        for h in pair:
            for k in lam:
                power=(1,)
                for j in range(k):
                    power=pmul(power,h)
                det=int(M[det,power[0]])
                n=len(power)-1
                A[off+1:off+n,off:off+n-1]=np.eye(n-1,dtype=np.uint8)
                A[off:off+n,off+n-1]=power[:-1]
                off+=n
    assert off==6 and C.denominator==1
    return det,A,C.numerator

herm=[]
for i in range(6):
    for j in range(i+1):
        for c in ([1] if i==j else [1,2]):
            J=np.zeros_like(I); J[i,j]=c; J[j,i]=sq[c]; herm.append(J)
rg=np.random.default_rng(1408)
def unitary_model(A):
    piv={}; null=[]
    for i,J in enumerate(herm):
        y=int.from_bytes((mul(mul(adj(A),J),A)^J).tobytes(),"little")
        v=1<<i
        while y and y.bit_length() in piv:
            yy,vv=piv[y.bit_length()]; y^=yy; v^=vv
        if y: piv[y.bit_length()]=(y,v)
        else:
            null.append(np.bitwise_xor.reduce([herm[j] for j in range(36) if v>>j&1]))
    for _ in range(2048):
        mask=rg.integers(0,2,size=len(null))
        if not any(mask): continue
        J=np.bitwise_xor.reduce([v for v,m in zip(null,mask) if m])
        B=I.copy()
        for i in range(6):
            gram=mul(mul(adj(B),J),B)
            k=next((k for k in range(i,6) if gram[k,k]),None)
            if k is None:
                nz=np.argwhere(np.triu(gram[i:,i:],1))
                if not len(nz): break
                x,y=map(lambda z:int(z)+i,nz[0])
                for c in (1,2):
                    t=M[c,gram[x,y]]
                    if t!=sq[t]:
                        B[:,x]^=M[c,B[:,y]]; break
                k=x
            B[:,[i,k]]=B[:,[k,i]]
            coeff=mul(mul(adj(B[:,i:i+1]),J),B[:,i+1:])[0]
            B[:,i+1:]^=M[B[:,i,None],coeff[None,:]]
        else:
            U=mul(mul(adj(B),J),mul(A,B))
            assert np.array_equal(mul(adj(U),U),I)
            return U
    raise RuntimeError("no nondegenerate invariant form found")

def cycles(p,s):
    seen=bytearray(len(p)); result=Counter()
    for a in range(len(p)):
        if seen[a]: continue
        b=a; k=t=0
        while not seen[b]:
            seen[b]=1; k+=1; t^=int(s[b]); b=int(p[b])
        result[k,t]+=1
    return result
outer=np.diag(np.array([2,1,1,1,1,1],dtype=np.uint8))
op=code[mul(V,outer.T)@bits]
H=18393661440; G=64561751654400
mass=[Counter() for _ in range(4)]
z693=np.zeros(693,dtype=np.uint8)
nt=0
for typ in types(6):
    det,A,C=rep(typ)
    if det!=1: continue
    U=unitary_model(A); word=factor(U); nt+=1
    for j in range(3):
        p=idN; s=np.zeros(N,dtype=np.uint8)
        for a in word:
            s^=rs[a,p]; p=rp[a,p]
        u=code[mul(V,U.T)@bits]
        assert np.array_equal(np.array([index[key(u[b])] for b in blocks]),p)
        uc=cycles(u,z693); bc=cycles(p,s)
        for choice in range(4):
            for shift in range(2):
                typc=Counter({1:1})
                for (k,_),v in uc.items(): typc[k]+=v
                for (k,t),v in bc.items():
                    flip=(((t&choice).bit_count()+shift*k)%2)
                    typc[k*(1+flip)]+=v*(2-flip)
                assert sum(k*v for k,v in typc.items())==3510
                mass[choice][tuple(sorted(typc.items()))]+=F(1,2*C)
        word=[int(op[a]) for a in word]
        U=mul(mul(outer,U),adj(outer))
print("Exhaustive GU conjugacy types of determinant 1:",nt,flush=True)
for choice,hm in enumerate(mass):
    assert sum(hm.values())==1 and all((H*w).denominator==1 for w in hm.values())
    dist=Counter()
    bad=[]
    for shape,w in hm.items():
        fixed=dict(shape)[1]
        m=lcm(*(k for k,v in shape))
        # Double-count (fixed point, group element of given cycle shape).
        # Every cyclic generator of such an element has that same shape.
        phi=sum(gcd(i,m)==1 for i in range(1,m+1))
        n=G*w/fixed
        if (n/phi).denominator!=1:
            bad.append((m,fixed,n,phi))
        dist[fixed]+=w/fixed
    dist[0]=1-sum(dist.values())
    D=dist[0]*G
    print("choice",choice,"impossible cycle-shape counts",len(bad),
          "example",bad[:1],"D22",D,"delta22",dist[0],flush=True)
    if bad: continue
    print("325D22-89|Fi22|",325*D-89*G)
    # Fi23: the 3510 commuting neighbors already give a lower bound.
    L23=sum(w*F(a,1+a) for a,w in dist.items())
    print("L23",L23,"L23-89/325",L23-F(89,325))
    # Fi24': its Fi23 stabilizer acts on the 31671 commuting neighbors.
    # Applying fixed-point double counting once more gives the lower
    # bound E_{2.Fi22}[1/(2+a+2s)]. Here a is Fi22's 3510-point fix
    # count, and 2s counts individual fixed noncommuting neighbors of
    # the Fi23 basepoint. Transitivity on that suborbit gives E[s]=1/2.
    lam=F(2,15)
    L24=sum(w*min(F(1,2+a+2*s)+lam*s for s in range(5))
            for a,w in dist.items())-lam/2
    print("L24",L24,"L24-89/325",L24-F(89,325),flush=True)
```
