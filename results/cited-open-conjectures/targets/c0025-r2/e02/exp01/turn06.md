```python
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product, permutations, combinations
from math import comb, gcd, lcm
import random
import numpy as np
from sympy import Matrix

# Rebuild the Tits group and both octagon actions in a common representation.
def dot(x,y):
    return sum(a*b for a,b in zip(x,y))
def add(x,y,k):
    return tuple(a+k*b for a,b in zip(x,y))
R = set(product((-1,1), repeat=4))
for v in [(2,0,0,0),(2,2,0,0)]:
    R.update(tuple(a*b for a,b in zip(s,p)) for s in product((-1,1),repeat=4)
             for p in permutations(v))
R = sorted(R)
ri = {v:i for i,v in enumerate(R)}
A = [(0,2,-2,0),(0,0,2,-2),(0,0,0,2),(1,-1,-1,-1)]
E = tuple(1<<j for j in range(52))
def act(M,x):
    z = 0
    while x:
        t = x & -x
        z ^= M[t.bit_length()-1]
        x -= t
    return z
def mm(P,Q):
    return tuple(act(P,c) for c in Q)
def X(a):
    cor = lambda v: tuple(8*x//dot(v,v) for x in v)
    h = Matrix([cor(b) for b in A]).T.inv()*Matrix(cor(a))
    bits = sum((int(c)%2)<<(48+j) for j,c in enumerate(h))
    cols = list(E)
    for j,b in enumerate(R):
        if b==tuple(-i for i in a):
            cols[j] ^= bits ^ (1<<ri[a])
        elif b!=a:
            p = 0
            while add(b,a,-1-p) in ri:
                p += 1
            k = 1
            while (c:=add(b,a,k)) in ri:
                if comb(p+k,k)%2:
                    cols[j] ^= 1<<ri[c]
                k += 1
    for j,b in enumerate(A):
        if (2*dot(a,b)//dot(b,b))%2:
            cols[48+j] ^= 1<<ri[a]
    assert mm(cols,cols)==E
    return tuple(cols)
U = list(map(X,A))
W = [mm(u,mm(X(tuple(-i for i in a)),u)) for a,u in zip(A,U)]
mid = [U[1],U[2],mm(W[1],mm(U[2],W[1])),mm(W[2],mm(U[1],W[2]))]
auto,todo = {E:E},[E]
for g in todo:
    for j,a in enumerate(mid):
        v,b = mm(g,a),mm(auto[g],mid[j^1])
        if v not in auto:
            auto[v]=b
            todo.append(v)
        else:
            assert auto[v]==b
u = next(g for g in todo if auto[g]==g and mm(g,g)!=E)
w = mm(W[1],W[2])
mgen = [mm(U[0],U[3]),mm(W[0],W[3]),u,mm(w,w)]
def orbit(seed):
    pts,idx = [seed],{seed:0}
    maps = [[] for _ in mgen]
    for x in pts:
        for i,s in enumerate(mgen):
            y = tuple(sorted(act(s,a) for a in x))
            if y not in idx:
                idx[y]=len(pts)
                pts.append(y)
            maps[i].append(idx[y])
    return pts,idx,[np.array(p,dtype=np.uint16) for p in maps]
v,w = 1<<ri[(2,0,0,0)],1<<ri[(1,1,1,1)]
pts,idx,pg = orbit((v,))
lines,_,lg = orbit(tuple(sorted((v,w,v^w))))
n = len(pts)
assert (n,len(lines))==(1755,2925)
line_indices = np.array([sorted(idx[(x,)] for x in z) for z in lines],dtype=np.uint16)
I = np.arange(n,dtype=np.uint16)
N = 17971200
def inv(p):
    q=np.empty_like(p)
    q[p]=np.arange(len(p),dtype=p.dtype)
    return q
def derived(parents):
    core=[inv(a)[inv(b)[a[b]]] for a,b in combinations(parents,2)]
    return core+[inv(a)[c[a]] for a in parents for c in core]
pg,lg = derived(pg),derived(lg)
for a,b in zip(pg,lg):
    assert np.array_equal(np.sort(a[line_indices],axis=1),line_indices[b])
def fixed(p,which):
    if which==0:
        return np.flatnonzero(p==I)
    return np.flatnonzero(np.all(np.sort(p[line_indices],axis=1)==line_indices,axis=1))
def order(p):
    left = set(range(len(p)))
    d=1
    while left:
        j=left.pop()
        k,s=1,int(p[j])
        while s!=j:
            left.remove(s)
            k+=1
            s=int(p[s])
        d=lcm(d,k)
    return d

rng=random.Random(236325)
def stabilizer(which):
    ag,degree = (pg,n) if which==0 else (lg,len(lines))
    trans=[None]*degree
    trans[0]=I
    Q=[0]
    for j in Q:
        for a,b in zip(pg,ag):
            k=int(b[j])
            if trans[k] is None:
                trans[k]=a[trans[j]]
                Q.append(k)
    assert len(Q)==degree
    ti=list(map(inv,trans))
    H=[I]
    hi={I.tobytes():0}
    gens=[]
    target=N//degree
    def insert(p):
        key=p.tobytes()
        if key not in hi:
            hi[key]=len(H)
            H.append(p)
            assert len(H)<=target
    for _ in range(2000):
        j=rng.randrange(degree)
        t=rng.randrange(len(ag))
        k=int(ag[t][j])
        h=ti[k][pg[t][trans[j]]]
        if h.tobytes() in hi:
            continue
        gens.append(h)
        old=len(H)
        for t in range(old):
            insert(h[H[t]])
        t=old
        while t<len(H):
            for a in gens:
                insert(a[H[t]])
            t+=1
        if len(H)==target:
            break
    assert len(H)==target
    return H,hi,gens,trans,ti

def parabolic_classes(which):
    H,hi,hgen,tr,ti=stabilizer(which)
    conj=[(s,inv(s)) for s in hgen]
    classid=[-1]*len(H)
    C=[]
    for j in range(len(H)):
        if classid[j]!=-1:
            continue
        t=len(C)
        q=[j]
        classid[j]=t
        for k in q:
            for a,b in conj:
                m=hi[a[H[k][b]].tobytes()]
                if classid[m]==-1:
                    classid[m]=t
                    q.append(m)
        C.append(q)
    remaining=set(range(len(C)))
    hc=Counter()
    for c in C:
        hc[order(H[c[0]])]+=1
    ans=[]
    while remaining:
        i=min(remaining)
        g=H[C[i][0]]
        f=fixed(g,which)
        # Actual G-fusion: moving a g-fixed object back to the base object
        # gives all H-classes in g^G intersect H.
        pre={classid[hi[ti[j][g[tr[j]]].tobytes()]] for j in f}
        assert i in pre and pre<=remaining
        remaining-=pre
        sz,rem=divmod(len(tr)*sum(len(C[h]) for h in pre),len(f))
        assert not rem and N%sz==0
        count=[0,0]
        count[which]=len(f)
        count[1-which]=len(fixed(g,1-which))
        ans.append((order(g),sz,*count))
    print("parabolic",len(tr),"H-classes",len(C),"ambient classes met",len(ans),
          "ordinary H class counts",sorted(hc.items()),flush=True)
    return ans,hc,(H,tr,ti) if which==0 else None

P,pc,(H,tr,ti)=parabolic_classes(0)
Q,qc,_=parabolic_classes(1)
assert sorted(c for c in P if c[3])==sorted(c for c in Q if c[2])
C=P+[c for c in Q if not c[2]]

# Compute centralizer and conjugacy of powers outside the parabolics, by
# G = disjoint union of tr[j] H. No assumption on the missing mass.
g=I
for trial in range(1000):
    for _ in range(9):
        g=rng.choice(pg)[g]
    if order(g)==13:
        break
assert order(g)==13 and not len(fixed(g,0)) and not len(fixed(g,1))
powers=[I]
for k in range(1,13):
    powers.append(g[powers[-1]])
base=np.array([p[0] for p in powers],dtype=np.uint16)
lookup=defaultdict(list)
for h in H:
    lookup[h[base].tobytes()].append(h)
counts=[]
for k in range(1,13):
    b=powers[k]
    dest=powers[0]
    rows=[powers[(i*k)%13] for i in range(13)]
    arr=np.array(rows).T
    ct=0
    for j,(t,u) in enumerate(zip(tr,ti)):
        key=u[arr[j]].tobytes()
        for h in lookup.get(key,()):
            f=t[h]
            ct+=int(np.array_equal(f[g],b[f]))
    counts.append(ct)
z=counts[0]
assert z and all(c in (0,z) for c in counts)
r,rem=divmod(12,sum(c!=0 for c in counts))
assert rem==0
C += [(13,N//z,0,0)]*r
assert sum(sz for _,sz,_,_ in C)==N
ambient=defaultdict(list)
for d,sz,_,_ in C:
    ambient[d].append(sz)
print("complete Tits ordinary class table (order, class sizes)",sorted(
    (d,sorted(sz)) for d,sz in ambient.items()),"13-power transporter counts",counts,flush=True)
def sieve(counts):
    return sum(sum(sorted(v)[:max(0,len(v)-counts[d])]) for d,v in ambient.items())
for i,hc in enumerate((pc,qc)):
    D=sum(c[1] for c in C if c[2+i]==0)
    print("Tits parabolic",i,"sieve",sieve(hc),"D",D,"delta",Fraction(D,N),
          "missed",[(c[0],c[1]) for c in C if c[2+i]==0],flush=True)

# Build abstract stabilizer class counts for the nonparabolic maximal
# subgroup types. No fusion or choice between outer-conjugate copies is needed
# for a sieve exclusion.
def abstract_counts(gs,N0):
    m=len(gs[0])
    e=bytes(range(m))
    def mul(p,q):
        return q.translate(p+bytes(256-m))
    def inverse(p):
        b=bytearray(m)
        for i,j in enumerate(p):
            b[j]=i
        return bytes(b)
    todo,grp=[e],{e}
    for x in todo:
        for s in gs:
            y=mul(s,x)
            if y not in grp:
                grp.add(y)
                todo.append(y)
    assert len(grp)==N0
    ct=Counter()
    conj=[(s,inverse(s)) for s in gs]
    while grp:
        x=grp.pop()
        ct[order(x)]+=1
        todo=[x]
        for x in todo:
            for s,t in conj:
                y=mul(s,mul(x,t))
                if y in grp:
                    grp.remove(y)
                    todo.append(y)
    return ct

def normalize(x):
    k=next(a for a in x if a%3)
    return tuple((a*k)%3 for a in x)
V=sorted({normalize(x) for x in product(range(3),repeat=3) if any(x)})
gs=[bytes(list(range(13,26))+list(range(13)))]
for i,j in ((0,1),(1,2),(2,0)):
    out=[]
    for dual in (False,True):
        for x in V:
            y=list(x)
            if dual:
                y[j]-=x[i]
            else:
                y[i]+=x[j]
            out.append(13*dual+V.index(normalize(y)))
    gs.append(bytes(out))
l3=abstract_counts(gs,11232)

# PΓL2(9) = Aut(A6), on F9 union {infinity}, i^2=-1.
def plus(a,b):
    return (a%3+b%3)%3+3*((a//3+b//3)%3)
def times(a,b):
    return (a%3*(b%3)-a//3*(b//3))%3+3*((a%3*(b//3)+a//3*(b%3))%3)
def pw(a,k):
    t=1
    for _ in range(k):
        t=times(t,a)
    return t
a=next(x for x in range(1,9) if pw(x,4)!=1)
a6=abstract_counts([bytes([plus(x,1) for x in range(9)]+[9]),
                    bytes([times(x,a) for x in range(9)]+[9]),
                    bytes([9]+[pw(x,7) for x in range(1,9)]+[0]),
                    bytes([pw(x,3) for x in range(9)]+[9])],1440)
l2=Counter({1:1,5:2})
for t in (12,13):
    for j in range(1,t//2+1):
        l2[t//gcd(t,j)]+=1

for name,hsize,ct in [("L3(3):2",11232,l3),("L2(25)",7800,l2),
                      ("A6.2^2",1440,a6)]:
    L=sieve(ct)
    print(name,"degree",N//hsize,"H class counts",sorted(ct.items()),"L",L,
          "lower bound",Fraction(L,N),"325L-89|G|",325*L-89*N,
          "EXCLUDED" if 325*L>=89*N else "UNRESOLVED",flush=True)
# In 5^2:4A4 the projection onto A4 and its kernel of order 100
# bound the 2-part of any element order by 2*4=8.
L=sum(sz for d,sz,_,_ in C if 1200%d or d%16==0)
print("5^2:4A4","degree",N//1200,"L",L,"lower bound",Fraction(L,N),
      "325L-89|G|",325*L-89*N,"EXCLUDED" if 325*L>=89*N else "UNRESOLVED")
```
