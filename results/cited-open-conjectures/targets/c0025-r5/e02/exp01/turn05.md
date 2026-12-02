```python
from collections import Counter, defaultdict, deque
from fractions import Fraction
from itertools import combinations, product
from math import comb, prod
from random import Random
import numpy as np

# Self-contained: no files from earlier runs are needed.
G = 2**24 * prod(2**i-1 for i in (2,6,8,12))
H = 2**16 * prod(2**i-1 for i in (2,4,6,8))
assert G == 69888*H
axes = [tuple(2*s if j==i else 0 for j in range(4))
        for s in (1,-1) for i in range(4)]
short = axes + list(product((-1,1), repeat=4))
long = [tuple(a if j==i else b if j==k else 0 for j in range(4))
        for i,k in combinations(range(4),2) for a,b in product((-2,2),repeat=2)]
roots = set(short+long)
idx = {s:i for i,s in enumerate(short)}
axis, half = axes[3], (1,-1,-1,-1)
simple = [(0,2,-2,0),(0,0,2,-2),axis,half]
def add(x,y,t=1): return tuple(a+t*b for a,b in zip(x,y))
def neg(x): return tuple(-a for a in x)
def dot(x,y): return sum(a*b for a,b in zip(x,y))
def pair(x,y): return 2*dot(x,y)//dot(y,y)
def lin(m,v):
    y=0
    while v:
        a=v&-v
        y ^= m[a.bit_length()-1]
        v-=a
    return y
def mul(m,n): return tuple(lin(m,x) for x in n)
def eye(d): return tuple(1<<i for i in range(d))
def rank(cols):
    piv={}
    for v in cols:
        while v:
            i=v.bit_length()
            if i not in piv:
                piv[i]=v
                break
            v ^= piv[i]
    return len(piv)
def xtab(m):
    t=[0]
    for v in m: t += [a^v for a in t]
    return t
def act(m,x):
    y=np.zeros_like(x)
    for i in range(0,len(m),8):
        t=np.asarray(xtab(m[i:i+8]), dtype=np.uint32)
        y ^= t[(x>>i)&(len(t)-1)]
    return y
def chevy(r):
    m=list(eye(26))
    for j,s in enumerate(short):
        if s==neg(r):
            m[j] ^= (1<<idx[r]) | ((pair(half,r)%2)<<24) | ((pair(axis,r)%2)<<25)
        else:
            p=0
            while add(s,r,-p-1) in roots: p+=1
            k=1
            while add(s,r,k) in roots:
                if comb(p+k,k)%2: m[j] ^= 1<<idx[add(s,r,k)]
                k+=1
    for j,h in enumerate((axis,half)):
        if pair(r,h)%2: m[24+j] ^= 1<<idx[r]
    return tuple(m)
X={r:chevy(r) for r in roots}
def signed(rr): return [r1 for r in rr for r1 in (r,neg(r))]
def orbit(gens,start,limit):
    seen=np.zeros(limit,dtype=bool)
    front=np.array([start],dtype=np.uint32)
    seen[front]=True
    while len(front):
        new=np.unique(np.concatenate([act(m,front) for m in gens]))
        front=new[~seen[new]]
        seen[front]=True
    return np.flatnonzero(seen).astype(np.uint32)
omega=orbit([X[r] for r in signed(simple)],1<<24,1<<26)
assert len(omega)==69888

# The exceptional graph automorphism exchanges simple roots in reverse order.
graph={}
todo=deque(zip(simple,reversed(simple)))
while todo:
    r,t=todo.popleft()
    if r in graph:
        assert graph[r]==t
        continue
    graph[r]=t
    for a,b in zip(simple,reversed(simple)):
        todo.append((add(r,a,-pair(r,a)),add(t,b,-pair(t,b))))
assert set(graph)==roots and all(graph[graph[r]]==r for r in roots)

br=signed([(2,-2,0,0),*simple[:3]])
bg=[X[r] for r in br]
dual=[X[graph[r]] for r in br]
unit=eye(8)
nat=[tuple(x&255 for x in m[:8]) for m in bg]
assert all(m[24]==1<<24 for m in bg)
def sp(x,y): return ((((x>>4)|((x&15)<<4))&y).bit_count()&1)
def tv(v): return tuple(x^(v if sp(x,v) else 0) for x in unit)
j=nat.index(tv(8))
lift={8:(bg[j],dual[j])}
todo=deque([8])
while todo:
    v=todo.popleft()
    for a,b,c in zip(nat,bg,dual):
        w=lin(a,v)
        if w not in lift:
            lift[w]=(mul(b,mul(lift[v][0],b)),mul(c,mul(lift[v][1],c)))
            todo.append(w)
assert len(lift)==255
assert all(tuple(x&255 for x in m[:8])==tv(v) for v,(m,_) in lift.items())

def pmul(p,q): return lin([p<<i for i in range(q.bit_length())],q)
def pmod(p,q):
    while p.bit_length()>=q.bit_length(): p ^= q<<(p.bit_length()-q.bit_length())
    return p
def ppow(p,k):
    v=1
    for _ in range(k): v=pmul(v,p)
    return v
def deg(p): return p.bit_length()-1
def recip(p): return int(format(p,'b')[::-1],2)
irreducibles=[]
for p in range(3,512,2):
    if all(pmod(p,t)!=0 for t in irreducibles if 2*deg(t)<=deg(p)):
        irreducibles.append(p)
families=[(p,) if p==recip(p) else (p,recip(p))
          for p in irreducibles if p<=recip(p)]
def parts(n,hi):
    if not n: yield ()
    for k in range(min(n,hi),0,-1):
        for s in parts(n-k,k): yield (k,)+s
def types(n,start=0):
    if n==0: yield ()
    for i in range(start,len(families)):
        fam=families[i]
        w=len(fam)*deg(fam[0])
        for k in range(1,n//w+1):
            for ls in parts(k,k):
                if fam==(3,) and any(ls.count(v)%2 for v in set(ls) if v%2):
                    continue
                for rest in types(n-k*w,i+1):
                    yield tuple((p,ls) for p in fam)+rest
def blocks(t):
    out=[]
    j=0
    for p,ls in t:
        for k in ls:
            a=ppow(p,k)
            out.append((j,deg(a),a,p))
            j+=deg(a)
    return out
def canonical(bl):
    m=[]
    for j,d,a,p in bl:
        m += [1<<(j+i+1) for i in range(d-1)] + [(a^(1<<d))<<j]
    return tuple(m)
def cgl(t):
    v=Fraction(1)
    for p,ls in t:
        q=1<<deg(p)
        v*=q**sum(sum(k>=i for k in ls)**2 for i in range(1,ls[0]+1))
        for k in set(ls):
            for j in range(1,ls.count(k)+1): v*=1-Fraction(1,q**j)
    assert v.denominator==1
    return int(v)

pairs=list(combinations(range(8),2))
def gram(v):
    a=[0]*8
    for k,(i,j) in enumerate(pairs):
        if v>>k&1:
            a[i] |= 1<<j
            a[j] |= 1<<i
    return a
def pull(a,v):
    z=mul(gram(v),a)
    return sum(((z[i]&a[j]).bit_count()%2)<<k for k,(i,j) in enumerate(pairs))
def altkernel(m):
    piv={}
    for i,j in pairs:
        row=0
        for k,(a,b) in enumerate(pairs):
            val=((m[i]>>a & m[j]>>b) ^ (m[i]>>b & m[j]>>a)) & 1
            row |= (val^((i,j)==(a,b)))<<k
        while row:
            b=row.bit_length()-1
            if b not in piv:
                piv[b]=row
                break
            row^=piv[b]
    null=[]
    for i in range(28):
        if i not in piv:
            v=1<<i
            for b in sorted(piv): v |= ((piv[b]&v).bit_count()%2)<<b
            null.append(v)
    return null
def normalized(m,v):
    g=gram(v)
    def b(x,y): return (lin(g,x)&y).bit_count()&1
    space=list(unit)
    e,f=[],[]
    while space:
        u=space.pop(0)
        z=space.pop(next(i for i,w in enumerate(space) if b(u,w)))
        e.append(u); f.append(z)
        space=[w^(z if b(w,u) else 0)^(u if b(w,z) else 0) for w in space]
    base=e+f
    inv={z:i for i,z in enumerate(xtab(base))}
    return tuple(inv[lin(m,w)] for w in base)

# Generators of the full module automorphism group: block diagonal units
# and elementary off-diagonal homomorphisms. Block Gaussian elimination
# with a unit pivot on a longest remaining summand proves generation.
def form_actions(bl,m,ker):
    free=[(v&-v).bit_length()-1 for v in ker]
    actions=set()
    for i,(start,d,poly,p) in enumerate(bl):
        for j,(at,e,target,p1) in enumerate(bl):
            if p!=p1: continue
            if i==j:
                images=[v for v in range(1,1<<d) if pmod(v,p)]
            else:
                images=[(target//1 if False else ppow(p,max(0,(e-d)//deg(p))))<<k
                        for k in range(min(d,e))]
            for v in images:
                a=list(unit)
                for k in range(d):
                    val=v<<at
                    if i==j: a[start+k]=val
                    else: a[start+k]^=val
                    v=pmod(v<<1,target)
                assert mul(m,a)==mul(a,m) and rank(a)==8
                cols=[]
                for b in ker:
                    w=pull(a,b)
                    c=sum(((w>>q)&1)<<k for k,q in enumerate(free))
                    assert lin(ker,c)==w
                    cols.append(c)
                if tuple(cols)!=eye(len(ker)): actions.add(tuple(cols))
    return list(actions)
def form_orbits(ker,aa):
    n=1<<len(ker)
    if n<=4096:
        maps=[xtab(a) for a in aa]
        seen=bytearray(n)
        for v in range(n):
            if seen[v]: continue
            seen[v]=1
            orbit=[v]
            for x in orbit:
                for a in maps:
                    y=a[x]
                    if not seen[y]:
                        seen[y]=1
                        orbit.append(y)
            yield lin(ker,v),len(orbit)
    else:
        allv=np.arange(n,dtype=np.uint32)
        maps=[act(a,allv) for a in aa]
        seen=np.zeros(n,dtype=bool)
        for v in range(n):
            if seen[v]: continue
            front=np.array([v],dtype=np.uint32)
            seen[v]=True
            size=1
            while len(front) and maps:
                new=np.unique(np.concatenate([a[front] for a in maps]))
                front=new[~seen[new]]
                seen[front]=True
                size+=len(front)
            yield lin(ker,v),size

def lifted(m):
    cur=list(m)
    word,done=[],[]
    for i in (0,4,1,5,2,6,3,7):
        a,b=cur[i],unit[i]
        if a!=b:
            if sp(a,b):
                step=[a^b]
            else:
                c=next(z for z in range(1,256) if sp(a,z) and sp(b,z)
                       and all(not sp(a^z,u) for u in done))
                step=[a^c,c^b]
            for v in step: cur=[x^(v if sp(x,v) else 0) for x in cur]
            word+=step
        done.append(b)
        assert cur[i]==b
    assert tuple(cur)==unit
    a=b=eye(26)
    for v in word:
        a=mul(a,lift[v][0])
        b=mul(b,lift[v][1])
    assert tuple(x&255 for x in a[:8])==m
    return a,b

hist=Counter()
companion=defaultdict(list)
num_classes=0
def account(m,n):
    global num_classes
    num_classes+=1
    a,b=lifted(m)
    f=int(np.count_nonzero(act(a,omega)==omega))
    d=int(np.count_nonzero(act(b,omega)==omega))
    assert f>0
    hist[f]+=n
    if not d:
        z=m
        o=1
        while z!=unit:
            z=mul(z,m)
            o+=1
            assert o<=255
        sig=[]
        u=v=eye(26)
        for k in range(1,o+1):
            u,v=mul(a,u),mul(b,v)
            if o%k==0 and k<o:
                sig.append((rank([x^(1<<i) for i,x in enumerate(u)]),
                            rank([x^(1<<i) for i,x in enumerate(v)])))
        companion[o,f,tuple(sig)].append(n)

for t in types(8):
    bl=blocks(t)
    m=canonical(bl)
    r=rank([a^b for a,b in zip(m,unit)])
    if not r:
        account(unit,1)
    elif r==1:
        account(tv(8),255)
    else:
        ker=altkernel(m)
        c=cgl(t)
        for form,size in form_orbits(ker,form_actions(bl,m,ker)):
            if rank(gram(form))==8:
                assert H*size%c==0
                account(normalized(m,form),H*size//c)
assert sum(hist.values())==H
def certificate(n,h,hist):
    assert sum(hist.values())==h and min(hist)>0
    hit=n*sum(Fraction(k,f) for f,k in hist.items())
    assert hit.denominator==1
    D=n*h-int(hit)
    return D,Fraction(D,n*h),325*D-89*n*h
D,delta,margin=certificate(len(omega),H,hist)
print("G, H, degree, H class count:",G,H,len(omega),num_classes)
print("Stabilizer histogram:",sorted(hist.items()))
print("F4 result: D, delta, signed margin:",D,delta,margin,flush=True)
total=0
for (o,f,sig),ns in sorted(companion.items()):
    z,rem=divmod(len(omega)*sum(ns),f)
    assert not rem
    total+=z
    print("Missing class" if len(ns)==1 else "Missing class bin",
          "(order, companion fixed points, power ranks, number of companion stabilizer classes, parent size):",
          o,f,sig,len(ns),z)
print("Missing both F4 subsystem actions:",D-total,flush=True)

# Independent Tits control. The graph-fixed root elements and folded Weyl
# elements act on the orbit of a two-space in the same Chevalley module.
def weyl(r): return mul(X[r],mul(X[neg(r)],X[r]))
n1,n2,n3,n4=map(weyl,simple)
s,t=simple[1:3]
ree=[mul(X[simple[0]],X[simple[3]]),mul(X[s],mul(X[t],X[add(s,t)])),
     mul(n1,n4),mul(mul(n2,n3),mul(n2,n3))]
assert all(mul(a,a)==eye(26) for a in (ree[0],ree[2],ree[3]))
v,w=1<<idx[axes[0]],1<<idx[(1,1,1,1)]
start=tuple(sorted((v,w,v^w)))
spaces=[start]
ids={start:0}
perms=[[] for _ in ree]
for space in spaces:
    for m,p in zip(ree,perms):
        dest=tuple(sorted(lin(m,y) for y in space))
        if dest not in ids:
            ids[dest]=len(spaces)
            spaces.append(dest)
            assert len(spaces)<=2925
        p.append(ids[dest])
assert len(spaces)==2925
ps=[np.array(p,dtype=np.uint16) for p in perms]
ident=np.arange(2925,dtype=np.uint16)
def inv(p):
    z=np.empty_like(p)
    z[p]=ident
    return z
rng=Random(2925)
def word():
    z=ident
    for _ in range(rng.randrange(12,65)): z=ps[rng.randrange(4)][z]
    return z
# Commutators belong to the simple derived subgroup. Certify the order
# of the subgroup they generate by the orbit and its computed stabilizer.
kg=[]
trans=[None]*2925
for attempt in range(20):
    a,b=word(),word()
    kg.append(a[b[inv(a)[inv(b)]]])
    trans=[None]*2925
    trans[0]=ident
    orb=[0]
    for x in orb:
        for g in kg:
            y=int(g[x])
            if trans[y] is None:
                trans[y]=g[trans[x]]
                orb.append(y)
    if len(orb)==2925: break
assert len(orb)==2925
def subgroup(gens):
    seen={ident.tobytes()}
    elements=[ident]
    for x in elements:
        for g in gens:
            y=g[x]
            k=y.tobytes()
            if k not in seen:
                seen.add(k); elements.append(y)
                assert len(seen)<=6144
    return seen,elements
pg=[]
seen,elements=subgroup(pg)
for x in orb:
    for g in kg:
        y=int(g[x])
        p=inv(trans[y])[g[trans[x]]]
        assert p[0]==0
        if p.tobytes() not in seen:
            pg.append(p)
            seen,elements=subgroup(pg)
    if len(elements)==6144: break
assert len(elements)==6144
control=Counter(int(np.count_nonzero(p==ident)) for p in elements)
print("Tits degree, stabilizer size, histogram:",len(orb),len(elements),sorted(control.items()))
res=certificate(2925,6144,control)
assert res==(4921344,Fraction(89,325),0)
print("Tits result: D, delta, signed margin:",*res)
```
