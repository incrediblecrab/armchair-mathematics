```python
from collections import Counter, defaultdict, deque
from fractions import Fraction
from itertools import combinations
from math import gcd, lcm
from random import Random
from sympy.combinatorics import Permutation, PermutationGroup

# Finish the McL order-spectrum exclusions using the previously measured
# rational rows. An extension by a 2-group preserves the odd part of
# element orders on taking the quotient.
N = 898128000
mc = [(1,N,1),(2,40320,1),(3,972,1),(3,29160,1),(4,96,1),(5,25,1),
      (5,750,1),(6,36,1),(6,360,1),(7,14,2),(8,8,1),(9,27,2),
      (10,30,1),(11,11,2),(12,12,1),(14,14,2),(15,30,2),(30,30,2)]
assert sum(N//c*s for d,c,s in mc)==N
for label,absent in [("U3(5) inside previously enumerated U3(5):2",{9,11,14,15,30}),
                     ("M22, either embedding",{9,12,14,15,30}),
                     ("L3(4):2, any outer type",{9,11,15,30}),
                     ("2^4:A7",{9,11,15,30})]:
    D=sum(N//c*s for d,c,s in mc if d in absent)
    print("McL /",label,"orders missed",sorted(absent),"D >=",D,"delta >=",
          Fraction(D,N),"margin >=",325*D-89*N,flush=True)

def tab(p):
    return p+bytes(range(len(p),256))
def inverse(p):
    q=bytearray(len(p))
    for i,j in enumerate(p):
        q[j]=i
    return bytes(q)
def cycles(p):
    seen=bytearray(len(p))
    cs=[]
    for j in range(len(p)):
        if not seen[j]:
            c=[]
            while not seen[j]:
                seen[j]=1
                c.append(j)
                j=p[j]
            cs.append(c)
    return cs
def power(cs,e):
    y=bytearray(sum(map(len,cs)))
    for c in cs:
        d=len(c)
        for j,k in enumerate(c):
            y[k]=c[(j+e)%d]
    return bytes(y)
def closure(gs,limit):
    I=bytes(range(len(gs[0])))
    V={I}
    q=deque([I])
    ts=[tab(g) for g in gs]
    while q:
        p=q.popleft()
        for t in ts:
            x=p.translate(t)
            if x not in V:
                V.add(x)
                if len(V)>limit:
                    return None
                q.append(x)
    return V

# U3(3) on isotropic lines for x*z^3+y*y^3+z*x^3=0.
q=3
A=[[((x%3+y%3)%3)+3*((x//3+y//3)%3) for y in range(9)] for x in range(9)]
M=[[((x%3*(y%3)-x//3*(y//3))%3)+3*((x%3*(y//3)+x//3*(y%3))%3)
    for y in range(9)] for x in range(9)]
def pw(x,n):
    if not x:
        return int(n==0)
    y=1
    for _ in range(n%8):
        y=M[y][x]
    return y
neg=[v.index(0) for v in A]
F=[pw(x,3) for x in range(9)]
def canon(v):
    u=pw(next(x for x in v if x),-1)
    return tuple(M[u][x] for x in v)
lines=[(1,i,j) for i in range(9) for j in range(9)]+[(0,1,j) for j in range(9)]+[(0,0,1)]
lines=[(x,y,z) for x,y,z in lines if A[A[M[F[x]][z]][M[F[y]][y]]][M[F[z]][x]]==0]
ix={v:i for i,v in enumerate(lines)}
assert len(lines)==28
def perm(fun):
    return bytes(ix[canon(fun(*v))] for v in lines)
ug=[]
for a in (1,3):
    b=M[neg[M[a][F[a]]]][2]
    ug.append(perm(lambda x,y,z:(A[A[x][M[neg[F[a]]][y]]][M[b][z]],A[y][M[a][z]],z)))
t=next(i for i in range(1,9) if pw(i,4)!=1)
ug+= [perm(lambda x,y,z:(M[t][x],M[pw(t,2)][y],M[pw(t,-3)][z])),
      perm(lambda x,y,z:(z,neg[y],x))]
U=closure(ug,6048)
assert U and len(U)==6048
byorder=defaultdict(list)
for x in sorted(U):
    byorder[lcm(*map(len,cycles(x)))].append(x)
assert len(byorder[2])==63
rng=Random(1701)
for _ in range(20000):
    a,b=rng.choice(byorder[2]),rng.choice(byorder[3])
    if lcm(*map(len,cycles(a.translate(tab(b)))))==7:
        L=closure([a,b],168)
        if L and len(L)==168:
            break
else:
    raise ArithmeticError("No subgroup of order 168 found")
# Construct the two nontrivial suborbits for the Hall-Janko graph.
I28=bytes(range(28))
cos={}
reps=[]
for x in [I28]+sorted(U):
    if x not in cos:
        tx=tab(x)
        for h in L:
            cos[h.translate(tx)]=len(reps)
        reps.append(x)
assert len(reps)==36 and len(cos)==6048
invlist=byorder[2]
invix={v:i for i,v in enumerate(invlist)}
def induce(g):
    tg=tab(g)
    gi=inverse(g)
    return bytes([0]+[1+cos[x.translate(tg)] for x in reps]+
                 [37+invix[gi.translate(tab(x)).translate(tg)] for x in invlist])
mg=[induce(g) for g in ug]
n=100
I=bytes(range(n))
full=(1<<n)-1
def bits(w):
    while w:
        b=w&-w
        yield b.bit_length()-1
        w^=b
def orbital_options(left,right,target):
    todo={tuple(sorted((i,j))) for i in left for j in right if i!=j}
    orbs=[]
    while todo:
        seed=min(todo)
        todo.remove(seed)
        edges=[seed]
        for i,j in edges:
            for g in mg:
                e=tuple(sorted((g[i],g[j])))
                if e in todo:
                    todo.remove(e)
                    edges.append(e)
        d=sum(left[0] in e for e in edges)
        orbs.append((d,edges))
    options=[(0,[])]
    for d,edges in orbs:
        options += [(a+d,s+[edges]) for a,s in options if a+d<=target]
    return [[e for orb in s for e in orb] for a,s in options if a==target]
X=list(range(1,37))
Y=list(range(37,100))
ox,oxy,oy=(orbital_options(X,X,14),orbital_options(X,Y,21),orbital_options(Y,Y,24))
print("Hall-Janko orbital choices",len(ox),len(oxy),len(oy),flush=True)

def isaut(p,adj):
    return all(sum(1<<p[j] for j in bits(w))==adj[p[i]] for i,w in enumerate(adj))
def mover(adj,cells):
    while True:
        old=len(cells)
        for A,B in sorted(cells,key=lambda t:t[0].bit_count()):
            nxt=[]
            for X,Y in cells:
                if X.bit_count()==1:
                    if (adj[X.bit_length()-1]&A).bit_count() != (adj[Y.bit_length()-1]&B).bit_count():
                        return None
                    nxt.append((X,Y))
                else:
                    L,R=defaultdict(int),defaultdict(int)
                    for x in bits(X):
                        L[(adj[x]&A).bit_count()] |= 1<<x
                    for y in bits(Y):
                        R[(adj[y]&B).bit_count()] |= 1<<y
                    if L.keys()!=R.keys() or any(v.bit_count()!=R[k].bit_count() for k,v in L.items()):
                        return None
                    nxt.extend((v,R[k]) for k,v in L.items())
            cells=nxt
            if len(cells)==n:
                p=bytearray(n)
                for x,y in cells:
                    p[x.bit_length()-1]=y.bit_length()-1
                return bytes(p) if isaut(p,adj) else None
        if len(cells)==old:
            break
    _,j=min((X.bit_count(),j) for j,(X,Y) in enumerate(cells) if X.bit_count()>1)
    X,Y=cells[j]
    b=X&-X
    for y in bits(Y):
        c=1<<y
        ans=mover(adj,cells[:j]+[(b,c),(X^b,Y^c)]+cells[j+1:])
        if ans is not None:
            return ans
    return None

def build():
    for xx in ox:
        for xy in oxy:
            for yy in oy:
                adj=[0]*n
                for i,j in [(0,i) for i in X]+xx+xy+yy:
                    adj[i]|=1<<j
                    adj[j]|=1<<i
                if not all((adj[i]&adj[j]).bit_count()==(14 if adj[i]>>j&1 else 12)
                           for i,j in combinations(range(n),2)):
                    continue
                s=mover(adj,[(1,2),(full^1,full^2)])
                if s is None:
                    continue
                gs=[]
                K=PermutationGroup([Permutation(list(I))])
                for g in mg+[inverse(s).translate(tab(h)).translate(tab(s)) for h in mg]:
                    z=Permutation(list(g))
                    if not K.contains(z):
                        gs.append(z)
                        K=PermutationGroup(gs)
                if K.order()==604800 and K.is_transitive():
                    return [bytes(z.array_form) for z in gs],adj
    raise ArithmeticError("No rank-three group of order 604800 found")
gs,adj=build()
print("J2 generators on 0..99, bytes.fromhex:",[g.hex() for g in gs],flush=True)

N=604800
remaining=closure(gs,N)
assert remaining and len(remaining)==N
tabs=[tab(g) for g in gs]
igs=[inverse(g) for g in gs]
idx={}
classes=[]
while remaining:
    x=remaining.pop()
    j=len(classes)
    q=deque([x])
    idx[x]=j
    size=0
    while q:
        p=q.popleft()
        size+=1
        tp=tab(p)
        for h,tg in zip(igs,tabs):
            y=h.translate(tp).translate(tg)
            if y in remaining:
                remaining.remove(y)
                idx[y]=j
                q.append(y)
    classes.append((x,size))
used=set()
rows=[]
for j,(x,size) in enumerate(classes):
    if j in used:
        continue
    cs=cycles(x)
    d=lcm(*map(len,cs))
    units=[a for a in range(1,d+1) if gcd(a,d)==1]
    generators=[power(cs,a) for a in units]
    B={idx[y] for y in generators}
    assert j in B and not B&used and all(classes[k][1]==size for k in B)
    used.update(B)
    c=N//size
    no=c*len(units)//len(B)
    rows.append((d,c,no,len(B),size*len(B),x,generators,B))
rows.sort(key=lambda r:r[:4])
assert sum(r[4] for r in rows)==N
print("J2 rational rows (d,C,Ncyc,split,mass)",[r[:5] for r in rows],flush=True)
def report(label,miss,exact):
    D=sum(rows[i][4] for i in miss)
    print(label,"exact" if exact else "lower bound","missed",miss,"D",D,
          "delta",Fraction(D,N),"margin",325*D-89*N,flush=True)
for label,objs in [("point",[(i,) for i in range(n)]),
                   ("edge",[(i,j) for i,j in combinations(range(n),2) if adj[i]>>j&1]),
                   ("nonedge",[(i,j) for i,j in combinations(range(n),2) if not adj[i]>>j&1])]:
    f=[sum(tuple(sorted(x[i] for i in v))==v for v in objs) for *_,x,gg,B in rows]
    assert sum(a*r[4] for a,r in zip(f,rows))==N
    report((label,len(objs)),[i for i,a in enumerate(f) if not a],True)

for j,(d,c,no,sp,mass,x,generators,B) in enumerate(rows):
    if d not in (2,3,5,7):
        continue
    # t normalizes <x> iff t*x=x^e*t for a unit e. The first
    # moved letter determines e up to at most phi(d) possibilities.
    k=next(i for i in I if x[i]!=i)
    uy=defaultdict(list)
    for y in generators:
        ty=tab(y)
        for a,b in enumerate(y):
            uy[a,b].append(ty)
    hist=Counter()
    for t,jj in idx.items():
        possible=uy.get((t[k],t[x[k]]))
        if possible:
            lhs=x.translate(tab(t))
            if any(lhs==t.translate(ty) for ty in possible):
                hist[jj]+=1
    assert sum(hist.values())==no
    miss=[]
    for i,row in enumerate(rows):
        counts={hist[k] for k in row[7]}
        assert len(counts)==1
        if counts=={0}:
            miss.append(i)
    report(("normalizer of rational class",j,"order",no,"degree",N//no),miss,True)
```


