```python
from collections import Counter, defaultdict, deque
from fractions import Fraction
from itertools import combinations
from math import gcd, lcm
from random import Random
import numpy as np
from sympy.combinatorics import Permutation, PermutationGroup

# McLaughlin graph from the heptads of the Witt design S(4,7,23).
shift = list(range(1,23)) + [0,23]
inv = [23] + [(-pow(j,-1,23)) % 23 for j in range(1,23)] + [0]
tr = [0,3,2,1,19,5,13,18,8,9,10,11,12,6,17,22,20,14,7,4,16,23,15,21]
M24 = PermutationGroup([Permutation(g) for g in (shift,inv,tr)])
M22 = M24.stabilizer(23).stabilizer(22)
poly = sum(1 << i for i in [11,9,7,6,5,1,0])
W = [0]
for j in range(12):
    W += [w ^ (poly << j) for w in W]
heptads = [w for w in W if w.bit_count()==7]
B = sorted(w ^ (1<<22) for w in heptads if w>>22)
C = sorted(w for w in heptads if not w>>22)
assert (len(B),len(C))==(77,176)
objects = [(0,1<<i) for i in range(22)] + [(1,w) for w in B] + [(2,w) for w in C]
ix = {a:i for i,a in enumerate(objects)}
n = len(objects)
full = (1<<n)-1
adj = [0]*n
rules = {(0,1):0,(0,2):1,(1,1):0,(1,2):3,(2,2):1}
for j,(t,w) in enumerate(objects):
    for i,(s,v) in enumerate(objects[:j]):
        if rules.get((s,t),-1)==(v&w).bit_count():
            adj[i] |= 1<<j
            adj[j] |= 1<<i
assert all(w.bit_count()==112 for w in adj)
assert all((adj[i]&adj[j]).bit_count()==(30 if adj[i]>>j&1 else 56)
           for i,j in combinations(range(n),2))
def bits(w):
    while w:
        b=w & -w
        yield b.bit_length()-1
        w ^= b
def image(g,w):
    return sum(1<<int(g[i]) for i in bits(w))
def isaut(g):
    return all(image(g,w)==adj[g[i]] for i,w in enumerate(adj))

def mover(cells):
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
                p=list(range(n))
                for x,y in cells:
                    p[x.bit_length()-1]=y.bit_length()-1
                return p if isaut(p) else None
        if len(cells)==old:
            break
    _,j=min((X.bit_count(),j) for j,(X,Y) in enumerate(cells) if X.bit_count()>1)
    X,Y=cells[j]
    b=X & -X
    for y in bits(Y):
        c=1<<y
        ans=mover(cells[:j]+[(b,c),(X^b,Y^c)]+cells[j+1:])
        if ans is not None:
            return ans
    return None

s=mover([(1,1<<22),(full^1,full^(1<<22))])
assert s is not None and s[0]==22
print("McL graph mover",s,flush=True)
s=Permutation(s)
mg=[Permutation([ix[t,image(g.array_form,w)] for t,w in objects]) for g in M22.generators]
P=PermutationGroup([Permutation(n-1)])
gs=[]
for g in mg+[~s*g*s for g in mg]:
    if not P.contains(g):
        gs.append(g)
        P=PermutationGroup(gs)
N=int(P.order())
assert N==898128000 and P.is_transitive() and all(isaut(g.array_form) for g in gs)
print("McL order",N,"generators",len(gs),flush=True)

def cyc(p):
    seen=bytearray(n)
    out=[]
    for a in range(n):
        if not seen[a]:
            c=[]
            while not seen[a]:
                c.append(a)
                seen[a]=1
                a=p[a]
            out.append(c)
    return out
def powc(cs,e):
    y=list(range(n))
    for c in cs:
        d=len(c)
        for j,i in enumerate(c):
            y[i]=c[(j+e)%d]
    return y
def colors(cs):
    masks=[(len(c),sum(1<<i for i in c)) for c in cs]
    return [(len(c),tuple(sorted((d,(adj[c[0]]&w).bit_count()) for d,w in masks))) for c in cs]

rng=Random(620)
candidates=defaultdict(list)
seen_shapes=set()
for _ in range(2800):
    rank=rng.randrange(N)
    p=P.coset_unrank(rank).array_form
    cs=cyc(p)
    shape=tuple(sorted(map(len,cs)))
    d=lcm(*shape)
    es=[1] if shape in seen_shapes else [i for i in range(1,d) if d%i==0]
    seen_shapes.add(shape)
    for e in es:
        cc=cs if e==1 else cyc(powc(cs,e))
        sig=tuple(sorted(colors(cc)))
        if len(candidates[sig])<3:
            candidates[sig].append((rank,e))
print("Distinct certified-disjoint candidate signatures",len(candidates),flush=True)

I=np.arange(n,dtype=np.intp)
def chain(cs,cols):
    mult=Counter()
    for c,color in zip(cs,cols):
        mult[color]+=len(c)
    ordered=sorted(zip(cs,cols),key=lambda a:(mult[a[1]]/min(6,len(a[0])), -len(a[0]),a[0][0]))
    seq=[(u,c[j-1] if j else -1,color) for c,color in ordered for j,u in enumerate(c)]
    _,sg=P.schreier_sims_incremental(base=[u for u,_,_ in seq[:14]])
    strong=[np.array(g.array_form,dtype=np.intp) for g in sg if not g.is_identity]
    stages=[]
    prod=1
    for u,prev,color in seq:
        if not strong:
            break
        T={u:I}
        q=deque([u])
        while q:
            k=q.popleft()
            for g in strong:
                v=int(g[k])
                if v not in T:
                    T[v]=g[T[k]]
                    q.append(v)
        reps={v:(h,np.argsort(h)) for v,h in T.items()}
        stages.append((u,prev,color,reps))
        prod*=len(T)
        strong=[g for g in strong if g[u]==u]
    assert prod==N
    return stages
def transport(x,S,y,first):
    cs=cyc(y)
    allowed=defaultdict(list)
    for c,color in zip(cs,colors(cs)):
        allowed[color].extend(c)
    y=np.array(y,dtype=np.intp)
    def rec(j,t,ti):
        if j==len(S):
            return int(np.array_equal(t[x],y[t]))
        u,prev,color,T=S[j]
        if prev>=0:
            entry=T.get(int(ti[y[t[prev]]]))
            if entry is None:
                return 0
            h,hi=entry
            return rec(j+1,t[h],hi[ti])
        ans=0
        for v in allowed[color]:
            entry=T.get(int(ti[v]))
            if entry is not None:
                h,hi=entry
                ans+=rec(j+1,t[h],hi[ti])
                if first and ans:
                    return 1
        return ans
    return rec(0,I,I)
rows=[(1,N,N,1,1,list(range(n)))]
known=defaultdict(list)
def consider(sig,item,check):
    rank,e=item
    p=powc(cyc(P.coset_unrank(rank).array_form),e)
    cs=cyc(p)
    d=lcm(*map(len,cs))
    if d==1:
        return
    units=[a for a in range(1,d) if gcd(a,d)==1]
    ys=[powc(cs,a) for a in units]
    if check and any(any(transport(z,S,y,True) for y in ys) for z,S in known[sig]):
        return
    x=np.array(p,dtype=np.intp)
    S=chain(cs,colors(cs))
    cent=transport(x,S,p,False)
    aut=1+sum(transport(x,S,y,True) for y in ys[1:])
    no=cent*aut
    assert cent and N%no==0 and len(units)%aut==0
    mass=N//no*len(units)
    rows.append((d,cent,no,len(units)//aut,mass,p))
    known[sig].append((x,S))
    print("class",d,cent,no,len(units)//aut,mass,"rank,power",item,flush=True)
for sig,v in sorted(candidates.items(),key=lambda t:-lcm(*(z[0] for z in t[0]))):
    consider(sig,v[0],False)
if sum(r[4] for r in rows)<N:
    for sig,v in candidates.items():
        for item in v[1:]:
            consider(sig,item,True)
            if sum(r[4] for r in rows)==N:
                break
        if sum(r[4] for r in rows)==N:
            break
print("McL mass deficit",N-sum(r[4] for r in rows),flush=True)
assert sum(r[4] for r in rows)==N
rows.sort(key=lambda r:r[:4])
print("McL rational rows",[(d,c,no,sp) for d,c,no,sp,_,_ in rows],flush=True)

def report(label,miss,exact):
    D=sum(rows[i][4] for i in miss)
    print(label,"exact" if exact else "lower bound","missed",miss,"D",D,
          "delta",Fraction(D,N),"margin",325*D-89*N,flush=True)
for label,objs in [("point",[(i,) for i in range(n)]),
                   ("edge",[(i,j) for i,j in combinations(range(n),2) if adj[i]>>j&1]),
                   ("nonedge",[(i,j) for i,j in combinations(range(n),2) if not adj[i]>>j&1])]:
    fs=[sum(tuple(sorted(p[i] for i in o))==o for o in objs) for *_,p in rows]
    assert sum(f*r[4] for f,r in zip(fs,rows))==N
    report((label,len(objs)),[i for i,f in enumerate(fs) if not f],True)
for label,h in [("U4(3)",3265920),("M22",443520),("U3(5)",126000),
                ("3^(1+4):2.S5",58320),("3^4:M10",58320),("L3(4):2",40320),
                ("2.A8",40320),("2^4:A7",40320),("M11",7920),
                ("5^(1+2):3:8",3000)]:
    if N%h==0:
        report((label,"using |H| only",h),[i for i,r in enumerate(rows) if h%r[0]],False)
```
