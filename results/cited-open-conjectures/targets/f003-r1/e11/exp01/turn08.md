```python
from collections import Counter, defaultdict
from itertools import combinations, product
from random import Random
import numpy as np
from sympy import factorint
from sympy.combinatorics import Permutation, PermutationGroup

# Construct the Hall-Janko graph from the 1+36+63 suborbits of U_3(3).
# This obtains the J2 and J2:2 coefficients without importing either table.
rng = Random(604800)
def mul9(a,b):
    x,y=a%3,a//3
    z,w=b%3,b//3
    return (x*z-y*w)%3 + 3*((x*w+y*z)%3)
def add(a,b): return (a%3+b%3)%3 + 3*((a//3+b//3)%3)
def neg(a): return (-a%3)%3 + 3*(-(a//3)%3)
def bar(a): return a%3 + 3*(-(a//3)%3)
iv={a:next(b for b in range(1,9) if mul9(a,b)==1) for a in range(1,9)}
def dot(x,y):
    v=0
    for a,b in zip(x,y): v=add(v,mul9(a,bar(b)))
    return v
def norm(x):
    c=iv[next(a for a in x if a)]
    return tuple(mul9(a,c) for a in x)
points=sorted({norm(x) for x in product(range(9),repeat=3) if any(x)})
iso=[x for x in points if not dot(x,x)]
non=[x for x in points if dot(x,x)]
assert (len(iso),len(non))==(28,63)
def tab(g): return bytes.maketrans(bytes(range(len(g))),g)
def mul(a,b): return b.translate(tab(a))
def inv(g):
    v=bytearray(len(g))
    for i,j in enumerate(g): v[j]=i
    return bytes(v)
def conj(g,a): return mul(g,mul(a,inv(g)))
def pows(g):
    e=bytes(range(len(g))); P=[e]; b=g; t=tab(g)
    while b!=e: P.append(b); b=b.translate(t)
    return P
def sym(g): return Permutation(list(g),size=len(g))
def pg(gs): return PermutationGroup([sym(g) for g in gs])
def closure(gs,expected):
    e=bytes(range(len(gs[0]))); q=[e]; seen={e}; ts=list(map(tab,gs))
    for a in q:
        for t in ts:
            b=a.translate(t)
            if b not in seen:
                seen.add(b); q.append(b)
                assert len(q)<=expected
    assert len(q)==expected
    return seen

refs=[]
for v in non:
    a=[]
    for x in iso:
        # x - 2<v,v>^{-1}<x,v>v, with -2 = 1 in F_3.
        c=mul9(dot(x,v),iv[dot(v,v)])
        a.append(iso.index(norm(tuple(add(t,mul9(c,w)) for t,w in zip(x,v)))))
    refs.append(bytes(a))
assert len(set(refs))==63 and all(len(pows(v))==2 for v in refs)
ugs=[]
order=1
for a in refs:
    if not ugs or not U.contains(sym(a)):
        ugs.append(a); U=pg(ugs); order=int(U.order())
        if order==6048: break
assert order==6048
UG=closure(ugs,6048)
z=refs[0]
for b in sorted(UG):
    if len(pows(b))==3 and len(pows(mul(z,b)))==7 and len(pows(mul(mul(z,b),mul(z,inv(b)))))==4:
        V=pg([z,b])
        if V.order()==168: break
else: raise AssertionError("no L3(2) subgroup")
S=closure([z,b],168)
cos={}; reps=[]
for g in sorted(UG):
    if g in cos: continue
    idx=len(reps); reps.append(g); gt=tab(g)
    for h in S: cos[h.translate(gt)]=idx
assert len(reps)==36 and len(cos)==6048
ug100=[]
for g in ugs:
    ug100.append(bytes([0]+[1+cos[mul(g,r)] for r in reps]
                        +[37+refs.index(conj(g,r)) for r in refs]))
assert pg(ug100).order()==6048

I=bytes(range(100))
def orbitals(left,right,same):
    universe=set(combinations(left,2) if same else product(left,right))
    R=[]
    while universe:
        a=min(universe); q=[a]; universe.remove(a)
        for i,j in q:
            for g in ug100:
                x,y=g[i],g[j]
                if same and x>y: x,y=y,x
                if (x,y) in universe:
                    universe.remove((x,y)); q.append((x,y))
        val=sum(left[0] in edge if same else edge[0]==left[0] for edge in q)
        assert len(q)*(2 if same else 1)==len(left)*val
        R.append((val,q))
    return R
def unions(R,target):
    answers=[]
    for mask in range(1<<len(R)):
        ids=[i for i in range(len(R)) if mask>>i&1]
        if sum(R[i][0] for i in ids)==target:
            answers.append([edge for i in ids for edge in R[i][1]])
    return answers
X=list(range(1,37)); Y=list(range(37,100))
xx,xy,yy=[unions(orbitals(l,r,l==r),k) for l,r,k in [(X,X,14),(X,Y,21),(Y,Y,24)]]
print("orbital-union choices",len(xx),len(xy),len(yy),flush=True)

def bits(m):
    while m:
        v=m&-m; yield v.bit_length()-1; m-=v
full=(1<<100)-1
def isom(parts):
    while True:
        L,R=zip(*parts); out=[]
        for x,y in parts:
            if x&(x-1)==0:
                out.append((x,y)); continue
            u,v=defaultdict(int),defaultdict(int)
            for i in bits(x): u[tuple((A[i]&l).bit_count() for l in L)] |= 1<<i
            for i in bits(y): v[tuple((A[i]&r).bit_count() for r in R)] |= 1<<i
            if u.keys()!=v.keys() or any(m.bit_count()!=v[k].bit_count() for k,m in u.items()):
                return None
            out.extend((m,v[k]) for k,m in u.items())
        if len(out)==len(parts): break
        parts=out
    cand=[(x.bit_count(),k) for k,(x,y) in enumerate(parts) if x&(x-1)]
    if not cand:
        a=bytearray(100)
        for x,y in parts: a[x.bit_length()-1]=y.bit_length()-1
        if all(sum(1<<a[j] for j in bits(A[i]))==A[a[i]] for i in I):
            return bytes(a)
        return None
    _,k=min(cand)
    x,y=parts[k]; u=x&-x
    dst=list(bits(y)); rng.shuffle(dst)
    for j in dst:
        v=1<<j
        a=isom(parts[:k]+[(u,v),(x^u,y^v)]+parts[k+1:])
        if a is not None: return a
    return None

for p,q,r in product(xx,xy,yy):
    M=np.zeros((100,100),dtype=np.int16)
    for i,j in [(0,j) for j in X]+p+q+r: M[i,j]=M[j,i]=1
    if not np.array_equal(M@M,12+2*M+24*np.eye(100,dtype=np.int16)): continue
    A=[sum(1<<int(j) for j in np.flatnonzero(row)) for row in M]
    g=isom([(1,2),(full^1,full^2)])
    if g is None: continue
    jgens=ug100+[g]; J=pg(jgens)
    if J.order() not in (604800,1209600): continue
    for _ in range(32):
        if J.order()==1209600: break
        h=isom([(full,full)])
        if h is not None and not J.contains(sym(h)):
            jgens.append(h); J=pg(jgens)
    if J.order()==1209600: break
else: raise AssertionError("no graph with J2:2 acting")
T=pg(ug100); tgens=ug100[:]
for _ in range(64):
    if T.order()==604800: break
    g=bytes(J.coset_unrank(rng.randrange(1209600)).array_form)
    h=mul(g,g)
    if not T.contains(sym(h)):
        tgens.append(h); T=pg(tgens)
assert T.order()==604800
print("Hall-Janko graph (100,36,14,12); exact group orders",T.order(),J.order(),flush=True)

# Prune the respective generating lists before enumerating the J2:2 elements.
def prune(gs,order):
    small=None; result=[]
    for g in reversed(gs):
        if small is None or not small.contains(sym(g)):
            result.append(g); small=pg(result)
            if small.order()==order: break
    assert small.order()==order
    return result
jgens=prune(jgens,1209600); tgens=prune(tgens,604800)
ts=[(tab(g),not T.contains(sym(g))) for g in jgens]
db={I:-1}; todo=[I]
while todo:
    a=todo.pop(); out=(db[a]==-2)
    for gt,odd in ts:
        b=a.translate(gt)
        if b not in db:
            db[b]=-2 if out^odd else -1
            todo.append(b)
assert Counter(db.values())=={-1:604800,-2:604800}
edges=[(tab(g),inv(g)) for g in tgens]
rows=[]
for a,sector in db.items():
    if sector>=0: continue
    i=len(rows); C=[a]; db[a]=i
    for b in C:
        bt=tab(b)
        for gt,gi in edges:
            h=gi.translate(bt).translate(gt)
            if db[h]<0:
                assert db[h]==sector
                db[h]=i; C.append(h)
    v=min(C)
    rows.append((sector,len(pows(v)),len(C),v,C))
odd=next(g for g in jgens if not T.contains(sym(g)))
fusion=[min(i,db[conj(odd,r[3])]) for i,r in enumerate(rows)]
assert all(fusion[i]==i for i,r in enumerate(rows) if r[0]==-2)
ids=sorted(range(len(rows)),key=lambda i:(-rows[i][0],rows[i][1:4]))
letters=Counter(); labels={}
for i in ids:
    s,n,*_=rows[i]
    prefix=("T" if s==-1 else "O")+str(n)
    labels[i]=prefix+chr(65+letters[prefix]); letters[prefix]+=1
print("Labels: inner T or outer O, then order, class size, least image tuple.")
summary=Counter()
for i in ids:
    sec,n,size,a,C=rows[i]
    if n==1: continue
    P=pows(a)
    F=[db[h] if sec==-1 else fusion[db[h]] for h in P]
    w=next(((s,r) for s in range(1,n) for r in range(s+1,n) if F[s]==F[r]),None)
    def k(h):
        ht=tab(h)
        return sum(db[c.translate(ht)]==i for c in C)
    assert k(I)==size
    cert=next((("power",r,labels[db[h]],v) for r,h in enumerate(P[1:],1)
               if rows[db[h]][0]==-1 and (v:=k(h))>0),None)
    if not cert:
        for p in sorted(factorint(604800//size)):
            vals=[(labels[j],k(rows[j][3])) for j in ids if rows[j][:2]==(-1,p)]
            if vals and all(v for l,v in vals):
                cert=("Cauchy",p,vals); break
    if not cert:
        for j in ids:
            Q=pows(rows[j][3])
            m=next((m for m in range(1,len(Q)) if
                    (db[Q[m]] if sec==-1 else fusion[db[Q[m]]])==i),None)
            if m is None: continue
            h=next(((r,labels[db[h]],v) for r,h in enumerate(Q[1:],1)
                    if rows[db[h]][0]==-1 and (v:=k(h))>0),None)
            if h:
                cert=("root",labels[j],m,*h); break
    summary[("T" if sec==-1 else "O","fusion" if w else cert[0] if cert else "UNRESOLVED")]+=1
    print("J2",labels[i],"size",size,"conjugate exponents",w,"coefficient",cert,flush=True)
print("J2 complete",dict(summary))
```
