```python
from collections import Counter, defaultdict, deque
from fractions import Fraction
from itertools import combinations
from math import gcd, lcm
from random import Random
import numpy as np
from sympy.combinatorics import Permutation, PermutationGroup

# Co3 preserves the two-graph obtained by adjoining an isolated point
# to the McLaughlin graph and taking triples with odd edge parity.
shift = list(range(1,23)) + [0,23]
inv = [23] + [(-pow(j,-1,23)) % 23 for j in range(1,23)] + [0]
tr = [0,3,2,1,19,5,13,18,8,9,10,11,12,6,17,22,20,14,7,4,16,23,15,21]
M24 = PermutationGroup([Permutation(g) for g in (shift,inv,tr)])
M22 = M24.stabilizer(23).stabilizer(22)
W = [0]
poly = sum(1 << i for i in [11,9,7,6,5,1,0])
for j in range(12):
    W += [w ^ (poly << j) for w in W]
B = sorted(w ^ (1<<22) for w in W if w.bit_count()==7 and w>>22)
C = sorted(w for w in W if w.bit_count()==7 and not w>>22)
obj = [(0,1<<i) for i in range(22)] + [(1,w) for w in B] + [(2,w) for w in C]
ix = {a:i for i,a in enumerate(obj)}
n = 276
z = n-1
full = (1<<n)-1
az = [0]*n
rules = {(0,1):0,(0,2):1,(1,1):0,(1,2):3,(2,2):1}
for j,(t,w) in enumerate(obj):
    for i,(s,v) in enumerate(obj[:j]):
        if rules.get((s,t),-1)==(v&w).bit_count():
            az[i] |= 1<<j
            az[j] |= 1<<i
def bits(w):
    while w:
        b=w&-w
        yield b.bit_length()-1
        w^=b
def image(p,w):
    return sum(1<<int(p[i]) for i in bits(w))
def iso(A,B,cells):
    while True:
        old=len(cells)
        for X,Y in sorted(cells,key=lambda t:t[0].bit_count()):
            nxt=[]
            for V,W in cells:
                if V.bit_count()==1:
                    if (A[V.bit_length()-1]&X).bit_count()!=(B[W.bit_length()-1]&Y).bit_count():
                        return None
                    nxt.append((V,W))
                else:
                    L,R=defaultdict(int),defaultdict(int)
                    for i in bits(V):
                        L[(A[i]&X).bit_count()] |= 1<<i
                    for i in bits(W):
                        R[(B[i]&Y).bit_count()] |= 1<<i
                    if L.keys()!=R.keys() or any(v.bit_count()!=R[k].bit_count() for k,v in L.items()):
                        return None
                    nxt.extend((v,R[k]) for k,v in L.items())
            cells=nxt
            if len(cells)==z:
                p=[0]*z
                for a,b in cells:
                    p[a.bit_length()-1]=b.bit_length()-1
                return p if all(image(p,w)==B[p[i]] for i,w in enumerate(A)) else None
        if len(cells)==old:
            break
    _,j=min((a.bit_count(),j) for j,(a,b) in enumerate(cells) if a.bit_count()>1)
    a,b=cells[j]
    x=a&-a
    for i in bits(b):
        y=1<<i
        p=iso(A,B,cells[:j]+[(x,y),(a^x,b^y)]+cells[j+1:])
        if p is not None:
            return p
    return None

T=[[az[i]^az[j]^(full if az[i]>>j&1 else 0) for j in range(n)] for i in range(n)]
assert all(T[i][j].bit_count()==112 for i in range(n) for j in range(i))
swap=[z]+list(range(1,z))+[0]
A=az[:z]
A0=[image(swap,T[0][swap[i]]) for i in range(z)]
V=(1<<z)-1
g=iso(A,A,[(1,1<<22),(V^1,V^(1<<22))])
h=iso(A,A0,[(1,1),(V^1,V^1)])
assert g is not None and h is not None
h=[swap[i] for i in h]+[0]
mg=[Permutation([ix[t,image(a.array_form,w)] for t,w in obj]+[z]) for a in M22.generators]
P=PermutationGroup([Permutation(n-1)])
gs=[]
for a in mg+[Permutation(g+[z]),Permutation(h)]:
    if not P.contains(a):
        gs.append(a)
        P=PermutationGroup(gs)
N=int(P.order())
assert N==495766656000 and P.is_transitive()
# Checking the descendant at z suffices: every triple parity is the sum
# modulo 2 of its three pair parities relative to this distinguished point.
for a in gs:
    v=a.array_form
    assert all(image(v,T[z][i])==T[v[z]][v[i]] for i in range(n))
print("Co3 order",N,"degree",n,"generators",len(gs),flush=True)

def cycles(p):
    seen=bytearray(n)
    out=[]
    for a in range(n):
        if not seen[a]:
            c=[]
            while not seen[a]:
                seen[a]=1
                c.append(a)
                a=p[a]
            out.append(c)
    return out
def power(cs,e):
    y=list(range(n))
    for c in cs:
        d=len(c)
        for j,i in enumerate(c):
            y[i]=c[(j+e)%d]
    return y
def colors(cs):
    masks=[sum(1<<i for i in c) for c in cs]
    return [(len(c),tuple(sorted((len(d),sum((T[c[0]][b]&w).bit_count() for b in d)//2)
                                for d,w in zip(cs,masks)))) for c in cs]

rng=Random(1703)
candidates=defaultdict(list)
shape_hits=Counter()
for _ in range(4500):
    rank=rng.randrange(N)
    p=P.coset_unrank(rank).array_form
    cs=cycles(p)
    shape=tuple(sorted(map(len,cs)))
    shape_hits[shape]+=1
    if shape_hits[shape]>18:
        continue
    d=lcm(*shape)
    for e in ([1] if shape_hits[shape]>1 else [i for i in range(1,d) if d%i==0]):
        cc=cs if e==1 else cycles(power(cs,e))
        sig=tuple(sorted(colors(cc)))
        if len(candidates[sig])<5:
            candidates[sig].append((rank,e))
print("Disjoint proposed rational classes",len(candidates),"plus identity",flush=True)

I=np.arange(n,dtype=np.intp)
def chain(cs,cols):
    mult=Counter()
    for c,color in zip(cs,cols):
        mult[color]+=len(c)
    ordered=sorted(zip(cs,cols),key=lambda a:(mult[a[1]]/min(6,len(a[0])),-len(a[0]),a[0][0]))
    seq=[(u,c[j-1] if j else -1,col) for c,col in ordered for j,u in enumerate(c)]
    _,sg=P.schreier_sims_incremental(base=[u for u,_,_ in seq[:18]])
    strong=[np.array(g.array_form,dtype=np.intp) for g in sg if not g.is_identity]
    stages=[]
    prod=1
    for u,prev,col in seq:
        if not strong:
            break
        trans={u:I}
        q=deque([u])
        while q:
            k=q.popleft()
            for g in strong:
                v=int(g[k])
                if v not in trans:
                    trans[v]=g[trans[k]]
                    q.append(v)
        reps={v:(h,np.argsort(h)) for v,h in trans.items()}
        stages.append((u,prev,col,reps))
        prod*=len(reps)
        strong=[g for g in strong if g[u]==u]
    assert prod==N
    return stages

def solver(x,S,y,allowed):
    y=np.array(y,dtype=np.intp)
    def extend(j,t,ti):
        if j==len(S):
            return np.array_equal(t[x],y[t])
        u,prev,col,R=S[j]
        if prev>=0:
            entry=R.get(int(ti[y[t[prev]]]))
            if entry is None:
                return False
            h,hi=entry
            return extend(j+1,t[h],hi[ti])
        for v in allowed[col]:
            entry=R.get(int(ti[v]))
            if entry is not None:
                h,hi=entry
                if extend(j+1,t[h],hi[ti]):
                    return True
        return False
    return extend
def allowed_points(cs,cols):
    a=defaultdict(list)
    for c,k in zip(cs,cols):
        a[k].extend(c)
    return a
rows=[(1,N,N,1,1,list(range(n)))]
known=defaultdict(list)
def consider(sig,item,check):
    rank,e=item
    p=power(cycles(P.coset_unrank(rank).array_form),e)
    cs=cycles(p)
    d=lcm(*map(len,cs))
    if d==1:
        return
    cols=colors(cs)
    a=allowed_points(cs,cols)
    units=[i for i in range(1,d) if gcd(i,d)==1]
    ys=[power(cs,i) for i in units]
    if check and any(any(solver(z,S,y,a)(0,I,I) for y in ys) for z,S in known[sig]):
        return
    x=np.array(p,dtype=np.intp)
    S=chain(cs,cols)
    ext=solver(x,S,p,a)
    cent=1
    for j,(u,prev,col,R) in enumerate(S):
        if prev>=0:
            continue
        # Orbit of u in the centralizer fixing the previous base points.
        orbit=1
        for v in a[col]:
            if v!=u and v in R:
                h,hi=R[v]
                orbit+=int(ext(j+1,h,hi))
        cent*=orbit
    aut=1+sum(solver(x,S,y,a)(0,I,I) for y in ys[1:])
    no=cent*aut
    assert N%no==0 and len(units)%aut==0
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
print("mass deficit",N-sum(r[4] for r in rows),flush=True)
assert sum(r[4] for r in rows)==N
rows.sort(key=lambda r:r[:4])
print("Co3 rational rows d,C,Ncyc,split:",[r[:4] for r in rows],flush=True)

def report(label,miss,exact):
    D=sum(rows[i][4] for i in miss)
    print(label,"exact" if exact else "lower bound","missed",miss,"D",D,
          "delta",Fraction(D,N),"margin",325*D-89*N,flush=True)
fs=[sum(i==v for i,v in enumerate(p)) for *_,p in rows]
assert sum(f*r[4] for f,r in zip(fs,rows))==N
report("McL:2 (degree 276)",[i for i,f in enumerate(fs) if not f],True)
spectra={"HS":{1,2,3,4,5,6,7,8,10,11,12,15,20},
         "M23":{1,2,3,4,5,6,7,8,11,14,15,23},
         "2xM12":{lcm(d,e) for d in (1,2) for e in (1,2,3,4,5,6,8,10,11)}}
for label,ds in spectra.items():
    report(label,[i for i,r in enumerate(rows) if r[0] not in ds],False)
for label,h in [("2.Sp6(2)",2903040),("U4(3).2^2",13063680),
                ("3^5:(2xM11)",243*2*7920),("U3(5):S3",126000*6),
                ("3^(1+4):4.S6",243*4*720),("2^4.A8",16*20160),
                ("L3(4).D12",20160*12),("2xM12",2*95040),
                ("2-local, order only",4*128*9*6),
                ("S3xL2(8):3",6*504*3),("A4xS5",12*120)]:
    assert N%h==0
    report((label,h),[i for i,r in enumerate(rows) if h%r[0]],False)
```
