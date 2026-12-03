```python
from pathlib import Path
from importlib.util import find_spec
from shutil import which
from collections import Counter
import numpy as np
import sympy

for p in ("ctbllib","sageall","galois","pynauty","igraph","flint","pyscipopt"):
    if find_spec(p): print("available module",p)
for p in ("nauty-geng","dreadnaut","bliss","mace4","gp","g++"):
    if which(p): print("available executable",p,which(p))
for d,patterns in [("/var/cache/apt/archives",["gap*.deb","*ctbl*.deb","sagemath*.deb"]),
                   ("/usr/share",["*gap*","*atlas*","*group*"]),
                   ("/opt",["*gap*","*sage*","*atlas*"]),
                   (".",["*ctbl*","*atlas*","*sporad*","*.json","*.tbl","*.tom.gz"])]:
    for pat in patterns:
        print("local data",d,pat,[p.name for p in Path(d).glob(pat)][:25]) if any(Path(d).glob(pat)) else None
for p in (Path(sympy.__file__).parent/"combinatorics"/"tests").glob("*.py"):
    for n,line in enumerate(p.read_text().splitlines(),1):
        if any(s in line.lower() for s in ("janko","sporadic","mathieu","higman","mclaughlin","conway group","hall-janko")):
            print("group fixture",p.name,n,line.strip()[:120])

# Janko's original seven-dimensional representation over F_11.
E=np.eye(7,dtype=np.int16)
Y=np.roll(E,1,axis=1)
Z=np.array([
    [-3, 2,-1,-1,-3,-1,-3],
    [-2, 1, 1, 3, 1, 3, 3],
    [-1,-1,-3,-1,-3,-3, 2],
    [-1,-3,-1,-3,-3, 2,-1],
    [-3,-1,-3,-3, 2,-1,-1],
    [ 1, 3, 3,-2, 1, 1, 3],
    [ 3, 3,-2, 1, 1, 3, 1]],dtype=np.int16)%11
def key(a): return a.astype(np.uint8).tobytes()
def pw(a,limit=250):
    b=E; vs=[E]
    for _ in range(limit):
        b=b@a%11
        if np.array_equal(b,E): return vs
        vs.append(b)
    raise ValueError("matrix order > %s"%limit)
print("J1 generator orders",*(len(pw(a)) for a in (Y,Z,Y@Z%11)),flush=True)
keys=[key(E)]; ix={keys[0]:0}
lo=0
while lo<len(keys):
    end=len(keys)
    for start in range(lo,end,2048):
        A=np.frombuffer(b"".join(keys[start:min(start+2048,end)]),np.uint8).reshape(-1,7,7).astype(np.int16)
        for g in (Y,Z):
            for row in (A@g%11).astype(np.uint8).reshape(-1,49):
                v=row.tobytes()
                if v not in ix: ix[v]=len(keys); keys.append(v)
        assert len(keys)<=175560,("wrong generated group",len(keys))
    lo=end
assert len(keys)==175560
M=np.frombuffer(b"".join(keys),np.uint8).reshape(-1,7,7).astype(np.int16)
def lookup(A): return np.fromiter((ix[a.tobytes()] for a in A.astype(np.uint8)),np.int32,count=len(A))
edges=[lookup((g@M%11)@pw(g)[-1]%11) for g in (Y,Z)]
cid=np.full(len(keys),-1,dtype=np.int32)
classes=[]; reps=[]; orders=[]
for a in range(len(keys)):
    if cid[a]>=0: continue
    seen={a}; todo=[a]
    while todo:
        b=todo.pop()
        for edge in edges:
            v=int(edge[b])
            if v not in seen: seen.add(v); todo.append(v)
    C=sorted(seen)
    ci=len(classes); classes.append(C); cid[C]=ci
    least=min(C,key=lambda j:keys[j])
    reps.append(least); orders.append(len(pw(M[least])))
assert sum(map(len,classes))==175560
letters=Counter(); labels={}
ids=sorted(range(len(reps)),key=lambda i:(orders[i],keys[reps[i]]))
for i in ids:
    o=orders[i]; labels[i]=str(o)+chr(65+letters[o]); letters[o]+=1
print("J1 labels: letters ordered by least lexicographic 7x7 matrix, row-major residues 0..10")
for i in ids[1:]:
    a=M[reps[i]]
    P=pw(a)
    F=[int(cid[ix[key(h)]]) for h in P]
    w=next(((s,r) for s in range(1,len(P)) for r in range(s+1,len(P)) if F[s]==F[r]),None)
    A=M[classes[i]]
    k=lambda h:int(np.count_nonzero(cid[lookup(A@h%11)]==i))
    assert k(E)==len(A)
    hit=next(((r,labels[F[r]],v) for r,h in enumerate(P[1:],1) if (v:=k(h))>0),None)
    if hit is None:
        for p in sympy.factorint(len(keys)//len(A)):
            L=[(labels[j],k(M[reps[j]])) for j in ids if orders[j]==p]
            if L and min(v for _,v in L)>0:
                hit=("Cauchy",p,L); break
    if hit is None:
        for j in ids[1:]:
            V=pw(M[reps[j]])
            m=next((m for m in range(1,len(V)) if cid[ix[key(V[m])]]==i),None)
            if m is None: continue
            h=next(((r,labels[int(cid[ix[key(v)]])],c) for r,v in enumerate(V[1:],1) if (c:=k(v))>0),None)
            if h:
                hit=("root",labels[j],m,h); break
    print("J1",labels[i],"size",len(A),"conjugate exponents",w,"h exponent,class,k",hit,
          "rep",keys[reps[i]].hex(),flush=True)
```

