```python
from itertools import product
from collections import deque, Counter
from functools import reduce
from operator import or_
from time import monotonic
import numpy as np

start = monotonic()
C,I = range(4),range(5)
def sh(x,t): return x[t:]+x[:t]
def ren(x):
    a=list(dict.fromkeys(x))
    a += [c for c in C if c not in a]
    return tuple(a.index(c) for c in C)
def norm(x): return tuple(ren(x)[c] for c in x)
def bits(x): return reduce(or_,(1<<c for c in x),0)
def sat(m): return 15 if m.bit_count()>=3 else m
Q=[w for w in product(C,repeat=5) if all(w[i]!=w[i-1] for i in I)]
P=sorted({norm(w) for w in Q})
K=[k for k in product(range(5),repeat=5) if sum(k)==5 and k==min(sh(k,t) for t in I)]
F=(15,)*5
def spin(x,t):
    p,m=x
    p=sh(p,t); d=ren(p)
    return norm(p),tuple(bits(d[c] for c in C if b>>c&1) for b in sh(m,t))
def geom(k):
    J=[]; fs=[]; a=0
    for j,n in enumerate(k):
        J.append(tuple((a+t)%5 for t in range(n+1)))
        for _ in range(n):
            fs.append((a,(a+1)%5,5+j)); a=(a+1)%5
        fs.append((a,5+j,5+(j+1)%5))
    return J,[[j for j in I if i in J[j]] for i in I],fs
def terms(p):
    A=set(C)-{p[i] for i in (0,2,3,4)}
    B=set(C)-{p[i] for i in (0,1,2)}
    return any(a!=b for a in A for b in B)

cap={(p,tuple(sat(bits((h,p[i-1],p[(i+1)%5]))) for i in I))
     for p in P for h in set(C)-set(p)}
U=set(cap)|{(p,F) for p in P}
arcs=[]
for k in K:
    J,H,fs=geom(k)
    layer=[]
    for p in P:
        for q in Q:
            w=p+q
            bad=sum(1<<f for f,(a,b,c) in enumerate(fs) if len({w[a],w[b],w[c]})<3)
            d=ren(q); qn=tuple(d[c] for c in q)
            z=tuple(sat(bits([d[q[j-1]],d[q[(j+1)%5]]]+[d[p[i]] for i in J[j]])) for j in I)
            add=tuple(bits(q[j] for j in H[i]) for i in I)
            layer.append((p,qn,bad,add,z))
            if bad==0:
                U.update(spin((qn,z),t) for t in I)
    arcs.append(layer)

# Every retained state is a promise of AT LEAST these neighbor masks.
# Projection onto U can lose witnesses, but cannot create one.
U=sorted(U,key=lambda x:(-x[1].count(15),x))
ix={x:i for i,x in enumerate(U)}
G={p:[(i,m) for i,(w,m) in enumerate(U) if w==p] for p in P}
N=len(U)
down=[sum(1<<j for j,z in G[p] if all((a&b)==a for a,b in zip(z,m))) for p,m in U]
rot=[[ix[spin(x,t)] for t in I] for x in U]
ALL=(1<<1024)-1
face=[sum(1<<m for m in range(1024) if (m>>j)&1) for j in range(10)]
allow=[ALL^reduce(or_,(face[i] for i in range(10) if b>>i&1),0) for b in range(1024)]

tables=[]
for k,layer in zip(K,arcs):
    fs=geom(k)[2]
    touch=[reduce(or_,(face[f] for f,tri in enumerate(fs) if v in tri),0) for v in range(10)]
    need=[[reduce(int.__and__,(touch[base+i] for i in I if s>>i&1),ALL)
           for s in range(32)] for base in (0,5)]
    tab=[[0]*N for _ in U]
    oldcache={}; newcache={}
    for p,q,bad,add,z in layer:
        key=(p,add)
        if key not in oldcache:
            oldcache[key]=[(i,need[0][sum(1<<v for v in I if (m[v]|add[v]).bit_count()<3)])
                           for i,m in G[p]]
        other=(q,z)
        if other not in newcache:
            newcache[other]=[(j,need[1][sum(1<<v for v in I if (m[v]&z[v])!=m[v])])
                             for j,m in G[q]]
        permit=allow[bad]; new=newcache[other]
        for i,a in oldcache[key]:
            v=a&permit
            if v:
                row=tab[i]
                for j,b in new:
                    row[j] |= v&b
    pool={}
    tables.append([[pool.setdefault(x,x) for x in row] for row in tab])
print("compiled shapes, projected states, seconds:",len(K),N,round(monotonic()-start,1),flush=True)

def mx(s):
    while s:
        i=(s&-s).bit_length()-1
        yield i
        s &= ~down[i]
def orbit(s):
    ii=tuple(mx(s))
    return {reduce(or_,(down[rot[i][t]] for i in ii),0) for t in I}
def terminal_hits(s):
    return min(len({U[i][0] for i in mx(v) if terms(U[i][0])}) for v in orbit(s))
S=reduce(or_,(down[ix[x]] for x in cap),0)
def run(split,deadline):
    basis=orbit(S); todo=deque([(S,())])
    checked=edges=0; best=99; deepest=0
    def insert(v,path):
        nonlocal basis
        if any((v&b)==b for b in basis): return
        orb=orbit(v)
        basis={b for b in basis if not any((a&b)==a for a in orb)}
        basis.update(orb); todo.append((v,path))
    while todo:
        s,path=todo.popleft()
        if s not in basis: continue
        checked+=1; deepest=max(deepest,len(path))
        h=terminal_hits(s); best=min(best,h)
        if not h:
            print("PROJECTED MISS",split,"path (input shift,k,mark mask; '*' = intersection):",
                  path,"max states",[(U[i][0],U[i][1]) for i in mx(s)],flush=True)
            return
        inputs={}
        for t in I:
            ids=tuple(sorted(rot[i][t] for i in mx(s)))
            inputs.setdefault(ids,t)
        for ids,t in inputs.items():
            for k,tab in zip(K,tables):
                edges+=1
                if monotonic()>deadline:
                    print("BUDGET",split,checked,edges,len(basis),len(todo),deepest,best,flush=True)
                    return
                avail=[reduce(or_,col) for col in zip(*(tab[i] for i in ids))]
                common=sum(1<<j for j,a in enumerate(avail) if a==ALL)
                if any((common&b)==b for b in basis): continue
                if not split:
                    insert(common,path+((t,k,'*'),))
                    continue
                # A mask already covered by any known basis member is safe.
                left=ALL
                for b in basis:
                    a=left
                    for j in mx(b):
                        a &= avail[j]
                        if not a: break
                    left ^= a
                    if not left: break
                if not left: continue
                mat=np.frombuffer(b''.join(a.to_bytes(128,'little') for a in avail),
                                  np.uint8).reshape(N,128)
                im=np.packbits(np.unpackbits(mat,axis=1,bitorder='little').T,
                               axis=1,bitorder='little')
                pick={}
                while left:
                    bit=left&-left; f=bit.bit_length()-1; left^=bit
                    v=int.from_bytes(im[f].tobytes(),'little')
                    pick.setdefault(v,f)
                for v in sorted(pick,key=int.bit_count):
                    insert(v,path+((t,k,pick[v]),))
    print("CLOSED",split,"checked",checked,"geometry transitions",edges,
          "basis including rotations",len(basis),"max expanded depth",deepest,
          "minimum terminal hits",best,"basis hits",
          sorted(Counter(terminal_hits(b) for b in basis).items()),flush=True)
    return True
if not run(False,min(start+125,monotonic()+70)):
    run(True,start+283)
```
