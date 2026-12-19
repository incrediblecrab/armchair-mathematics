```python
from pathlib import Path
import runpy

root = Path("/tmp/five-cubic-slice-sfwv8izy")
assert (root / "slice.npz").is_file()
src = r'''
from functools import lru_cache
from itertools import product
from math import comb
from pathlib import Path
import pickle
from collections import defaultdict
from time import monotonic

N = 11
G = sum(64 << (7*i) for i in range(N))
def pack(xs):
    return sum(int(x) << (7*i) for i,x in enumerate(xs))
def unpack(x):
    return tuple((x >> (7*i)) & 127 for i in range(N))
def at(x,i):
    return (x >> (7*i)) & 127
def le(x,y):
    return ((G+y-x) & G) == G
@lru_cache(None)
def U(v,q=0):
    p = [1]
    for j in range(v):
        b = [0]*(len(p)+(1 if j<q else 2))
        for i,k in enumerate(p):
            for t in range(2 if j<q else 3):
                b[i+t] += k
        p = b
    return tuple(p)
@lru_cache(None)
def mac(i,n):
    s, val = n, 0
    for j in range(i,0,-1):
        if not s: break
        k = j
        while comb(k+1,j) <= s: k += 1
        val += comb(k+1,j+1)
        s -= comb(k,j)
    assert not s
    return val
def grow(i,n):
    return mac(i,n) - (i>=2 and n>0)
@lru_cache(120000)
def linked(T,h):
    u=U(*T)
    return pack(x-at(h,len(u)-1-i) for i,x in enumerate(u))
def raw(T):
    u=U(*T)
    s=len(u)-1
    def rec(xs):
        i=len(xs)
        if i==s+1:
            yield pack(xs)
            return
        ub=u[i]
        if i>=2: ub=min(ub,grow(i-1,xs[-1]))
        for y in range(ub+1):
            if i>=1 and s-i>=1 and u[i-1]-xs[-1]>grow(s-i,u[i]-y):
                continue
            if i==s and y: continue  # only the full CI can meet its socle
            yield from rec(xs+(y,))
    return set(rec((1,))) | {0,pack(u)}

class SplitDB:
    def __init__(self,D):
        self.D=D
        self.index={}
    def opts(self,h,d,B,C):
        # h=b+z^d c, where c is also a quotient of h.
        sh=7*d
        m=(1<<(sh+7))-1
        lo=h&m
        if (B,d) not in self.index:
            a=defaultdict(list)
            for x in self.D[B]:
                a[x&m].append(x)
            self.index[B,d]=a
        idx=self.index[B,d]
        for c0 in (0,1):
            if at(h,d)<c0: continue
            if c0==0:
                if h in self.D[B]:
                    yield h,0
                continue
            bs=idx.get(lo-(1<<sh),())
            if len(bs) <= len(self.D[C]):
                for b in bs:
                    if not le(b,h): continue
                    c=(h-b)>>sh
                    if c in self.D[C] and le(c,h):
                        yield b,c
            else:
                for c in self.D[C]:
                    if not c or not le(c,h): continue
                    zc=c<<sh
                    if zc >= (1<<(7*N)) or not le(zc,h): continue
                    b=h-zc
                    if b in self.D[B]: yield b,c

def checks(T,h,D,db):
    v,q=T
    if not h or not v: return True
    e=at(h,1)
    if e<v:
        return h in D[e,max(0,q-v+e)]
    if q and h not in D[v,q-1]: return False
    missing=comb(v+1,2)-at(h,2)
    if missing and not q and h not in D[v,1]: return False
    small=(v-1,max(0,q-1))
    def compatible(X,Y):
        return any(le(c,e) and le(p,b) for b,c in X for e,p in Y)
    if v>=2 and missing>=2 and h not in D[v,2]:
        if missing>v: return False
        high=(v-missing,max(0,q-missing))
        X=list(db.opts(h,1,small,high))
        if not X or not compatible(X,list(db.opts(h,1,small,small))): return False
    if at(h,2)<=2*v-2:
        X=list(db.opts(h,1,small,small))
        if not compatible(X,X): return False
    if at(h,3)<=v+comb(v+1,2)-2:
        quad=(v,max(q,1))
        X=list(db.opts(h,1,small,quad))
        if not X or not compatible(X,list(db.opts(h,2,quad,small))): return False
    return True

def lexcontrols(T):
    v,q=T
    box=product(*(range(2 if j<q else 3) for j in range(v)))
    rows=[[] for _ in U(*T)]
    for x in box: rows[sum(x)].append(x)
    counts={(0,0)}
    for i,row in enumerate(rows):
        if i:
            pos={x:j+1 for j,x in enumerate(rows[i-1])}
            req=[0]
            for x in row:
                req.append(max([req[-1]]+[pos[x[:j]+(a-1,)+x[j+1:]]
                                          for j,a in enumerate(x) if a]))
        else:
            req=[0,0]
        counts={(h+(k<<(7*i)),k) for h,old in counts for k,r in enumerate(req) if old>=r}
    return {h for h,_ in counts}

def build():
    start=monotonic()
    types=[(v,q) for v in range(5) for q in range(min(2,v)+1)]
    D={T:raw(T) for T in types}
    ctl={T:lexcontrols(T) for T in types}
    it=0
    while True:
        db=SplitDB(D)
        E={}
        for T in types:
            good={h for h in D[T] if checks(T,h,D,db)}
            E[T]={h for h in good if linked(T,h) in good}
            lost=ctl[T]-E[T]
            assert not lost,(it,T,unpack(next(iter(lost))))
        print("pass",it,"four-cubic",len(D[4,0]),"->",len(E[4,0]),
              "seconds",round(monotonic()-start,1),flush=True)
        if all(D[T]==E[T] for T in types): break
        D=E
        it+=1
    print("final counts and lex controls:",[(T,len(E[T]),len(ctl[T])) for T in types])
    return E
'''
module_file = root / "four_audit.py"
if module_file.exists():
    assert module_file.read_text() == src
else:
    module_file.write_text(src)
ns = runpy.run_path(str(module_file))
D = ns["build"]()
import pickle, numpy as np
with (root/"four.pkl").open("wb") as f:
    pickle.dump(D,f)
h = tuple(map(int,np.load(root/"slice.npz")["control"]))
def conv(a,b):
    return tuple(sum(a[k]*b[i-k] for k in range(len(a)) if 0<=i-k<len(b))
                 for i in range(len(a)+len(b)-1))
U,pack,le=ns["U"],ns["pack"],ns["le"]
layers=list(map(pack,(U(4),U(3),conv((1,1),U(2)))))
assert all(x in D[4,0] for x in layers)
assert all(le(y,x) for x,y in zip(layers,layers[1:]))
assert pack(h)==sum(x<<(7*j) for j,x in enumerate(layers))
print("control nested 4-variable layers:",[ns["unpack"](x)[:9] for x in layers])
```
