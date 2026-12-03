```python
from itertools import product, combinations
from functools import lru_cache
from time import monotonic

start = monotonic()
LF = [tuple(map(int,f)) for f in "019 089 126 167 179 236 345 356 789".split()]
LM = [f for f in LF if f not in [(0,8,9),(7,8,9)]]
N = [{u for f in LF if v in f for u in f if u!=v} for v in range(10)]
covered = set().union(*map(set,LM))
assert set(range(8)) <= covered
W = set()
for tail in product(range(4),repeat=8):
    x = (0,1)+tail
    d = {}
    if tuple(d.setdefault(c,len(d)) for c in x[:8])!=x[:8]: continue
    if all(len({x[v] for v in f})==3 for f in LM) and all(
        len({x[u] for u in N[v]})>=min(3,len(N[v]))
        for v in range(10) if v not in covered):
        W.add(x[:8])
W = sorted(W)
assert len(W)==32
bad = {(v,u) for v in range(8) for u in N[v] if v+1<u<8}

# Root the disk on seam edge 01. The other boundary path has labels
# 1,2,3,4,5,6,7, arbitrarily many private vertices, 0.
tag = [1,2,3,4,5,6,7,None,0]
star = 7
def legal(i,j):
    a,b = tag[i],tag[j]
    return a is None or b is None or tuple(sorted((a,b))) not in bad

L = (1,2,4,8,3,5,9,6,10,12,15)
def cap(x): return 15 if x.bit_count()>=3 else x
@lru_cache(None)
def box(t):
    r = 0
    for v in product(*[[j for j,s in enumerate(L) if s&m==s] for m in t]):
        i=0
        for j in v: i=11*i+j
        r |= 1<<i
    return r
@lru_cache(None)
def maximal(q,k):
    t=[]
    while q:
        i=q.bit_length()-1
        z=[]
        for _ in range(k):
            i,j=divmod(i,11); z.append(L[j])
        x=tuple(reversed(z))
        t.append(x)
        q &= ~box(x)
    return tuple(t)

# A local table has 16 rows indexed by endpoint colors. A global table
# has one local table per left word, or per (left word,hub color).
values=[]; ids={}
def intern(rows):
    t=tuple(rows)
    if t not in ids:
        ids[t]=len(values); values.append(t)
    return ids[t]
Z=intern([0]*16)
@lru_cache(None)
def sub(a,b):
    return a==Z or a==b or (b!=Z and all(q&r==q for q,r in zip(values[a],values[b])))
def put(D,T,tree):
    if any(all(sub(a,b) for a,b in zip(U,T)) for U in D): return False
    for U in list(D):
        if all(sub(b,a) for a,b in zip(U,T)): del D[U]
    D[T]=tree
    return True
def edge(i,j):
    def one(w):
        t=[0]*16
        for a in range(4) if i==star else [w[tag[i]]]:
            for b in range(4) if j==star else [w[tag[j]]]:
                t[4*a+b]=box((1<<b if i==star else 15,1<<a if j==star else 15))
        return intern(t)
    return tuple(map(one,W))
@lru_cache(None)
def nonzero(t):
    return tuple((i//4,i%4,q) for i,q in enumerate(values[t]) if q)
@lru_cache(None)
def join(A,B,op):
    if not A or not B: return Z
    t=[0]*16
    for a,c,p in nonzero(A):
        for d,b,q in nonzero(B):
            if c!=d: continue
            if op==3: # append wheel sectors; do not test the hub
                for u,v,h in maximal(p,3):
                    for w,z,g in maximal(q,3):
                        if (v|w).bit_count()>=3:
                            t[4*a+b] |= box((u,z,cap(h|g)))
            elif op==2: # marked root triangle
                if len({a,b,c})==3: t[4*a+b] |= box((15,15))
            else:
                for u,v in maximal(p,2):
                    for w,z in maximal(q,2):
                        if (v|w).bit_count()>=(2 if op==0 else 3):
                            t[4*a+b] |= box((cap(u|1<<b),cap(z|1<<a)))
    return intern(t)
@lru_cache(None)
def sector(A,h,m):
    t=[0]*16
    for a,b,p in nonzero(A):
        if m:
            if len({a,b,h})==3: t[4*a+b]=box((15,15,15))
        else:
            for u,v in maximal(p,2):
                t[4*a+b] |= box((cap(u|1<<h),cap(v|1<<h),cap((1<<a)|(1<<b))))
    return intern(t)
@lru_cache(None)
def close(A,h,m):
    t=[0]*16
    for a,b,p in nonzero(A):
        if m:
            if len({h,a,b})==3: t[4*a+b]=box((15,15))
        else:
            for u,v,g in maximal(p,3):
                if g==15: t[4*a+b] |= box((cap(u|1<<b),cap(v|1<<a)))
    return intern(t)
@lru_cache(None)
def choice(ts):
    t=[0]*16
    for s in ts:
        for i,q in enumerate(values[s]): t[i]|=q
    return intern(t)
def merged(A,B,op):
    return tuple(join(a,b,op) for a,b in zip(A,B))
def newsector(A,m):
    return tuple(sector(a,h,m) for a in A for h in range(4))
def closed(A,m):
    return tuple(choice(tuple(close(A[4*i+h],h,m) for h in range(4))) for i in range(len(W)))

# E: bare edge; P: polygon with >=1 face; S: one sector;
# C: chain with >=2 sectors; D: disk with exactly one interior vertex.
E={}; P={}; S={}; C={}; D={}
def fixed(F, generate):
    seen=set()
    while True:
        n=0
        for A,B,op,x,y in generate():
            key=(A,B,op)
            if key in seen: continue
            seen.add(key)
            n+=put(F,merged(A,B,op),(op,x,y))
            if len(seen)%512==0 and monotonic()-start>265:
                raise TimeoutError
        if not n: return
def main():
    intervals=[(i,i+d) for d in range(9) for i in range(9-d) if d or i==star]
    for i,j in intervals:
        ij=i,j
        E[ij]={}; P[ij]={}; S[ij]={}; C[ij]={}; D[ij]={}
        ks=[k for k in range(i,j+1) if i<k<j or k==star]
        ok=legal(i,j)
        if ok and (j==i+1 or ij in [(star,star),(6,8)]):
            E[ij][edge(i,j)]=('e',i,j)
        def polys(ab):
            return [(a,x,True) for a,x in E[ab].items()]+[(a,x,False) for a,x in P[ab].items()]
        def pgen():
            for k in ks:
                for a,x,e in polys((i,k)):
                    for b,y,f in polys((k,j)):
                        for op in (0 if e and f else 1,2):
                            yield a,b,op,x,y
        if ok: fixed(P[ij],pgen)
        for a,x,_ in polys(ij):
            for m in (0,1): put(S[ij],newsector(a,m),('s',m,x))
        def cgen():
            for k in ks:
                for F in (S,C):
                    for a,x in list(F[i,k].items()):
                        for b,y in list(S[k,j].items()):
                            yield a,b,3,x,y
        fixed(C[ij],cgen)
        if ok:
            for a,x in C[ij].items():
                for m in (0,1): put(D[ij],closed(a,m),('h',m,x))
            def dgen():
                for k in ks:
                    for a,x in list(D[i,k].items()):
                        for b,y,_ in polys((k,j)):
                            for op in (1,2): yield a,b,op,x,y
                    for a,x,_ in polys((i,k)):
                        for b,y in list(D[k,j].items()):
                            for op in (1,2): yield a,b,op,x,y
            fixed(D[ij],dgen)
        print("interval",ij,"minima E P S C D",*[len(F[ij]) for F in (E,P,S,C,D)],
              "local tables",len(values),"seconds",round(monotonic()-start,2),flush=True)
        if monotonic()-start>265: raise TimeoutError
    hist={}
    trees={}
    for T,x in D[0,8].items():
        n=sum(t!=Z for t in T)
        hist[n]=hist.get(n,0)+1; trees[n]=x
    print("ALL ORDERS: root minimal languages by word count",sorted(hist.items()),flush=True)
    print("smallest language representative",trees[min(hist)],flush=True)
try: main()
except TimeoutError: print("budget reached",flush=True)
```
