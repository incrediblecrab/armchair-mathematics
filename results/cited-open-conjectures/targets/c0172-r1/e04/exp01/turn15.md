```python
from itertools import product
from functools import lru_cache
from collections import Counter
from time import monotonic

# Complete the short-cycle cases for wheel cores, then cut such a core
# open at a vertex to test whether it can be used as an interior block.
t0 = monotonic()
C = range(4)
cap = tuple(15 if m.bit_count() >= 3 else m for m in range(16))
def bm(cs): return sum(1<<c for c in set(cs))

def maximal(rows):
    out = []
    for r in sorted(set(rows),key=lambda q:-sum(i.bit_count() for i in q)):
        if not any(all(a&b==a for a,b in zip(r,s)) for s in out):
            out.append(r)
    return tuple(sorted(out))

@lru_cache(None)
def single(w,x,z,Z):
    out = []
    for mid in product(C,repeat=len(w)-1):
        cs = (z,)+mid+(Z,)
        X = bm(cs)
        seen = [1<<x]*len(cs)
        for i,t in enumerate(w):
            a,b = cs[i:i+2]
            seen[i] |= 1<<b
            seen[i+1] |= 1<<a
            if t=="1":
                if len({a,b,x})!=3: break
                X = seen[i] = seen[i+1] = 15
        else:
            if all(cap[q]==15 for q in seen[1:-1]):
                out.append((cap[X],cap[seen[0]],cap[seen[-1]]))
    return maximal(out)

@lru_cache(None)
def double(w,h,Z,x,y):
    out = []
    for mid in product(C,repeat=len(w)-1):
        cs = (x,)+mid+(y,)
        H = K = bm(cs)
        seen = [(1<<h)|(1<<Z)]*len(cs)
        for i,t in enumerate(map(int,w)):
            a,b = cs[i:i+2]
            seen[i] |= 1<<b
            seen[i+1] |= 1<<a
            if t&1:
                if len({a,b,h})!=3: break
                H = seen[i] = seen[i+1] = 15
            if t&2:
                if len({a,b,Z})!=3: break
                K = seen[i] = seen[i+1] = 15
        else:
            if all(cap[q]==15 for q in seen[1:-1]):
                out.append((cap[H],cap[K],cap[seen[0]],cap[seen[-1]]))
    return maximal(out)

sw = ("0","1","00","000","0000")
dw = ("0","1","2","3","00","01","02","03","10","11","20","22","30","33",
      "000","001","002","003","010","020","100","200","300","333","0000")
hubsets = (1,3,5,9,15)
states = list(product(C,C,range(2),range(2),hubsets))
ix = {q:i for i,q in enumerate(states)}
initial = [ix[0,z,e,f,1] for z,e,f in product((0,1,3),range(2),range(2))]
target = [ix[0,z,e,f,15] for z,e,f in product((0,1,3),range(2),range(2))]

@lru_cache(None)
def down(y,Z,e,f,H):
    return sum(1<<ix[y,Z,a,b,h] for a in range(e+1) for b in range(f+1)
               for h in hubsets if h&H==h)

def unit(s,d):
    M = [0]*len(states)
    for x,z,y,Z in product(C,repeat=4):
        for X,A,B in single(s,x,z,Z):
            for H,K,L,R in double(d,3,Z,x,y):
                need_x = int(cap[X|L|8|(1<<z)]!=15)
                need_z = int(cap[A|(1<<x)]!=15)
                ey,fZ = int(R==15),int(cap[B|K]==15)
                for h in hubsets:
                    outs = down(y,Z,ey,fZ,cap[h|H])
                    for e in range(need_x,2):
                        for f in range(need_z,2):
                            M[ix[x,z,e,f,h]] |= outs
    return tuple(M)

def below(A,B): return all(a&b==a for a,b in zip(A,B))
def insert(bucket,A,tag):
    if any(below(B,A) for B,_ in bucket): return
    bucket[:] = [(B,t) for B,t in bucket if not below(A,B)]
    bucket.append((A,tag))

units, longunits = [],[]
for s,d in product(sw,dw):
    mat = unit(s,d)
    insert(units,mat,(s,d))
    if len(s)>=2 and len(d)>=2: insert(longunits,mat,(s,d))
print("minimal ordinary units",len(units),"minimal both-long units",len(longunits),
      [t for _,t in longunits],flush=True)

@lru_cache(maxsize=131072)
def spread(m,R):
    out = 0
    while m:
        b = m&-m
        out |= R[b.bit_length()-1]
        m ^= b
    return out

def closed(ms):
    return any(spread(1<<i,ms[0]) and reach(1<<i,ms)>>j&1
               for i,j in zip(initial,target))

def reach(m,ms):
    for M in ms: m=spread(m,M)
    return m

# With just two cuts, a length-one inner arc would make its two ends
# adjacent to BOTH rim cut vertices, giving a nonfacial triangle on the
# other side. The same argument applies to a length-one outer arc.
for size,choices in ((2,longunits),(3,units)):
    gaps = [tuple(x[1] for x in seq) for seq in product(choices,repeat=size)
            if not closed(tuple(x[0] for x in seq))]
    print("closed wheel cuts",size,"minimal cycles",len(choices)**size,
          "strategy gaps",len(gaps),"first",gaps[:3],flush=True)

# Full transfer relations, rather than only the images of cyclic initial
# states: can an arbitrary long string of middle units be replaced by a
# finite list independently of its two boundary gadgets?
matrices = [A for A,t in units]
@lru_cache(maxsize=131072)
def sp(m,j):
    R=matrices[j]
    out=0
    while m:
        b=m&-m
        out |= R[b.bit_length()-1]
        m ^= b
    return out
def mul(A,j): return tuple(sp(m,j) for m in A)
B = units.copy()
expanded=set()
for rnd in range(30):
    todo=[(A,p) for A,p in B if A not in expanded]
    if not todo: break
    for A,p in todo:
        expanded.add(A)
        for j in range(len(units)): insert(B,mul(A,j),("append",p,j))
        if monotonic()-t0>155: break
    print("full transfer round",rnd+1,"basis",len(B),"expanded",len(expanded),
          "elapsed",round(monotonic()-t0,2),flush=True)
    if monotonic()-t0>155: break
isclosed=all(A in expanded for A,p in B)
print("middle nonempty words: closed",isclosed,"final basis size",len(B),
      "identity handled separately",flush=True)

# One nonempty sector away from the attachment x: close two double fans
# from x to y and from y to x along a single sector at y. The wheel hub
# h and y are forgotten only after unioning their neighbor-color masks.
# x,a,b are kept; this is a stronger test than mere disk colorability.
queries = []
for s in sw[2:]:
    rows = [(a,b,H,A,B) for a,b in product(C,repeat=2) for H,A,B in single(s,3,a,b)]
    queries.append(rows)

def open_one(d,s,D):
    profiles = {}
    for a,b in product(C,repeat=2):
        out = set()
        for h,y in product(C,repeat=2):
            left=double(d,h,a,3,y)
            right=double(D,h,b,y,3)
            if not left or not right: continue
            for Y,A,B in single(s,y,a,b):
                for H,K,X,L in left:
                    for I,J,R,W in right:
                        if cap[H|I]==15 and cap[L|Y|R]==15:
                            out.add((cap[X|W],cap[K|A],cap[B|J]))
        profiles[a,b]=maximal(out)
    return [all(any(H&X==H and A&Y==A and B&Z==B for X,Y,Z in profiles[a,b])
                for a,b,H,A,B in q) for q in queries]

hist=Counter()
gaps=[]
for d,s,D in product(dw[4:],sw[2:],dw[4:]):
    match=tuple(open_one(d,s,D))
    hist[match]+=1
    if not any(match): gaps.append((d,s,D))
print("one-sector rooted wheel blocks: cases",sum(hist.values()),
      "coverage of 00,000,0000",sorted(hist.items()),
      "sector-basis gaps",len(gaps),"first",gaps[:4],
      "seconds",round(monotonic()-t0,2))
```
