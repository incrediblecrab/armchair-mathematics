```python
from collections import deque, Counter
from functools import lru_cache
from itertools import permutations
import base64, hashlib, time, zlib
import numpy as np

# Recompute the fixed point, rather than relying on a transcribed word list.
# A basis element has two rows, one for each possible low input on the
# first rung after fixing the low colour on the third rail.
start = time.monotonic()
T = [(a,b,d) for a in range(4) for b in range(4) if a != b
     for d in range(int(3 in (a,b)),2)]
ix = {t:i for i,t in enumerate(T)}
P = 18
N = P**3
pw = [1,P,P*P]
letters = [(0,1),(0,2),(1,2)]
ps = list(permutations(range(3)))
dig = [[s//p%P for p in pw] for s in range(N)]
def low(m,f):
    return sum(pw[i]*ix[(m>>i&1,1^(m>>i&1),f>>i&1)] for i in range(3))
def pack(x):
    return int.from_bytes(np.packbits(x,bitorder="little").tobytes(),"little")
def unpack(x):
    return np.unpackbits(np.frombuffer(x.to_bytes((N+7)//8,"little"),dtype=np.uint8),
                         bitorder="little")[:N].view(np.bool_)
def up(s):
    out=[s]
    for i,t in enumerate(dig[s]):
        if not T[t][2]:
            out += [x+pw[i] for x in out]
    return out
moves = {}
for t,(a,x,d) in enumerate(T):
    for u,(b,y,e) in enumerate(T):
        out=[]
        for h in range(4):
            for k in range(4):
                X=(a,x,y,h); Y=(b,y,x,k)
                if x==y or h==x or k==y or X.count(2)>1 or Y.count(2)>1:continue
                f=X.count(3); g=Y.count(3)
                if f+g-(x==3)-(y==3)>1:continue
                if d+f-(a==3)-(x==3)>1 or e+g-(b==3)-(y==3)>1:continue
                out.append((ix[(x,h,f)],ix[(y,k,g)]))
        moves[t,u]=out
edges=[]
for i,j in letters:
    src=[];dst=[]
    for s,ds in enumerate(dig):
        t,u=ds[i],ds[j]
        for v,w in moves[t,u]:
            targets=up(s+(v-t)*pw[i]+(w-u)*pw[j])
            src.extend([s]*len(targets));dst.extend(targets)
    edges.append((np.array(src,dtype=np.int32),np.array(dst,dtype=np.int32)))
inv=[np.argsort([sum(d[i]*pw[p[i]] for i in range(3)) for d in dig]) for p in ps]
@lru_cache(None)
def advance(r,l):
    src,dst=edges[l]
    out=np.zeros(N,dtype=np.bool_)
    out[dst[unpack(r)[src]]]=True
    return pack(out)
@lru_cache(None)
def permrow(r,p):
    return pack(unpack(r)[inv[p]])
def orb(rows):
    a,b=rows
    return tuple(set(z for p in range(6)
                     for t in [(permrow(a,p),permrow(b,p))] for z in (t,t[::-1])))
def sub(s,t):
    return (s[0]&t[0])==s[0] and (s[1]&t[1])==s[1]
def weight(s):return s[0].bit_count()+s[1].bit_count()

r0=tuple(advance(1<<low(m,7),0) for m in (1,2))
basis={}
seen=set()
Q=deque()
def insert(s,w):
    O=orb(s); key=min(O)
    if key in seen:return
    seen.add(key); n=weight(s)
    if any(m<=n and any(sub(v,t) for t in O)
           for v,(m,_) in basis.items()):return
    for v,(m,_) in list(basis.items()):
        if n<=m and any(sub(t,v) for t in O):del basis[v]
    basis[s]=(n,w);Q.append(s)
insert(r0,"0")
expanded=0
while Q:
    s=Q.popleft()
    if s not in basis:continue
    _,w=basis[s];expanded+=1
    for l in range(3):
        insert(tuple(advance(r,l) for r in s),w+str(l))
print("three-active-rail saturation: expanded",expanded,"orbits seen",len(seen),
      "minimal",len(basis),"max representative length",max(len(w) for _,w in basis.values()))

# Independent explicit post-fixed-point checks: same output permutation on
# both rows; swapping left rows is independent of that output permutation.
byweight=sorted((n,s) for s,(n,w) in basis.items())
def contains_basis(s):
    n=weight(s); O=orb(s)
    for m,u in byweight:
        if m>n:break
        if any(sub(u,t) for t in O):return True
    return False
assert contains_basis(r0)
assert all(contains_basis(tuple(advance(r,l) for r in s)) for s in basis for l in range(3))

# Only for the FINAL cap join, project to low outputs. Bit 8*m+f says
# low colour pattern m is possible when the right cap tolerates D on f.
def perm3(m,p):return sum(((m>>i)&1)<<p[i] for i in range(3))
def project(r):
    v=0
    for m in range(8):
        for f in range(8):
            if any(not (h&~f) and (r>>low(m,h))&1 for h in range(8)):
                v|=1<<(8*m+f)
    return v
@lru_cache(None)
def p64(r,j):
    p=ps[j]; z=0
    while r:
        b=r&-r;r-=b;k=b.bit_length()-1
        z|=1<<(8*perm3(k//8,p)+perm3(k%8,p))
    return z
def orbit64(s):
    return sorted({z for p in range(6) for t in [(p64(s[0],p),p64(s[1],p))]
                   for z in (t,t[::-1])})
keys={}
for s,(_,w) in basis.items():
    k=orbit64(tuple(map(project,s)))[0]
    if k not in keys or (len(w),w)<(len(keys[k]),keys[k]):keys[k]=w
B=[]
for s in sorted(keys,key=lambda s:(weight(s),s)):
    O=orbit64(s)
    if not any(sub(u,t) for u in B for t in O):B.append(s)
oriented=sorted({t for u in B for t in orbit64(u)})
assert all(any(sub(u,t) for u in B for t in orbit64(s)) for s in keys)
print("Projected relation orbits",len(keys),"minimal",len(B),"all orientations",len(oriented))
print("Representative rows (16-digit hex), then predecessor word:")
for (a,b) in B: print(f"{a:016x} {b:016x} {keys[a,b]}")
raw=b"".join(x.to_bytes(8,"little") for u in B for x in u)
print("Portable minimal obligations:",base64.b85encode(zlib.compress(raw,9)).decode())
print("Nonzero row-count distribution",sorted(Counter(sum(bool(x) for x in u) for u in oriented).items()))
print("Seconds",round(time.monotonic()-start,2))
```
