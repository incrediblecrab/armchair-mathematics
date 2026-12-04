```python
from itertools import product, permutations
from collections import defaultdict
from functools import lru_cache
import base64, json, zlib

# Test whether one explicit rim word of each size suffices for EVERY filling.
# Keep the raw 44 labels (40 path tiles and four rotated slits).
P = list(permutations(range(4)))
traces = [t for t in product(range(4), repeat=4)
          if list(dict.fromkeys(t)) == list(range(len(set(t))))]
slit = json.loads(zlib.decompress(base64.b85decode(
    b"c-o7Oj@3a&W~L?v<~l&q+z?2b8W`ggGc`7aX@M}2gy6hb0Q77a*#")))
def maxima(A):
    return [x for x in A if not any(x != y and x & y == x for y in A)]
def mask(xs):
    a=0
    for x in xs: a |= x
    return a
def pathrows(L,M):
    p = (0,2) if L==1 else (0,4,2)
    n = 4+(L==2)
    edges = [(0,1),(1,2),(2,3),(3,0)]
    for j in range(L):
        a,b=p[j:j+2]
        edges.append((a,b))
        for k,h in enumerate((1,3)):
            edges.extend(((a,h),(b,h)))
            if (M>>(2*j+k))&1:
                edges.extend(((a,n),(b,n),(h,n)))
                n+=1
    adj=[set() for _ in range(n)]
    for a,b in edges: adj[a].add(b); adj[b].add(a)
    out=[]
    for t in traces:
        rows=set()
        for u in product((1,2,4,8),repeat=n-4):
            c=tuple(1<<x for x in t)+u
            m=[mask(c[v] for v in ns) for ns in adj]
            if all(x.bit_count()>=min(3,len(ns)) for x,ns in zip(m[4:],adj[4:])):
                rows.add(sum(x<<(4*i) for i,x in enumerate(m[:4])))
        out.append(maxima(rows))
    return out

Ts=[defaultdict(int) for _ in range(256)]
one=[{},{}]
cap = lambda x: 15 if x.bit_count()>=3 else x
cm={p:[cap(mask(1<<p[c] for c in range(4) if x>>c&1)) for x in range(16)] for p in P}
def register(rows,d,idx):
    for t,R in zip(traces,rows):
        seen=set()
        for p in P:
            u=[0]*4
            for j in range(4): u[(j+d)%4]=p[t[j]]
            q=64*u[0]+16*u[1]+4*u[2]+u[3]
            if q in seen: continue
            seen.add(q)
            for row in R:
                a=[0]*4
                for j in range(4): a[(j+d)%4]=cm[p][row>>(4*j)&15]
                lm,rm=a[0]+16*a[3],a[1]+16*a[2]
                Ts[q][lm,rm] |= 1<<idx
                if idx<2: one[idx][q]=(lm,rm)

i=0
for L in (1,2):
    for M in range(1<<(2*L)):
        R=pathrows(L,M)
        for d in (0,1):
            register(R,d,i); i+=1
for d in range(4): register(slit,d,40+d)
T=[[(l,r,b) for (l,r),b in dic.items()] for dic in Ts]
G=[[(x&15).bit_count()>=3 and (x>>4).bit_count()>=3 for x in range(256)]][0]
@lru_cache(None)
def wing(q,left,right):
    return mask(b for l,r,b in T[q] if G[l|left] and G[r|right])
def bits(B):
    while B:
        a=B&-B; yield a.bit_length()-1; B-=a
@lru_cache(None)
def spread(B):
    return sum(1<<(44*i) for i in bits(B))
N=(1<<40)-1
S=15<<40
allac=spread(N|S)*(N|S)
withslit=(spread(S)*(N|S)) | (spread(N)*S)
target=[withslit]*40 + [allac]*4
def solve(rim):
    reached=[[0]*44 for _ in range(8)]
    def total():
        return [sum((v&t).bit_count() for v,t in zip(row,target)) for row in reached]
    trials=0
    for out in product(range(4),repeat=6):
        Q=[64*rim[j]+16*rim[(j+1)%6]+4*out[(j+1)%6]+out[j] for j in range(6)]
        for z in range(4):
            trials+=1; Z=1<<z
            for d in range(8):
                A,B,C=[one[d>>j&1][Q[3+j]] for j in range(3)]
                if not G[A[1]|B[0]|Z] or not G[B[1]|C[0]|Z]: continue
                x,y=C[1]|Z,A[0]|Z
                V=reached[d]
                for lm,rm,bs in T[Q[1]]:
                    a=wing(Q[0],x,lm|Z)
                    if a:
                        c=wing(Q[2],rm|Z,y)
                        if c:
                            ac=spread(a)*c
                            for b in bits(bs): V[b]|=ac
        if trials%256==0 and total()==[21184]*8: break
    return trials,total()
for word in ("010101","012012","012301"):
    print("rim word, skeletons tried, labeled fillings covered by plain word:",
          word,*solve(tuple(map(int,word))),flush=True)
```
