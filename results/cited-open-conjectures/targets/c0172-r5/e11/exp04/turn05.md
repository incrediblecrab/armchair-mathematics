```python
from itertools import product, permutations
from collections import defaultdict
from functools import lru_cache
import base64, json, zlib

def union(xs):
    a=0
    for x in xs: a |= x
    return a

traces=[t for t in product(range(4),repeat=4)
        if tuple(dict.fromkeys(t))==tuple(range(len(set(t))))]
P=list(permutations(range(4)))
slit=json.loads(zlib.decompress(base64.b85decode(
    b"c-o7Oj@3a&W~L?v<~l&q+z?2b8W`ggGc`7aX@M}2gy6hb0Q77a*#")))
def pathrows(L,M):
    p=(0,2) if L==1 else (0,4,2)
    n=4+(L==2)
    edges=[(0,1),(1,2),(2,3),(3,0)]
    for j in range(L):
        a,b=p[j:j+2]
        edges.append((a,b))
        for k,h in enumerate((1,3)):
            edges.extend(((a,h),(b,h)))
            if M & (1<<(2*j+k)):
                edges.extend(((a,n),(b,n),(h,n)))
                n+=1
    adj=[set() for _ in range(n)]
    for a,b in edges:
        adj[a].add(b); adj[b].add(a)
    out=[]
    for t in traces:
        R=set()
        for u in product((1,2,4,8),repeat=n-4):
            c=tuple(1<<x for x in t)+u
            m=[union(c[v] for v in ns) for ns in adj]
            if all(x.bit_count()>=min(3,len(ns)) for x,ns in zip(m[4:],adj[4:])):
                R.add(sum(x<<(4*i) for i,x in enumerate(m[:4])))
        out.append([x for x in R if not any(x!=y and x&y==x for y in R)])
    return out

T=[defaultdict(int) for _ in range(256)]
plain=[{},{}]
labels=[]
cm={p:[15 if x.bit_count()>=3 else union(1<<p[c] for c in range(4) if x>>c&1)
       for x in range(16)] for p in P}
def add(label,rows,d):
    idx=len(labels); labels.append(label)
    dest=[(d+j)%4 for j in range(4)]
    for t,R in zip(traces,rows):
        seen=set()
        for p in P:
            u=[0]*4
            for j in range(4): u[dest[j]]=p[t[j]]
            q=64*u[0]+16*u[1]+4*u[2]+u[3]
            if q in seen: continue
            seen.add(q)
            for row in R:
                a=[0]*4
                for j in range(4): a[dest[j]]=cm[p][row>>(4*j)&15]
                l,r=a[0]+16*a[3],a[1]+16*a[2]
                T[q][l,r] |= 1<<idx
                if idx<2: plain[idx][q]=(l,r)
for L in (1,2):
    for M in range(1<<(2*L)):
        R=pathrows(L,M)
        for d in (0,1): add((L,M,d),R,d)
for d in range(4): add(("S",0,d),slit,d)
T=[[(l,r,b) for (l,r),b in dic.items()] for dic in T]
# Equal rim colors can be normalized to 0; q then runs over just the two outer colors.
local=union(b for q in range(16) for l,r,b in T[q])
def bits(x):
    while x:
        a=x&-x; yield a.bit_length()-1; x-=a
expected=union(1<<i for i,(L,M,d) in enumerate(labels)
               if (d%2==1 if L=="S" else not (M & (1<<d))))
assert local==expected
print("same-color rim edge locally possible labels (L,markmask,rotation):",
      [labels[i] for i in bits(local)],flush=True)

G=[(x&15).bit_count()>=3 and (x>>4).bit_count()>=3 for x in range(256)]
@lru_cache(None)
def wing(q,left,right):
    return union(b for l,r,b in T[q] if G[l|left] and G[r|right])
@lru_cache(None)
def spread(B):
    return sum(1<<(44*i) for i in bits(B))
def target(U):
    S=U&(15<<40)
    ac=spread(U)*U
    acs=(spread(S)*U)|(spread(U)*S)
    return [0 if not U&(1<<i) else ac if S&(1<<i) else acs for i in range(44)]
full=target((1<<44)-1)
mono=target(local)
def counts(H):
    return [sum((v&t).bit_count() for v,t in zip(row,full)) for row in H]
def solve(rim,goal):
    R=[[0]*44 for _ in range(8)]
    def done():
        return all(all(v&t==t for v,t in zip(row,goal)) for row in R)
    for it,o in enumerate(product(range(4),repeat=6),1):
        q=[64*rim[j]+16*rim[(j+1)%6]+4*o[(j+1)%6]+o[j] for j in range(6)]
        for d in range(8):
            A,B,C=[plain[(d>>j)&1][q[j+3]] for j in range(3)]
            for Z in (1,2,4,8):
                if not G[A[1]|B[0]|Z] or not G[B[1]|C[0]|Z]: continue
                x,y=C[1]|Z,A[0]|Z
                V=R[d]
                for lm,rm,b in T[q[1]]:
                    a=wing(q[0],x,lm|Z)
                    if a:
                        c=wing(q[2],rm|Z,y)
                        if c:
                            ac=spread(a)*c
                            for i in bits(b): V[i] |= ac
        if it%128==0 and done(): break
    return R
R=solve((0,)*6,mono)
assert all(all((v&t)==m for v,t,m in zip(row,full,mono)) for row in R)
print("exact monochromatic classification, counts per plain word:",counts(R),flush=True)

# A universal two-color word must alternate on sides 0,1,2:
# on any one of them we can put a slit orientation forbidding equal rim ends.
both=[[0]*44 for _ in range(8)]
for suffix in product(range(2),repeat=2):
    rim=(0,1,0,1)+suffix
    R=solve(rim,full)
    for d in range(8):
        for i in range(44): both[d][i] |= R[d][i]
    print("fixed two-color rim word", ''.join(map(str,rim)),counts(R),flush=True)
print("union of the four words:",counts(both),flush=True)
```
