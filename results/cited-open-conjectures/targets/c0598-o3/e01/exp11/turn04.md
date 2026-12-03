```python
from itertools import product
from functools import lru_cache
from collections import Counter
import time

start = time.monotonic()
# At a fixed target clique F, each incident edge table is a pair A subset M:
# A = offsets on all sheets; M = offsets available on the robber's sheet.
# Translating a word is harmless for this local test: the other cops can
# choose their two residues independently after seeing the robber in R.
def rot(m,d):
    return ((m<<d)|(m>>(7-d))) & 127
def pack(m,a):
    return m | (a<<7)
def rotations(w):
    return [pack(rot(w&127,d),rot(w>>7,d)) for d in range(7)]
def reflect(w):
    def neg(m):
        return sum(1<<((-i)%7) for i in range(7) if m>>i&1)
    return pack(neg(w&127),neg(w>>7))
def trits(w):
    return ''.join(str(((w>>i)&1)+((w>>(7+i))&1)) for i in range(7))

# A missing clique pair is already a three-cop win: station two guards on
# the complementary cliques, then walk the third cop to the robber's clique.
W=set()
for v in product(range(3),repeat=7):
    m=sum(1<<i for i,z in enumerate(v) if z)
    a=sum(1<<i for i,z in enumerate(v) if z==2)
    if m: W.add(min(rotations(pack(m,a))))
W=sorted(W)
n=len(W)
ix={w:j for j,w in enumerate(W)}
ref=[ix[min(rotations(reflect(w)))] for w in W]
Rs=[rotations(w) for w in W]
U=(1<<n)-1

# cover[x] gives all word types whose translate contains every required
# bit of x. The low seven bits and the high seven bits are separate demands.
cover=[0]*(1<<14)
for j,r in enumerate(Rs):
    for w in set(r):
        q=w
        while True:
            cover[q] |= 1<<j
            if not q: break
            q=(q-1)&w

# fail[i][j] contains k if translates of j and k cannot jointly cover i.
fail=[]
for w in W:
    row=[]
    for r in Rs:
        ok=0
        for v in r: ok |= cover[w&~v]
        row.append(U ^ ok)
    fail.append(row)

def bits(v):
    while v:
        t=v&-v
        yield t.bit_length()-1
        v-=t

bad=[]
B=[[0]*n for _ in W]
for i in range(n):
    for j in range(i,n):
        cand = fail[i][j] & fail[j][i] & -(1<<j)
        for k in bits(cand):
            if fail[k][i]>>j&1:
                bad.append((i,j,k))
                for x,y,z in ((i,j,k),(i,k,j),(j,k,i)):
                    B[x][y] |= 1<<z
                    B[y][x] |= 1<<z
print("nonempty necklaces",n,"unordered triples with repetition",n*(n+1)*(n+2)//6,
      "resist every switch at this target",len(bad),flush=True)
active=sorted(set(x for row in bad for x in row))
print("active necklaces",len(active),"all-binary exceptions",
      sum(all(W[x]>>7==0 for x in row) for row in bad),
      "examples",[[trits(W[i]) for i in row] for row in bad[:8]],flush=True)

# For an edge i<j choose the oriented necklace giving differences x_j-x_i.
# Incident edges at target j use that necklace directly and at i its reflection.
# Below (a,b,c) denote instead the three necklaces measured INTO vertex 0;
# d,e point into vertex 1, and f points into vertex 2.
# All permutations of vertices 1,2,3 are allowed, hence a<=b<=c.
# Disallow a quick win at all four target cliques simultaneously.
@lru_cache(None)
def reflected_set(v):
    return sum(1<<ref[i] for i in bits(v))
pairs=[sum(1<<j for j in range(n) if B[i][j]) for i in range(n)]
total=0
examples=[]
finished=0
for a,b,c in bad:
    if time.monotonic()-start>210: break
    aa,bb,cc=ref[a],ref[b],ref[c]
    for d in bits(pairs[aa] & reflected_set(pairs[bb])):
        fset=B[bb][ref[d]]
        for e in bits(B[aa][d] & reflected_set(pairs[cc])):
            fs=fset & reflected_set(B[cc][ref[e]])
            total+=fs.bit_count()
            if fs and len(examples)<10:
                f=next(bits(fs))
                examples.append((a,b,c,d,e,f))
    finished+=1
print("sorted first-clique triples completed",finished,"/",len(bad),
      "compatible normalized six-necklace assignments",total,flush=True)
for row in examples:
    print("compatible",row,[trits(W[i]) for i in row],flush=True)

# Independently verify the local reduction on representatives by literal
# neighborhoods, with three sheets so an off-sheet exit is really checked.
def direct_ok(i,j,k):
    def neighbors(w,d):
        return {(b,t) for b in range(7) for t in range(3)
                if (w>>((b-d)%7 + (7 if t else 0)))&1}
    r=neighbors(W[i],0)
    return any(r<=neighbors(W[j],u)|neighbors(W[k],v)
               for u in range(7) for v in range(7))
samples=list(bad[:30])+[(i,(3*i+7)%n,(13*i+1)%n) for i in range(0,n,3)]
for i,j,k in samples:
    for x,y,z in ((i,j,k),(j,k,i),(k,i,j)):
        assert direct_ok(x,y,z) == (not (fail[x][y]>>z&1))
print("direct checks",3*len(samples),"seconds",round(time.monotonic()-start,2))
```
