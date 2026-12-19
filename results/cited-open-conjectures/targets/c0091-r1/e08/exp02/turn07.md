```python
import itertools as it
import time, zlib
from collections import Counter
import numpy as np

start = time.monotonic()
D = tuple((a,b) for a in range(4) for b in range(4) if a != b)
di = {d:i for i,d in enumerate(D)}
states = tuple(it.product(range(12), repeat=3))
at = {s:i for i,s in enumerate(states)}
pairs = ((0,1),(0,2),(1,2))
pal = tuple(it.permutations(range(4)))
cm = np.array([[di[p[a],p[b]] for a,b in D] for p in pal],np.int16)
def canon(s):
    return min(zip(cm[:,s[0]],cm[:,s[1]],cm[:,s[2]]))
reps = sorted({canon(s) for s in states if D[s[0]][1] != D[s[1]][1]})
K = len(reps)
assert K == 55
zero = np.zeros(1729,np.uint64)
for i,s in enumerate(reps):
    zero[at[s]] = 1<<i
back = []
for i,j in pairs:
    pred = np.full((4,1729),1728,np.int32)
    for v,s in enumerate(states):
        b,x = D[s[i]]
        d,y = D[s[j]]
        if b == d:
            continue
        us = [a for a in range(4) if a!=b and len({a,d,x})==2]
        vs = [c for c in range(4) if c!=d and len({c,b,y})==2]
        for h,(a,c) in enumerate(it.product(us,vs)):
            t = list(s)
            t[i],t[j] = di[a,b],di[c,d]
            pred[h,v] = at[tuple(t)]
    back.append(pred)
def step(t,h):
    m = back[h]
    return t[m[0]]|t[m[1]]|t[m[2]]|t[m[3]]
def pack(t):
    return zlib.compress(t.tobytes(),1)
def unpack(b):
    return np.frombuffer(zlib.decompress(b),np.uint64)

root = pack(step(zero,0))
keys,idx,words = [root],{root:0},[(0,)]
for v,b in enumerate(keys):
    t = unpack(b)
    for h in range(3):
        q = pack(step(t,h))
        if q not in idx:
            idx[q] = len(keys)
            keys.append(q)
            words.append(words[v]+(h,))
assert len(keys)==21649
del idx

# A contained action lifts a positive four-colour certificate for the
# SAME literal boundary colours. No unrestricted witness state is pruned.
short = [i for i,w in enumerate(words) if 2<=len(w)<=5]
A = np.stack([unpack(keys[i]) for i in short])
rng = np.random.default_rng(413)
piv = np.stack([rng.choice(np.flatnonzero(row),24,replace=True) for row in A])
req = np.take_along_axis(A,piv,axis=1)
smallest = Counter()
missing = []
for i,b in enumerate(keys):
    t = unpack(b)
    possible = np.flatnonzero(np.all((t[piv]&req)==req,axis=1))
    for j in possible:
        if np.all((t&A[j])==A[j]):
            smallest[len(words[short[j]])] += 1
            break
    else:
        missing.append(i)
print("exact actions retained",len(keys),"short positive actions tested",len(short),
      "by shortest contained tested length",dict(sorted(smallest.items())),
      "not yet certified by representative length",dict(sorted(Counter(len(words[i]) for i in missing).items())),flush=True)

# Identify additional literal actions to check on the actual shores.
# Every listed nonminimal action gets an exact inclusion check against a
# smaller one. All exact relations remain stored.
pop = np.array([i.bit_count() for i in range(256)],np.uint8)
weight = lambda i: int(pop[unpack(keys[i]).view(np.uint8)].sum())
extra = []
extra_arrays = []
for i in sorted(missing,key=weight):
    t = unpack(keys[i])
    if not any(np.all((t&a)==a) for a in extra_arrays):
        extra.append(i)
        extra_arrays.append(t)
print("additional actions sufficient",len(extra),"representative lengths",
      dict(sorted(Counter(len(words[i]) for i in extra).items())),
      "first words",[''.join(map(str,words[i])) for i in extra[:16]],flush=True)

# Exact fixed-shore check for the extra actions. Place an ordered active
# triple at any three left ports; order the passive ports increasingly,
# since all 720 right orders will be tested. For each passive colour
# triple, store the mask of literal representative active inputs allowed
# at the left shore. Palette permutations act simultaneously on all tracks.
I = tuple(range(6))
perms = tuple(it.permutations(I))
ds = np.array([4*a+b for a,b in D],np.uint32)
k = np.arange(12**5,dtype=np.uint32)
raw = np.ones_like(k)
for h in I[1:]:
    raw |= ds[k%12]<<(4*h)
    k //= 12
def recol(r,p):
    m = np.array([4*p[d//4]+p[d%4] for d in range(16)],np.uint32)
    t = np.zeros_like(r)
    for h in I:
        t |= m[(r>>(4*h))&15]<<(4*h)
    return t
raw = np.sort(raw[raw<=recol(raw,(0,1,3,2))])
lut = np.full(1<<24,-1,np.int32)
for p in pal:
    lut[recol(raw,p)] = np.arange(len(raw),dtype=np.int32)
def shore(kind):
    if kind=='P':
        n,h = 5,0
        e = [(i,(i+1)%5) for i in range(5)]
        ports = list(range(5))
    else:
        n,h = 9,(8 if kind=='K23' else 4)
        e = [(0,1)]
        for x,(a,b) in enumerate([(0,2),(0,3),(1,2),(1,3),(2,3)],4):
            e += [(a,x),(x,b)]
        ports = list(range(4,9))
    return n+3,e+[(h,n),(n,n+1),(n+1,n+2),(n+2,n)],tuple([v for v in ports if v!=h]+[n+1,n+2]),(n,n+1,n+2)
def base(kind):
    n,e,P,tri = shore(kind)
    adj = [[] for _ in range(n)]
    for v,w in e:
        adj[v].append(w)
        adj[w].append(v)
    c = [-1]*n
    for v,z in zip(tri,range(3)):
        c[v] = z
    out = np.zeros(len(raw),bool)
    def dfs():
        if -1 not in c:
            r = np.zeros(1,np.uint32)
            for i,v in enumerate(P):
                ext = [z for z in range(4) if z!=c[v] and len({z}|{c[w] for w in adj[v]})==2]
                r = np.concatenate([r | np.uint32((4*c[v]+z)<<(4*i)) for z in ext])
            out[lut[r]] = True
            return
        v = max((u for u in range(n) if c[u]<0),key=lambda u:(sum(c[w]>=0 for w in adj[u]),len(adj[u]),-u))
        for z in range(4):
            if any(c[w]==z for w in adj[v]):
                continue
            c[v]=z
            if all(len(adj[w])<3 or any(c[t]<0 for t in adj[w]) or len({c[t] for t in adj[w]})==2 for w in adj[v]):
                dfs()
            c[v]=-1
    dfs()
    return out

B = [base(g) for g in ('P','K02','K23')]
assert [int(t.sum()) for t in B] == [4508,20856,22279]
active,passive = ds[np.array(reps)],ds[np.array(states)]
bits = np.left_shift(np.uint64(1),np.arange(K,dtype=np.uint64))[:,None]
left = {}
for layout in it.permutations(I,3):
    rest = sorted(set(I)-set(layout))
    a = sum(active[:,j]<<(4*h) for j,h in enumerate(layout))
    p = sum(passive[:,j]<<(4*h) for j,h in enumerate(rest))
    ix = lut[a[:,None]|p[None,:]]
    for g,T in enumerate(B):
        mask = np.bitwise_or.reduce(np.where(T[ix],bits,np.uint64(0)),axis=0)
        left.setdefault(mask.tobytes(),[]).append((g,layout))
assert sum(map(len,left.values()))==360
left = [np.frombuffer(k,np.uint64) for k in left]
print("distinct literal input tables across 360 left layouts",len(left),flush=True)

order = rng.permutation(len(raw))
digit = np.full(16,-1,np.int16)
digit[ds] = np.arange(12,dtype=np.int16)
def block(r):
    d = [(r>>(4*h))&15 for h in I]
    flip = [((q&3)<<2)|(q>>2) for q in d]
    a = [cm[:,digit[q]] for q in d]
    ii = (12*a[0]+a[1])*12+a[2]
    pp = (12*a[3]+a[4])*12+a[5]
    M = np.empty((len(r),3,720),bool)
    for j,p in enumerate(perms):
        ix = lut[sum(flip[h]<<(4*i) for i,h in enumerate(p))]
        for g,T in enumerate(B):
            M[:,g,j]=T[ix]
    return ii,pp,np.packbits(M.reshape(len(r),2160),axis=1)

blocks = []
def getblock(k):
    if k==len(blocks):
        blocks.append(block(raw[order[4096*k:4096*(k+1)]]))
    return blocks[k]

done = []
for i in sorted(extra,key=lambda v:len(words[v])):
    if time.monotonic()-start>265:
        break
    t = unpack(keys[i])
    need = {j:np.zeros(270,np.uint8) for j in range(len(left))}
    for k in range((len(raw)+4095)//4096):
        ii,pp,M = getblock(k)
        activeout = t[ii]
        for j in list(need):
            good = np.any((activeout & left[j][pp])!=0,axis=0)
            need[j] |= np.bitwise_or.reduce(M[good],axis=0,initial=np.uint8(0))
            if np.all(need[j]==255):
                del need[j]
        if not need:
            break
    if need:
        print("actual four-empty joins",words[i],sum(2160-int(np.unpackbits(x).sum()) for x in need.values()),flush=True)
        break
    done.append(i)
    if len(done)<=8 or len(done)%25==0:
        print("verified extra",len(done),"word",words[i],"probe blocks",k+1,flush=True)
print("extra actions verified on all 777600 labelled layouts and gluings each",len(done),"of",len(extra),
      "all three-track runs certified",len(done)==len(extra),"elapsed seconds",int(time.monotonic()-start),flush=True)
```
