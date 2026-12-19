```python
from itertools import permutations
from math import gcd
import numpy as np

bases = []
for a in range(1,16):
    for b in range(1,16):
        if b == a: continue
        s = (0,a,b,a^b)
        for c in range(1,16):
            if c in s: continue
            h = s + tuple(x^c for x in s)
            for d in range(1,16):
                if d not in h: bases.append(h + tuple(x^d for x in h))
G = (np.array(bases,np.uint8)[:,None,:] ^ np.arange(16,dtype=np.uint8)[None,:,None]).reshape(-1,16)
assert len(G)==322560
seeds = [
    list(range(16)),
    [0,1,2,3,4,5,6,7,8,9,12,13,10,11,14,15],
    [0,1,2,4,3,5,6,7,8,9,10,12,11,13,14,15],
    [0,1,2,3,4,5,8,9,6,10,12,15,7,11,13,14],
]
rng = np.random.default_rng(20261203)
seeds += [rng.permutation(16).tolist() for _ in range(12)]
def word(p):
    w = np.empty(16,np.uint8)
    w[p] = np.repeat(np.arange(4),4)
    return w
words = [word(s) for s in seeds] + [word(rng.permutation(16)) for _ in range(120)]
for _ in range(100):
    w = words[int(rng.integers(16))].copy()
    i,j = rng.choice(16,2,replace=False)
    w[i],w[j] = w[j],w[i]
    words.append(w)

def orbit(seed):
    a = G[:,seed].reshape(-1,4,4)
    masks = np.ascontiguousarray((np.uint32(1)<<a).sum(2,dtype=np.uint32),dtype=np.uint16)
    masks.sort(axis=1)
    masks = np.unique(masks.view(np.uint64).ravel()).view(np.uint16).reshape(-1,4)
    lut = np.zeros((65536,4),np.uint8)
    for m in np.unique(masks):
        lut[m] = [i for i in range(16) if int(m)>>i&1]
    cols = lut[masks]
    flat = cols.reshape(-1,16)
    neg = np.zeros(len(flat),bool)
    for i in range(16):
        for j in range(i):
            neg ^= flat[:,j]>flat[:,i]
    return cols, np.where(neg,-1,1)
sg = np.zeros(256,np.int8)
for p in permutations(range(4)):
    sg[sum(v*(4**i) for i,v in enumerate(p))] = (-1)**sum(p[j]>p[i] for i in range(4) for j in range(i))
def evaluate(orb,w):
    cols,orientation=orb
    v=w[cols]
    k=v[:,:,0]+4*v[:,:,1]+16*v[:,:,2]+64*v[:,:,3]
    return int(np.dot(orientation,sg[k].prod(1)))

F = []
for si,s in enumerate(seeds):
    o=orbit(s)
    vals=[evaluate(o,w) for w in words[:20]]
    if not any(vals): continue
    if F and not any(vals[i]*F[0][j]!=vals[j]*F[0][i] for i in range(20) for j in range(i)): continue
    vals += [evaluate(o,w) for w in words[20:]]
    fac=gcd(*vals)
    F.append([x//fac for x in vals])
    print("basis: seed, unordered column orbit size, normalization:",si,len(o[0]),fac,flush=True)
    if len(F)==2: break
assert len(F)==2
H=[]
for w in words:
    inds=np.flatnonzero(w==0)
    g=G[np.all(w[G[:,inds]]==0,axis=1)]
    H.append(int(np.count_nonzero(np.all(w[g]==w,axis=1))))
f,g=F
def det(i,j): return f[i]*g[j]-f[j]*g[i]
i,j=max(((i,j) for i in range(len(words)) for j in range(i) if det(i,j)),
        key=lambda ij:H[ij[0]]*H[ij[1]])
D=det(i,j)
print("anchors (index, word, stabilizer, f, g):",
      [(k,''.join(map(str,words[k])),H[k],f[k],g[k]) for k in (i,j)])
bound=24**4//2//24
sol=[]
for x in range(0,bound+1,H[i]):
    for y in range(0,bound+1,H[j]):
        a=(5*x-6912)*g[j]-(5*y-6912)*g[i]
        b=f[i]*(5*y-6912)-f[j]*(5*x-6912)
        for k in range(len(words)):
            v=6912*D+a*f[k]+b*g[k]
            if v%(5*D*H[k]) or not 0<=v//(5*D)<=bound: break
        else: sol.append((x,y))
print("words, anchor grid size, survivors:",len(words),
      (bound//H[i]+1)*(bound//H[j]+1),len(sol))
print("feasible anchor pairs (first 100):",sol[:100])
if sol:
    # Varying the ordered partition of the labels gives anchor pairs
    # averaging exactly (6912/5,6912/5), not just an arbitrary survivor.
    def cross(a,b,c):
        return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
    def chain(pts):
        q=[]
        for p in pts:
            while len(q)>1 and cross(q[-2],q[-1],p)<=0: q.pop()
            q.append(p)
        return q
    hull=chain(sol)[:-1]+chain(reversed(sol))[:-1] if len(sol)>1 else sol
    U=[(5*x,5*y) for x,y in hull]
    c=(6912,6912)
    if len(U)==1: inside=U[0]==c
    elif len(U)==2:
        inside=cross(*U,c)==0 and all(min(a,b)<=v<=max(a,b) for (a,b),v in zip(zip(*U),c))
    else: inside=all(cross(U[k-1],U[k],c)>=0 for k in range(len(U)))
    print("anchor hull:",hull,"contains required mean:",inside)
```
