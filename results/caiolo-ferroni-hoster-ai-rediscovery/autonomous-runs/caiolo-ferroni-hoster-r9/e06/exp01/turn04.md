```python
from itertools import permutations, product
from functools import lru_cache, reduce
from operator import xor
from math import comb, prod
from collections import Counter
import numpy as np
import sympy as sp

def bits(a):
    return [h for h in range(8) if a >> h & 1]

def wheel(a):
    par = list(range(5))
    def root(u):
        while u != par[u]:
            u = par[u]
        return u
    rank = 0
    for j in bits(a):
        u,v = (4,j) if j<4 else (j-4,(j-3)%4)
        u,v = root(u),root(v)
        if u != v:
            par[u] = v
            rank += 1
    return rank

W = np.array([wheel(a) for a in range(256)],dtype=np.int16)
V = [(3<<(2*i)) | (3<<(2*j)) for j in range(4) for i in range(j) if (i,j)!=(2,3)]
F = [a for a in range(256) if a.bit_count()==4 and reduce(xor,bits(a))==0]
WC = [a for a in range(1,256) if a.bit_count() in (3,4) and W[a]<a.bit_count()
      and all(W[a^(1<<h)]==a.bit_count()-1 for h in bits(a))]
perms = np.array(list(permutations(range(8))),dtype=np.uint8)
img = np.zeros((len(perms),256),dtype=np.uint8)
for h in range(8):
    img[:,1<<h:2<<h] = img[:,:1<<h] | (np.uint8(1)<<perms[:,h,None])
aut = img[np.all(W[img]==W,axis=1)]
def catalog(sets):
    rows,first = np.unique(np.sort(img[:,sets],axis=1),axis=0,return_index=True)
    keys = [tuple(map(int,row)) for row in rows]
    ind = {key:i for i,key in enumerate(keys)}
    act = np.array([[ind[tuple(sorted(g[row]))] for row in rows] for g in aut])
    return keys,[tuple(map(int,np.argsort(p))) for p in perms[first]],act
vk,vp,va = catalog(V)
fk,fp,fa = catalog(F)
seen,reps = set(),[]
for i,j in product(range(len(vk)),range(len(fk))):
    if (i,j) not in seen:
        orbit = set(zip(va[:,i].tolist(),fa[:,j].tolist()))
        seen.update(orbit)
        reps.append((i,j,len(orbit)))
assert len(seen)==18900 and len(reps)==2460
baseline = W + np.array([2*min(4,a.bit_count()) for a in range(256)])
def rho(i,j):
    r = baseline.copy()
    r[list(vk[i])] -= 1
    r[list(fk[j])] -= 1
    return tuple(map(int,r))

@lru_cache(None)
def geom(n,I):
    inside = bits(I)
    outside = [h for h in range(n) if not I>>h&1]
    sub = [0]
    for h in inside:
        sub += [a | (1<<h) for a in sub]
    def embed(indices):
        v = np.array([0],dtype=np.int32)
        for h in indices:
            v = (v[:,None]+3**(n-1-h)*np.arange(3,dtype=np.int32)).ravel()
        return v
    return sub,embed(inside),embed(outside),outside

@lru_cache(None)
def sums(k):
    if k==0:
        return np.array([0],dtype=np.int8)
    return (sums(k-1)[:,None]+np.arange(3,dtype=np.int8)).ravel()

@lru_cache(None)
def constant(k,R):
    return np.broadcast_to(np.array(R,dtype=np.int8),(3,)*k)

def groups(r):
    n = len(r).bit_length()-1
    top = (1<<n)-1
    R = r[-1]
    ranks = {top:constant(0,R)}
    for I in range(top-1,-1,-1):
        if r[I]==R:
            ranks[I] = constant(n-I.bit_count(),R)
            continue
        sub,ai,ao,ext = geom(n,I)
        shape = (3,)*len(ext)
        forced = np.full(shape,R,dtype=np.int8)
        for q,h in enumerate(ext):
            np.minimum(forced,np.expand_dims(ranks[I|1<<h],q),out=forced)
        sv = sums(len(ext))
        base = r[I]+sv.reshape(shape)
        ranks[I] = np.minimum(base,forced)
        valid = (base<forced).ravel()
        if valid.any():
            rr = tuple(r[a] for a in sub)
            for s in np.unique(sv[valid]):
                yield rr,int(s),ao[valid & (sv==s),None]+ai

@lru_cache(None)
def small_groups(r):
    return tuple(groups(r))

B = [(1,),(1,)]
for h in range(2,13):
    p = list(B[-1])+[0]
    for q,c in enumerate(B[-2]):
        p[q+1] -= c
    while p[-1]==0:
        p.pop()
    B.append(tuple(p))

def mul(a,b,scale):
    y = a*(scale*b[0])
    for q in range(1,len(b)):
        y[:,q:] += a[:,:-q]*(scale*b[q])
    return y

@lru_cache(None)
def aug(r,c):
    R = r[-1]+c
    a = np.zeros((3**(len(r).bit_length()-1),6),dtype=object)
    if R==0:
        a[0,0] = 1
        return a
    for d in range(c):
        h = c-d
        a += mul(aug(r,d),B[h],(-1)**(h+1)*comb(c,d))
    for rr,s,addr in small_groups(r):
        loc = 0
        for d in range(c+1):
            h = R-rr[-1]-s-d
            assert h>0
            loc = loc+mul(aug(rr,s+d),B[h],(-1)**(h+1)*comb(c,d))
        a[addr] += loc
    return a

LIM = (1<<63)-1
@lru_cache(None)
def contribution(rr,s):
    h = 12-rr[-1]-s
    a = mul(aug(rr,s),B[h-1],(-1)**(h+1))
    assert 256*int(np.max(np.abs(a)))<=LIM
    return a.astype(np.int64)

def expansion(r):
    a = np.zeros((6561,6),dtype=np.int64)
    for rr,s,addr in groups(r):
        a[addr] += contribution(rr,s)
    a = a.reshape((3,)*8+(6,))
    for h in range(8):
        if 7*max(abs(int(a.min())),abs(int(a.max())))>LIM:
            a = a.astype(object)
        v = np.moveaxis(a,h,0)
        v[0] += 3*(v[1]+v[2])
        v[1] += 3*v[2]
    return a.reshape(-1,6)

qs = (68,69,72,80,96,128)
D = np.array([[int(k==0),*[-(-1)**k*q**(5-k) for q in qs],
               (-1)**k*12**(5-k),-(-1)**k*3**(5-k),(-1)**k,int(k==5)]
              for k in range(6)],dtype=np.int64)
Dabs = np.abs(D).astype(object)
def evals(p):
    bounds = np.maximum(np.abs(p.min(axis=0).astype(object)),np.abs(p.max(axis=0).astype(object)))
    return (p.astype(object) if max(bounds@Dabs)>LIM else p)@D

def intersection(i,j):
    return max((w&v&f for w in WC for v in vk[i] for f in fk[j]),
               key=lambda a:(a.bit_count(),-a))

@lru_cache(None)
def extra_weights(mask):
    hs = bits(mask)
    inds,wt = [],[]
    for k in product(range(3),repeat=len(hs)):
        inds.append(sum(d*3**(7-h) for h,d in zip(hs,k)))
        wt.append(prod(comb(2+h,d) for h,d in zip(hs,k)))
    sizes = tuple(5+h if mask>>h&1 else 3 for h in range(8))
    return inds,np.array(wt,dtype=object),sizes

def direct(r,m):
    rank = np.array([r[sum(((p>>(7-h))&1)<<h for h in range(8))]
                     for p in range(256)],dtype=np.int32).reshape((2,)*8)
    for h,size in enumerate(m):
        u,v = np.moveaxis(rank,h,0)
        rank = np.stack([np.minimum(u+b,v) for b in (0,1,2,size)],axis=h)
    flat = np.ones(rank.shape,dtype=bool)
    for h in range(8):
        f,a = np.moveaxis(flat,h,0),np.moveaxis(rank,h,0)
        f[:3] &= a[:3]<a[1:]
    ix = [np.flatnonzero((flat & (rank==i)).ravel()) for i in range(13)]
    H = np.zeros((4**8,13),dtype=object)
    for i,inds in enumerate(ix):
        H[inds,12-i] = (-1)**(12-i)
    for j in range(12,0,-1):
        width = 13-j
        u = np.zeros((4**8,width),dtype=object)
        u[ix[j]] = H[ix[j],:width]
        U = u.reshape((4,)*8+(width,))
        for h,size in enumerate(m):
            v = np.moveaxis(U,h,0)
            v[0] += size*v[1]+comb(size,2)*v[2]+v[3]
            v[1] += (size-1)*v[2]+v[3]
            v[2] += v[3]
        for i in range(j):
            d = j-i
            vals = u[ix[i]]*((-1)**(d+1))
            for shift in range(d+1):
                H[ix[i],shift:shift+width] += vals
    ans = H[0].tolist()
    assert ans[-1]==0 and ans[:-1]==ans[-2::-1]
    return ans[:-1]

t = sp.symbols("t")
def verify(i,j,m,g):
    H = direct(rho(i,j),m)
    assert H==[sum(c*comb(11-2*k,d-k) for k,c in enumerate(g) if 0<=d-k<=11-2*k)
               for d in range(12)]
    P = sp.Poly.from_list(list(reversed(g)),gens=t,domain=sp.QQ)
    factors = []
    for fac,mult in P.sqf_list()[1]:
        chain = fac.sturm()
        def variations(at_zero):
            signs = [sp.sign(f.eval(0) if at_zero else f.LC()*(-1)**f.degree()) for f in chain]
            signs = [s for s in signs if s]
            return sum(int(a!=b) for a,b in zip(signs,signs[1:]))
        factors.append((fac.degree(),mult,variations(False),variations(True)))
    print("QH=Z verified: labels",vp[i],fp[j],"sizes",m,"gamma",g,
          "square-free (degree,mult,V(-inf),V(0))",factors,flush=True)

mins = base_mins = None
fail = Counter()
actual_fail = Counter()
uncovered = []
worst = None
nonzero = labeled = 0
for i,j,o in reps:
    p = expansion(rho(i,j))
    d = evals(p)
    nz = np.any(p!=0,axis=1)
    nonzero += int(nz.sum())
    labeled += o
    low = list(map(int,d[nz].min(axis=0)))
    base = list(map(int,d[0]))
    mins = low if mins is None else list(map(min,mins,low))
    base_mins = base if base_mins is None else list(map(min,base_mins,base))
    assert min(low[0],*low[-4:])>=0 and min(base[0],*base[-4:])>0
    missed = [q for z,q in enumerate(qs,1) if low[z]<0 or base[z]<=0]
    fail.update(missed)
    if len(missed)==len(qs):
        uncovered.append((i,j))
    if 68 in missed:
        inds,wt,m = extra_weights(intersection(i,j))
        g = wt@p[inds]
        ds = g@D
        assert min(ds[0],*ds[-4:])>0
        for z,q in enumerate(qs,1):
            if ds[z]<=0:
                actual_fail[q]+=1
        if worst is None or base[1]<worst[0]:
            worst = (base[1],i,j,m,p[0].tolist(),g.tolist())

print("orbits",len(reps),"labeled pairs",labeled,"nonzero rows",nonzero,
      "D columns: constant; negative evaluations q =",qs,"; old last four",flush=True)
print("global nonzero minima",mins,"base minima",base_mins,flush=True)
print("all-size filter misses",[(q,fail[q]) for q in qs],
      "uncovered by every tested q",len(uncovered),uncovered[:10],flush=True)
print("on",fail[68],"actual intersection-enlarged vectors, separator misses",
      [(q,actual_fail[q]) for q in qs],flush=True)
old,i,j,m,g0,gm = worst
print("worst original base separator",old,"orbit",i,j,flush=True)
verify(i,j,(3,)*8,g0)
verify(i,j,m,gm)
```
