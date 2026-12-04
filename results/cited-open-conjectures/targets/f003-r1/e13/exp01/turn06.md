```python
import tempfile
from pathlib import Path
from collections import Counter, defaultdict
import numpy as np

F = np.array([[0,0,0,0],[0,1,2,3],[0,2,3,1],[0,3,1,2]], dtype=np.uint8)
bar = np.array([0,1,3,2], dtype=np.uint8)
I = np.eye(9,dtype=np.uint8)

def mat(s):
    return np.array([list(map(int,r)) for r in s.split()],dtype=np.uint8)

U = mat("000000001 100000003 010000000 001000003 000100003 000010002 000001002 000000100 000000012")
S = mat("120101111 003031000 030033000 033023100 023032000 022003000 002110000 020021001 012002010")
R = mat("331310331 022111333 132232321 020002101 313312202 133121311 330000332 221230031 101212312")
gens = [U,S,R]
def mul(a,b):
    return np.bitwise_xor.reduce(F[a[..., :, :,None],b[...,None,:,:]],axis=-2)
def norm(a):
    flat = a.reshape(-1,81)
    lead = flat[np.arange(len(flat)),np.argmax(flat!=0,axis=1)]
    assert np.all(lead)
    return F[bar[lead,None],flat].reshape(a.shape)
def power(a,n):
    r = I
    while n:
        if n&1:
            r = mul(r,a)
        n //= 2
        if n:
            a = mul(a,a)
    return r
def inverse(a):
    shape = a.shape
    x = a.reshape(-1,9,9)
    ix = np.arange(len(x))
    w = np.concatenate((x,np.broadcast_to(I,x.shape)),axis=2)
    for k in range(9):
        j = k+np.argmax(w[:,k:,k]!=0,axis=1)
        tmp = w[ix,j].copy()
        w[ix,j] = w[:,k]
        w[:,k] = F[bar[tmp[:,k],None],tmp]
        coeff = w[:,:,k].copy()
        assert np.all(coeff[:,k]==1)
        coeff[:,k] = 0
        w ^= F[coeff[:,:,None],w[:,None,k,:]]
    return w[:,:,9:].reshape(shape)
def text(a):
    return "/".join("".join(map(str,row.tolist())) for row in norm(a))

# Exact coset transversal and stabilizer for the projective group from turn 5.
weights = 4**np.arange(9,dtype=np.int32)
raw = np.arange(4**9,dtype=np.int32)
v = ((raw[:,None]>>(2*np.arange(9)))&3).astype(np.uint8)
lead = v[raw,np.argmax(v!=0,axis=1)]
pts = v[lead==1].copy()
idx0 = np.full(len(v),-1,dtype=np.int32)
idx0[pts@weights] = np.arange(len(pts))
idx = idx0[F[bar[lead,None],v]@weights]
pp = np.array([np.concatenate([idx[mul(g,w[:,:,None])[:,:,0]@weights]
                               for w in np.array_split(pts,30)]) for g in gens])
unused = np.ones(len(pts),dtype=bool)
while np.any(unused):
    base = int(np.flatnonzero(unused)[0])
    layer = np.array([base])
    unused[base] = False
    n = 1
    while len(layer):
        dest = np.unique(pp[:,layer])
        layer = dest[unused[dest]]
        unused[layer] = False
        n += len(layer)
    if n==20520:
        break
assert n==20520
pos = np.full(len(pts),-1,dtype=np.int32)
ts = np.empty((n,9,9),dtype=np.uint8)
tq = np.empty(n,dtype=np.int32)
pos[base], tq[0], ts[0], length = 0,base,I,1
for i in range(n):
    assert i<length
    for j,g in enumerate(gens):
        d = pp[j,tq[i]]
        if pos[d]<0:
            pos[d], tq[length], ts[length] = length,d,mul(g,ts[i])
            length += 1
ti = inverse(ts)
assert length==n

def closure(small):
    found = {I.tobytes()}
    layer = I[None]
    while len(layer):
        new = []
        for g in small:
            for a in norm(mul(g,layer)):
                k = a.tobytes()
                if k not in found:
                    found.add(k)
                    new.append(a)
        assert len(found)<=2448
        layer = np.asarray(new,dtype=np.uint8)
    return found

small = []
sub = {I.tobytes()}
for j,g in enumerate(gens):
    for l in range(0,n,512):
        sl = slice(l,min(l+512,n))
        dst = pos[pp[j,tq[sl]]]
        for a in norm(mul(ti[dst],mul(g,ts[sl]))):
            if a.tobytes() not in sub:
                small.append(a.copy())
                sub = closure(small)
hh = np.frombuffer(b"".join(sorted(sub)),dtype=np.uint8).reshape(-1,9,9)
hi = inverse(hh)
size = n*len(hh)
assert size==50232960
def contains(g):
    dest = idx[int(mul(g,pts[base,:,None])[:,0]@weights)]
    i = pos[dest]
    return i>=0 and norm(mul(ti[i],g)).tobytes() in sub

# A semilinear outer normalizer, if present, can be sought over the
# unitary Singer torus centralizing U. B sends the field element z to z^-1.
B = np.column_stack([power(U,(-j)%19)[:,0] for j in range(9)])
V = None
for j in range(2,19):
    a = power(I^U^power(U,j),511*19)
    if not np.array_equal(norm(power(a,3)),I):
        assert np.array_equal(norm(power(a,9)),I)
        V = a
        break
assert V is not None
Qs = []
for k in range(9):
    q = mul(power(V,k),B)
    assert np.array_equal(norm(mul(q,bar[q])),I)
    qi = inverse(q)
    if all(contains(mul(q,mul(bar[g],qi))) for g in gens):
        Qs.append(q)
print("Semilinear involutions normalizing the group, among nine torus choices:",
      len(Qs),flush=True)
Q = Qs[0] if Qs else None
if Q is not None:
    print("Q (outer map v -> Q*bar(v)):",text(Q),flush=True)

work = Path(tempfile.mkdtemp(prefix="j3-cyclic-",dir="."))
np.savez_compressed(work/"coordinates.npz",ts=ts,ti=ti,hh=hh,hi=hi,
                    pts=pts,idx=idx,pos=pos,base=base,
                    gens=gens,Q=Q if Q is not None else np.empty(0,dtype=np.uint8))
print("Computed coordinate data:",work,flush=True)

# For equality of J3-conjugacy classes, write a conjugator as t_i*h.
# t_i^-1*x*t_i must lie in the H-orbit of the other element. For an
# outer x, its stored matrix denotes x followed on the right by Frobenius.
ts_e = [ts,bar[ts]]
hi_e = [hi,bar[hi]]
records = []
lookup = defaultdict(dict)
def powers(x,e):
    y = I.copy()
    ans = [(y,0)]
    while True:
        y = norm(mul(y,bar[x] if ans[-1][1] else x))
        f = ans[-1][1]^e
        if f==0 and np.array_equal(y,I):
            break
        ans.append((y,f))
        assert len(ans)<=100
    return ans
def tconj(x,e,l):
    sl = slice(l,min(l+384,n))
    return norm(mul(ti[sl],mul(x,ts_e[e][sl])))
def locate(x,e,o):
    tab = lookup[e,o]
    if tab:
        for l in range(0,n,384):
            for a in tconj(x,e,l):
                hit = tab.get(a.tobytes())
                if hit is not None:
                    return hit
    return None

rng = np.random.default_rng(20261203)
for e in ([0,1] if Q is not None else [0]):
    total = draws = 0
    while total<size:
        if draws==0:
            x = I.copy()
        else:
            x = mul(ts[rng.integers(n)],hh[rng.integers(len(hh))])
        if e:
            x = mul(x,Q)
        x = norm(x)
        draws += 1
        pw = powers(x,e)
        o = len(pw)
        if locate(x,e,o) is not None:
            continue
        orb = {a.tobytes() for a in norm(mul(hh,mul(x,hi_e[e])))}
        fixed_cosets = sum(a.tobytes() in orb for l in range(0,n,384)
                           for a in tconj(x,e,l))
        assert len(hh)%len(orb)==0
        cent = fixed_cosets*(len(hh)//len(orb))
        assert cent>0 and size%cent==0
        ident = len(records)
        name = f"{o}{'o' if e else 'i'}{1+sum(r[1]==e and r[2]==o for r in records)}"
        records.append((x,e,o,pw,name,size//cent))
        tab = lookup[e,o]
        assert not orb.intersection(tab)
        tab.update(dict.fromkeys(orb,ident))
        total += size//cent
        assert total<=size
    print("CENSUS",["inner","outer"][e],"draws",draws,"class sizes",
          [(r[4],r[5]) for r in records if r[1]==e],"sum",total,flush=True)

by = defaultdict(list)
for i,r in enumerate(records):
    by[r[1],r[2]].append(i)
def classify(x,e,o):
    candidates = by[e,o]
    if len(candidates)==1:
        return candidates[0]
    j = locate(x,e,o)
    assert j is not None
    return j
from math import gcd
pm = [[classify(y,f,o//gcd(a,o)) for a,(y,f) in enumerate(pw)]
      for x,e,o,pw,name,cs in records]
fusion = list(range(len(records)))
if Q is not None:
    qi = inverse(Q)
    for i,(x,e,o,pw,name,cs) in enumerate(records):
        if not e:
            j = classify(mul(Q,mul(bar[x],qi)),0,o)
            fusion[i] = min(i,j)

np.savez_compressed(work/"classes.npz",reps=[r[0] for r in records],
                    parity=[r[1] for r in records],orders=[r[2] for r in records],
                    labels=[r[4] for r in records],sizes=[r[5] for r in records],
                    powers=np.array([p+[-1]*(max(map(len,pm))-len(p)) for p in pm]),
                    fusion=fusion)
name = lambda i: records[i][4]
for c,(x,e,o,pw,label,cs) in enumerate(records):
    q = o
    for p in (2,3):
        while q%p==0:
            q//=p
    if q!=1 or o%6:
        continue
    roots,targets = [],{}
    for d in [c]+[i for i in range(len(records)) if i!=c]:
        if records[d][1]!=e or c not in pm[d]:
            continue
        a = pm[d].index(c)
        roots.append((name(d),a))
        for b,h0 in enumerate(pm[d][1:],1):
            h = fusion[h0] if e else h0
            subcount = sum(pm[d][j]==c and pm[d][(j+b)%len(pm[d])]==c
                           for j in range(len(pm[d])))
            if h not in targets or subcount>targets[h][3]:
                targets[h] = (name(d),a,b,subcount)
    print("C",label,"matrix",text(x),"roots",roots,
          "targets (D,a,b,within-cyclic lower bound; NOT full k)",
          {name(h):t for h,t in targets.items()},flush=True)
```
