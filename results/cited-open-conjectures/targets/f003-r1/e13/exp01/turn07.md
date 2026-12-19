```python
from pathlib import Path
from collections import Counter
import tempfile
import numpy as np

F = np.array([[0,0,0,0],[0,1,2,3],[0,2,3,1],[0,3,1,2]], dtype=np.uint8)
bar = np.array([0,1,3,2], dtype=np.uint8)
I = np.eye(9,dtype=np.uint8)
def mat(s):
    return np.array([list(map(int,r)) for r in s.split()],dtype=np.uint8)
def mul(a,b):
    return np.bitwise_xor.reduce(F[a[..., :, :,None],b[...,None,:,:]],axis=-2)
def norm(a):
    flat = a.reshape(-1,81)
    lead = flat[np.arange(len(flat)),np.argmax(flat!=0,axis=1)]
    assert np.all(lead)
    return F[bar[lead,None],flat].reshape(a.shape)
def inv(a):
    x = a.reshape(-1,9,9)
    ii = np.arange(len(x))
    w = np.concatenate((x,np.broadcast_to(I,x.shape)),axis=2)
    for k in range(9):
        j = k+np.argmax(w[:,k:,k]!=0,axis=1)
        tmp = w[ii,j].copy()
        w[ii,j] = w[:,k]
        w[:,k] = F[bar[tmp[:,k],None],tmp]
        coeff = w[:,:,k].copy()
        assert np.all(coeff[:,k]==1)
        coeff[:,k] = 0
        w ^= F[coeff[:,:,None],w[:,None,k,:]]
    return w[:,:,9:].reshape(a.shape)
def sig(x,e):
    return bar[x] if e else x

weights = 4**np.arange(9,dtype=np.int32)
files = sorted(Path.cwd().glob("j3-cyclic-*/coordinates.npz"))
if files:
    work = files[0].parent
    with np.load(files[0],allow_pickle=False) as f:
        ts,ti,hh,hi,pts,idx,pos,gens,Q = (
            f[k] for k in ("ts","ti","hh","hi","pts","idx","pos","gens","Q"))
        base = int(f["base"])
else:
    work = Path(tempfile.mkdtemp(prefix="j3-cyclic-",dir="."))
    gens = [mat(s) for s in (
        "000000001 100000003 010000000 001000003 000100003 000010002 000001002 000000100 000000012",
        "120101111 003031000 030033000 033023100 023032000 022003000 002110000 020021001 012002010",
        "331310331 022111333 132232321 020002101 313312202 133121311 330000332 221230031 101212312")]
    Q = mat("121122101 102130311 021303113 100320232 310113020 333303001 101203210 012032101 312112210")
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
    pos[base],tq[0],ts[0],length = 0,base,I,1
    for i in range(n):
        assert i<length
        for j,g in enumerate(gens):
            d = pp[j,tq[i]]
            if pos[d]<0:
                pos[d],tq[length],ts[length] = length,d,mul(g,ts[i])
                length += 1
    assert length==n
    ti = inv(ts)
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
    small,sub = [],{I.tobytes()}
    for j,g in enumerate(gens):
        for l in range(0,n,512):
            sl = slice(l,min(l+512,n))
            for a in norm(mul(ti[pos[pp[j,tq[sl]]]],mul(g,ts[sl]))):
                if a.tobytes() not in sub:
                    small.append(a.copy())
                    sub = closure(small)
    hh = np.frombuffer(b"".join(sorted(sub)),dtype=np.uint8).reshape(-1,9,9)
    hi = inv(hh)
    np.savez_compressed(work/"coordinates.npz",ts=ts,ti=ti,hh=hh,hi=hi,
                        pts=pts,idx=idx,pos=pos,gens=gens,Q=Q,base=base)

N = len(ts)*len(hh)
assert N==50232960 and Q.shape==(9,9)
def dest(x,v):
    return pos[idx[mul(x,v[:,None])[...,0]@weights]]

# H is the stabilizer of base. Conjugating x by H moves x(base) through
# one H-suborbit. Record the matrices above just one point of each suborbit.
vbase = pts[base]
point = np.empty(len(ts),dtype=np.int32)
inorb = np.flatnonzero(pos>=0)
point[pos[inorb]] = inorb
root = np.full(len(ts),-1,dtype=np.int32)
move = np.full_like(root,-1)
stab,members = {},{}
for r in range(len(ts)):
    if root[r]>=0:
        continue
    ds = dest(hh,pts[point[r]])
    vv,first = np.unique(ds,return_index=True)
    assert np.all(vv>=0) and np.all(root[vv]==-1)
    root[vv],move[vv] = r,first
    stab[r],members[r] = np.flatnonzero(ds==r),vv
    assert len(vv)*len(stab[r])==len(hh)
print("H-subdegrees:",sorted(map(len,members.values())),flush=True)

def canonical(x,e):
    v = dest(x,sig(vbase,e))
    assert np.all(v>=0)
    t = move[v]
    return root[v],norm(mul(hi[t],mul(x,sig(hh[t],e))))

tabs = [{},{}]
xs,es,orders,names,sizes = [],[],[],[],[]
def powers(x,e):
    y,f = I,0
    ans = []
    while True:
        ans.append((y,f))
        y,f = norm(mul(y,sig(x,f))),f^e
        if not f and np.array_equal(y,I):
            return ans
        assert len(ans)<100

def addclass(x,e,expected=None):
    tab = tabs[e]
    _,test = canonical(x,e)
    if test.tobytes() in tab:
        assert expected is None
        return 0
    c = len(xs)
    mass = 0
    for l in range(0,len(ts),512):
        sl = slice(l,min(len(ts),l+512))
        conj = mul(ti[sl],mul(x,sig(ts[sl],e)))
        rs,ys = canonical(conj,e)
        for r,y in zip(rs,ys):
            k = y.tobytes()
            if k in tab:
                assert tab[k][0]==c
                continue
            st = stab[r]
            for a in norm(mul(hi[st],mul(y,sig(hh[st],e)))):
                key = a.tobytes()
                if key not in tab:
                    tab[key] = (c,int(r))
                    mass += len(members[r])
                else:
                    assert tab[key]==(c,r)
    o = len(powers(x,e))
    name = f"{o}{'o' if e else 'i'}{1+sum(f==e and j==o for f,j in zip(es,orders))}"
    if expected is not None:
        assert (name,mass)==expected,((name,mass),expected)
    xs.append(x.copy()); es.append(e); orders.append(o); names.append(name); sizes.append(mass)
    return mass

if (work/"classes.npz").is_file():
    with np.load(work/"classes.npz",allow_pickle=False) as f:
        for x,e,label,size in zip(f["reps"],f["parity"],f["labels"],f["sizes"]):
            addclass(x,int(e),(str(label),int(size)))
else:
    rng = np.random.default_rng(20261203)
    for e in (0,1):
        mass = draws = 0
        while mass<N:
            x = I.copy() if draws==0 else mul(ts[rng.integers(len(ts))],hh[rng.integers(len(hh))])
            if e:
                x = mul(x,Q)
            mass += addclass(norm(x),e)
            draws += 1
            assert mass<=N and draws<20000

def which(x,e):
    _,y = canonical(x,e)
    return tabs[e][y.tobytes()][0]

pm = [[which(y,f) for y,f in powers(x,e)] for x,e in zip(xs,es)]
fusion = [min(i,which(mul(Q,mul(bar[x],inv(Q))),0)) if not es[i] else i
          for i,x in enumerate(xs)]
for e in (0,1):
    assert sum(s for s,f in zip(sizes,es) if e==f)==N
    assert len(tabs[e])==len(members)*len(hh)
width = max(orders)
np.savez_compressed(work/"classes.npz",reps=xs,parity=es,orders=orders,labels=names,
                    sizes=sizes,powers=[p+[-1]*(width-len(p)) for p in pm],fusion=fusion)
np.savez_compressed(work/"classifier.npz",root=root,move=move,**{
    k+str(e):a for e,tab in enumerate(tabs) for k,a in (
        ("keys",np.frombuffer(b"".join(tab),dtype=np.uint8).reshape(-1,9,9)),
        ("values",np.array(list(tab.values()),dtype=np.int32)))})
print("Verified exact conjugacy classifier; classes by parity:",Counter(es),flush=True)

def classblocks(c):
    e = es[c]
    for key,(j,r) in tabs[e].items():
        if j==c:
            y = np.frombuffer(key,dtype=np.uint8).reshape(9,9)
            vv = members[r]
            for l in range(0,len(vv),512):
                m = move[vv[l:l+512]]
                yield mul(hh[m],mul(y,sig(hi[m],e)))

# A dual count, independent of character reconstruction:
# |h^T| k_C(h) = |C| #{z in h^T : s*z in C}, T=J3.
# This works also for an outer C: C is a single T-orbit.
for c,(s,e,o) in enumerate(zip(xs,es,orders)):
    if o%6 or any(o%d==0 for d in (5,17,19)):
        continue
    roots,targets = [],{}
    for d in [c]+[j for j in range(len(xs)) if j!=c]:
        if es[d]!=e or c not in pm[d]:
            continue
        a = pm[d].index(c)
        roots.append((names[d],a))
        for b,h in enumerate(pm[d][1:],1):
            t = fusion[h] if e else h
            targets.setdefault(t,(d,a,b,h))
    print("TARGETS",names[c],"roots",roots,
          "classes",[names[t] for t in targets],flush=True)
    for d,a,b,h in sorted(targets.values(),key=lambda z:(sizes[z[3]],z[2],z[0])):
        if es[h]:
            continue  # C^{-1} C is inner.
        if sizes[h]>300000:
            print("PENDING larger target",names[c],names[h],flush=True)
            break
        tested = hit = 0
        for z in classblocks(h):
            _,y = canonical(mul(s,sig(z,e)),e)
            tested += len(y)
            hit += sum(tabs[e][v.tobytes()][0]==c for v in y)
        assert tested==sizes[h]
        k,rem = divmod(sizes[c]*hit,tested)
        assert rem==0 and 0<=k<=sizes[c]
        print("EXACT",("J3.2" if e else "J3",names[c],names[d],a,b,names[h],k),
              "|C|",sizes[c],"|h^T|",tested,"fixed-s hits",hit,flush=True)
        if k:
            break
    else:
        print("EXHAUSTED",names[c],flush=True)
```
