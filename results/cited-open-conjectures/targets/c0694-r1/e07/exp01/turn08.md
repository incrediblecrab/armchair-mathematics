```python
from itertools import combinations, permutations
from collections import Counter
from hashlib import sha256
from math import comb, factorial
import random, base64, zlib
import numpy as np

I = tuple(range(16))
T = tuple(combinations(I, 2))
A,B = np.asarray([(4*a,4*b) for a,b in T], dtype=np.uint64).T

def images(cs):
    p = list(I)
    for c in cs:
        for i,j in zip(c,c[1:]+c[:1]):
            p[i] = j
    return tuple(p)

def pack(p):
    return sum(a << (4*i) for i,a in enumerate(p))

def hits(v):
    w = np.uint64(v)
    d = ((w >> A) ^ (w >> B)) & np.uint64(15)
    return (w ^ (d << A) ^ (d << B)).tolist()

def swap(v,a,b):
    s,t = 4*a,4*b
    d = ((v >> s) ^ (v >> t)) & 15
    return v ^ (d << s) ^ (d << t)

def shell(pcs,seed):
    rng = random.Random(seed)
    pin = images(pcs)
    rows, flags = {}, {}
    pool = [[],[]]
    for j,g in enumerate((I,pin)):
        base = pack(g)
        for k in (4,5):
            for U in combinations(I,k):
                outside = tuple(x for x in I if x not in U)
                for tail in permutations(U[1:]):
                    c = (U[0],)+tail
                    v = base
                    for a,b in zip(c,c[1:]+c[:1]):
                        v ^= (g[a]^g[b]) << (4*a)
                    if k==4:
                        rows.setdefault(v,outside)
                    else:
                        pool[j].append(v)
                        flags[v] = flags.get(v,0) | (1<<j)
    missing = set(rows)
    chosen,frozen,owner = set(),set(),{}
    cnt = [0,0]
    def add(v,hh):
        assert v not in chosen and owner.keys().isdisjoint(hh)
        chosen.add(v)
        owner.update(dict.fromkeys(hh,v))
        missing.difference_update(hh)
        for j in (0,1):
            cnt[j] += (flags.get(v,0)>>j)&1
    for g in (I,pin):
        v = pack(g)
        add(v,hits(v))
        frozen.add(v)
    for j,L in enumerate(pool):
        rng.shuffle(L)
        for v in L:
            if cnt[j]==910:
                break
            if v in chosen or any(cnt[k]==910 and flags[v]&(1<<k) for k in (0,1)):
                continue
            hh = hits(v)
            if owner.keys().isdisjoint(hh):
                add(v,hh)
                frozen.add(v)
    assert cnt==[910,910]
    def candidates(q):
        vs = [swap(q,a,b) for a,b in combinations(rows[q],2)]
        rng.shuffle(vs)
        return (v for v in vs if v not in flags)
    todo = sorted(missing)
    rng.shuffle(todo)
    for q in todo:
        if q in missing:
            for v in candidates(q):
                hh = hits(v)
                if owner.keys().isdisjoint(hh):
                    add(v,hh)
                    break
    stuck = set()
    for _ in range(8000):
        if not missing-stuck:
            break
        q = rng.choice(sorted(missing-stuck))
        opt = None
        for v in candidates(q):
            hh = hits(v)
            bb = {owner[h] for h in hh if h in owner}
            if frozen.isdisjoint(bb) and (opt is None or len(bb)<len(opt[2])):
                opt = v,hh,bb
                if not bb:
                    break
        if opt is None:
            stuck.add(q)
            continue
        v,hh,bb = opt
        for w in bb:
            assert w not in flags
            chosen.remove(w)
            for h in hits(w):
                assert owner.pop(h)==w
                if h in rows:
                    missing.add(h)
        add(v,hh)
    assert not missing and len(owner)==120*len(chosen)
    digest = sha256("\n".join(f"{v:016x}" for v in sorted(chosen)).encode()).hexdigest()
    assert digest==("3afefae052ac08914c43d71838f0134fcb8561cc117290d5fbcfcdf490a7c5d2" if seed==1600
                    else "702e929999f2a30b8ef1d32b0be2fe0596fcb0e1b3b757ed63e338a18809d2a4")
    return chosen,owner

def typ(p):
    mask = 0
    cs = []
    for a in I:
        if mask >> a & 1:
            continue
        k = 0
        while not mask >> a & 1:
            mask |= 1<<a
            a = p[a]
            k += 1
        cs.append(k)
    return tuple(sorted(cs,reverse=True))

def partitions(n,k):
    if not n:
        yield ()
    for h in range(min(n,k),0,-1):
        for p in partitions(n-h,h):
            yield (h,)+p
even = [p for p in partitions(16,16) if len(p)%2==0]
idx = {p:i for i,p in enumerate(even)}

def lookup(owner):
    mask = np.uint64((1<<22)-1)
    mul = np.uint64(0x9E3779B97F4A7C15)
    def slot(v):
        w = (v ^ (v >> np.uint64(29)))*mul
        return (w ^ (w >> np.uint64(32))) & mask
    tab = np.zeros(1<<22, dtype=np.uint64)
    keys = np.fromiter(owner, dtype=np.uint64, count=len(owner))
    h = slot(keys)
    tab[h] = keys
    tab[h[tab[h]!=keys]] = 1
    def member(v):
        w = tab[slot(v)]
        ans = w==v
        coll = w==1
        if np.any(coll):
            a = v[coll].tolist()
            ans[coll] = np.fromiter(map(owner.__contains__,a),bool,count=len(a))
        return ans
    assert np.all(member(keys))
    return member

def safe_cells(t,root,inv_other,owner,member):
    k = sum(t)
    seg = []
    for h in t:
        a = sum(map(len,seg))
        seg.append(tuple(range(a,a+h)))
    canon = images(seg)
    layouts = []
    for w in permutations(range(k)):
        cs = [tuple(w[i] for i in c) for c in seg]
        if all(c[0]==min(c) for c in cs) and all(len(c)!=len(d) or c<d for c,d in zip(cs,cs[1:])):
            layouts.append(w)
    layouts = np.asarray(layouts,dtype=np.uint8)
    base = np.asarray(root,dtype=np.uint64)
    # First try swaps that lead to small odd classes, to reject cheaply.
    def score(ab):
        a,b = ab
        p = list(canon)
        p[a],p[b] = p[b],p[a]
        return factorial(16)//np.prod([factorial(v)*h**v for h,v in Counter(typ(p)).items()],dtype=object)
    ordered = np.asarray(sorted(T,key=score),dtype=np.intp)
    Uall = list(combinations(I,k))
    out = np.zeros(len(even),dtype=np.int64)
    tested = 0
    for lo in range(0,len(Uall),32):
        chunk = Uall[lo:lo+32]
        U = np.asarray(chunk,dtype=np.uint8)
        ext = np.asarray([tuple(x for x in I if x not in u) for u in chunk],dtype=np.uint8)
        lab = np.empty((len(U),len(layouts),16),dtype=np.uint8)
        lab[:,:,:k] = U[:,layouts]
        lab[:,:,k:] = ext[:,None,:]
        lab = lab.reshape((-1,16))
        shifts = lab*4
        v = np.full(len(lab),pack(root),dtype=np.uint64)
        for a in range(k):
            v ^= (base[lab[:,a]] ^ base[lab[:,canon[a]]]) << shifts[:,a]
        if lo==0:
            checks = {int(w):owner.keys().isdisjoint(hits(int(w))) for w in v[:100]}
        tested += len(v)
        for b in range(0,120,8):
            if not len(v):
                break
            aa,bb = ordered[b:b+8].T
            x,y = shifts[:,aa],shifts[:,bb]
            w = v[:,None]
            d = ((w >> x) ^ (w >> y)) & np.uint64(15)
            good = ~member(w ^ (d << x) ^ (d << y)).any(axis=1)
            v,shifts = v[good],shifts[good]
        vv = v.tolist()
        if lo==0:
            surv = set(vv)
            assert all((w in surv)==ok for w,ok in checks.items())
        for w in vv:
            p = tuple(inv_other[(w >> (4*i)) & 15] for i in I)
            out[idx[typ(p)]] += 1
    expected = comb(16,k)*factorial(k)
    for h,m in Counter(t).items():
        expected //= factorial(m)*h**m
    assert tested==expected
    return out,tested

for seed,pcs in [(1600,((0,1,2,3,4),)),(1601,((0,1,2,3),(4,5)))]:
    chosen,owner = shell(pcs,seed)
    member = lookup(owner)
    pin = images(pcs)
    ip = tuple(pin.index(i) for i in I)
    tables = []
    for j,(root,other_inv) in enumerate(((I,ip),(pin,I))):
        inv = tuple(root.index(i) for i in I)
        used = Counter(typ(tuple(inv[(w>>(4*i))&15] for i in I)) for w in chosen)
        for t in ((3,3),(3,2,2)):
            out,tested = safe_cells(t,root,other_inv,owner,member)
            tables.append(out)
            print("pin",tuple(map(len,pcs)),"root",j,"class",t,"total",tested,
                  "already selected",used[t+(1,)*(16-sum(t))],
                  "exact additional individually shell-compatible",int(out.sum()),
                  "occupied joint cells",int(np.count_nonzero(out)),flush=True)
    arr = np.asarray(tables,dtype="<u4")
    print("exact cell counts (base85/zlib, 4x118 little endian uint32)",seed,
          base64.b85encode(zlib.compress(arr.tobytes(),9)).decode(),flush=True)
    del member,owner,chosen
```
