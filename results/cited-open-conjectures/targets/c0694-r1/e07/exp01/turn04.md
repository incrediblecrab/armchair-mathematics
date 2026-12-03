```python
from itertools import combinations, permutations, product
from collections import Counter, defaultdict
from functools import lru_cache
from hashlib import sha256
import random
import numpy as np

I = tuple(range(16))
Id = sum(i << (4*i) for i in I)
T = tuple(combinations(I, 2))
A, B = np.array([(4*a, 4*b) for a,b in T], dtype=np.uint64).T

def hits(v):
    w = np.uint64(v)
    d = ((w >> A) ^ (w >> B)) & np.uint64(15)
    return (w ^ (d << A) ^ (d << B)).tolist()

def swap(v,a,b):
    a,b = 4*a,4*b
    d = ((v >> a) ^ (v >> b)) & 15
    return v ^ (d << a) ^ (d << b)

def images(cs):
    p = list(I)
    for c in cs:
        for i,j in zip(c,c[1:]+c[:1]):
            p[i] = j
    return tuple(p)

def pack(p):
    return sum(a << (4*i) for i,a in enumerate(p))

def words(U):
    return ((U[0],)+tail for tail in permutations(U[1:]))

def canonical(c):
    i = c.index(min(c))
    return c[i:]+c[:i]

def decomp(p):
    used = set()
    cs = []
    for a in I:
        if a in used:
            continue
        c = []
        b = a
        while b not in used:
            c.append(b)
            used.add(b)
            b = p[b]
        assert a == b
        if len(c)>1:
            cs.append(tuple(c))
    return tuple(sorted(cs,key=lambda c:(-len(c),c)))

def construct(pcs,seed):
    rng = random.Random(seed)
    roots = (I,images(pcs))
    rows, flags = {}, {}
    pool = [[],[]]
    for j,g in enumerate(roots):
        base = pack(g)
        def trans(c):
            v = base
            for a,b in zip(c,c[1:]+c[:1]):
                v ^= (g[a]^g[b]) << (4*a)
            return v
        for F in combinations(I,4):
            ext = tuple(x for x in I if x not in F)
            for c in words(F):
                rows.setdefault(trans(c),ext)
        for U in combinations(I,5):
            for c in words(U):
                v = trans(c)
                pool[j].append(v)
                flags[v] = flags.get(v,0) | (1<<j)
    missing = set(rows)
    chosen, frozen, owner = set(),set(),{}
    n5 = [0,0]
    def add(v,hs):
        assert v not in chosen and owner.keys().isdisjoint(hs)
        chosen.add(v)
        owner.update(dict.fromkeys(hs,v))
        missing.difference_update(hs)
        for j in (0,1):
            n5[j] += (flags.get(v,0)>>j)&1
    for g in roots:
        v = pack(g)
        add(v,hits(v))
        frozen.add(v)
    for j,L in enumerate(pool):
        rng.shuffle(L)
        for v in L:
            if n5[j]==910:
                break
            if v in chosen or any(n5[k]==910 and flags[v]&(1<<k) for k in (0,1)):
                continue
            hs = hits(v)
            if owner.keys().isdisjoint(hs):
                add(v,hs)
                frozen.add(v)
    assert n5 == [910,910]
    def candidates(q):
        vs = [swap(q,a,b) for a,b in combinations(rows[q],2)]
        rng.shuffle(vs)
        return (v for v in vs if v not in flags)
    todo = sorted(missing)
    rng.shuffle(todo)
    for q in todo:
        if q in missing:
            for v in candidates(q):
                hs = hits(v)
                if owner.keys().isdisjoint(hs):
                    add(v,hs)
                    break
    stuck = set()
    for _ in range(8000):
        if not missing-stuck:
            break
        q = rng.choice(sorted(missing-stuck))
        opt = None
        for v in candidates(q):
            hs = hits(v)
            blockers = {owner[h] for h in hs if h in owner}
            if frozen.isdisjoint(blockers) and (opt is None or len(blockers)<len(opt[2])):
                opt = v,hs,blockers
                if not blockers:
                    break
        if opt is None:
            stuck.add(q)
            continue
        v,hs,blockers = opt
        for w in blockers:
            assert w not in flags
            chosen.remove(w)
            for h in hits(w):
                assert owner.pop(h)==w
                if h in rows:
                    missing.add(h)
        add(v,hs)
    assert not missing and n5==[910,910]
    return chosen,len(rows)

def validate(pcs,chosen,nrows):
    s = sum(map(len,pcs))
    roots = (I,images(pcs))
    assert {pack(r) for r in roots} <= chosen
    centers = [tuple((v>>(4*i))&15 for i in I) for v in sorted(chosen)]
    distinct = set()
    for p in centers:
        assert sorted(p)==list(I)
        assert sum(len(c)-1 for c in decomp(p))%2==0
        b = bytearray(p)
        for i,j in T:
            b[i],b[j] = b[j],b[i]
            distinct.add(bytes(b))
            b[i],b[j] = b[j],b[i]
    assert len(distinct)==120*len(chosen)
    digest = sha256("\n".join(f"{v:016x}" for v in sorted(chosen)).encode()).hexdigest()
    print("pin",pcs,"centers / distinct Te / required union rows",len(chosen),len(distinct),nrows,
          "center SHA256",digest,flush=True)
    del distinct
    rotations = []
    for rr in product(*(range(len(c)) for c in pcs)):
        g = list(range(s))
        for c,r in zip(pcs,rr):
            for j,a in enumerate(c):
                g[a] = c[(j+r)%len(c)]
        rotations.append(tuple(g))
    @lru_cache(None)
    def maps(S):
        ext = tuple(a for a in S if a>=s)
        return [dict(enumerate(g)) | dict(zip(ext,p)) for g in rotations
                for p in permutations(range(s,s+len(ext)))]
    def normal(S):
        ext = tuple(a for a in S if a>=s)
        return dict(enumerate(range(s))) | {a:s+i for i,a in enumerate(ext)}
    @lru_cache(None)
    def ucanon(S,cs,x):
        return min((tuple(sorted(m[a] for a in S)),
                    tuple(sorted(canonical(tuple(m[a] for a in c)) for c in cs)),
                    -1 if x<0 else m[x]) for m in maps(S))
    def ukey(U,cs,x=-1):
        m = normal(U)
        return ucanon(tuple(m[a] for a in U),
                      tuple(sorted(canonical(tuple(m[a] for a in c)) for c in cs)),
                      -1 if x<0 else m[x])
    def fkey(F,rs):
        d = normal(F)
        S = tuple(d[a] for a in F)
        opts = []
        for m in maps(S):
            n = {a:m[b] for a,b in d.items()}
            out = sorted((canonical(tuple(n[a] for a in c)),0 if pred<0 else 1+n[pred],xs)
                         for c,(pred,xs,_) in rs.items())
            mask = defaultdict(int)
            for i,(_,_,xs) in enumerate(out):
                for a in xs:
                    mask[a] |= 1<<i
            fixed = [0]*s
            for a in range(s):
                fixed[n[a]] = mask[a]
            opts.append((tuple(sorted(n[a] for a in F)),tuple(v for _,v,_ in out),
                         tuple(fixed),tuple(sorted(b for a,b in mask.items() if a>=s and b))))
        return min(opts)
    @lru_cache(None)
    def ckey(cs):
        return min(tuple(min(w[i:]+w[:i] for i in range(len(w))) for w in
                         (tuple(g[a] if a<s else s for a in c) for c in cs)) for g in rotations)
    for j,root in enumerate(roots):
        inv = tuple(root.index(i) for i in I)
        Fs,Us = defaultdict(dict),defaultdict(set)
        actual,classes = Counter(),Counter()
        for e in centers:
            cs = decomp(tuple(inv[b] for b in e))
            typ = tuple(map(len,cs))
            classes[typ] += 1
            if typ not in ((5,),(4,2)):
                continue
            actual[ckey(cs)] += 1
            if typ==(5,):
                c, = cs
                Us[tuple(sorted(c))].add(c)
                terms = [(canonical(c[:i]+c[i+1:]),(c[i-1],(x,),c)) for i,x in enumerate(c)]
            else:
                c,t = cs
                terms = [(c,(-1,t,None))]
            for c,detail in terms:
                F = tuple(sorted(c))
                assert c not in Fs[F]
                Fs[F][c] = detail
                row = list(root)
                for a,b in zip(c,c[1:]+c[:1]):
                    row[a]=root[b]
                assert sum(x!=y for x,y in zip(e,row))==2
        assert len(Fs)==1820 and all(len(rs)==6 for rs in Fs.values())
        ucnt,fcnt,ucedges,fcedges,seenm = (Counter() for _ in range(5))
        for U in combinations(I,5):
            cs = Us[U]
            for a,b in combinations(cs,2):
                ap,bp = images((a,)),images((b,))
                assert all(ap[i]!=bp[i] for i in U)
            ucnt[ukey(U,cs)] += 1
            for x in U:
                ucedges[ukey(U,cs,x)] += 1
        for F,rs in Fs.items():
            fcnt[fkey(F,rs)] += 1
            for c,(_,xs,cy) in rs.items():
                seenm[ckey((cy,) if cy is not None else (c,xs))] += 1
            for x in I:
                if x not in F:
                    U = tuple(sorted(F+(x,)))
                    used = {c for _,xs,c in rs.values() if xs==(x,)}
                    assert used==Us[U]
                    fcedges[ukey(U,used,x)] += 1
        assert fcedges==ucedges and sum(fcedges.values())==21840
        assert seenm==Counter({k:v*(5 if len(k)==1 else 1) for k,v in actual.items()})
        assert (classes[(5,)],classes[(4,2)])==(910,6370)
        print("root",j,"U occupancy",sorted(Counter(map(len,Us.values())).items()),
              "F five-row histogram",sorted(Counter(sum(c is not None for _,_,c in rs.values())
                                                     for rs in Fs.values()).items()),
              "occupied F/U/flag/center orbit counts",len(fcnt),len(ucnt),len(ucedges),len(actual),
              "class counts 5;4,2;5,3;4,4;7;3,3",
              [classes[t] for t in ((5,),(4,2),(5,3),(4,4),(7,),(3,3))],flush=True)

for seed,pcs in [(1600,((0,1,2,3,4),)),(1601,((0,1,2,3),(4,5)))]:
    chosen,nrows = construct(pcs,seed)
    validate(pcs,chosen,nrows)
```
