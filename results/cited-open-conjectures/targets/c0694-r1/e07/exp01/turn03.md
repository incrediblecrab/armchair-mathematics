```python
from pathlib import Path
w = Path("/tmp/sixrow_6z9g5g6j")
validation = r'''
from itertools import permutations, combinations, product
from collections import defaultdict, Counter
from functools import lru_cache
from hashlib import sha256
from pathlib import Path
import pickle
W = Path(__file__).parent
I = tuple(range(16))
def cyc(c):
    i = c.index(min(c))
    return c[i:]+c[:i]
def decomp(p):
    seen = set()
    cs = []
    for i in I:
        if i not in seen:
            c = []
            j = i
            while j not in seen:
                seen.add(j)
                c.append(j)
                j = p[j]
            assert j == i
            if len(c)>1:
                cs.append(tuple(c))
    return tuple(sorted(cs,key=lambda c:(-len(c),c)))
def run(split):
    name = "split" if split else "cycle"
    data = (W/name).read_bytes()
    pcs = ((0,1,2,3),(4,5)) if split else ((0,1,2,3,4),)
    s = sum(map(len,pcs))
    pin = list(I)
    for c in pcs:
        for i,j in zip(c,c[1:]+c[:1]):
            pin[i]=j
    pin = tuple(pin)
    selected = [int(x,16) for x in data.splitlines()]
    assert len(set(selected)) == len(selected)
    centers = [tuple((x>>(4*i))&15 for i in I) for x in selected]
    assert I in centers and pin in centers
    # Independently swap the two input positions, i.e. compute t*e.
    seen = set()
    for e in centers:
        assert sorted(e)==list(I)
        p = bytearray(e)
        for i,j in combinations(I,2):
            p[i],p[j]=p[j],p[i]
            seen.add(bytes(p))
            p[i],p[j]=p[j],p[i]
    assert len(seen)==120*len(centers)
    del seen
    rot = []
    for rr in product(*(range(len(c)) for c in pcs)):
        g = list(I[:s])
        for c,r in zip(pcs,rr):
            for i,a in enumerate(c):
                g[a]=c[(i+r)%len(c)]
        rot.append(tuple(g))
    @lru_cache(None)
    def maps(S):
        k = len(S)-sum(x<s for x in S)
        ext = tuple(x for x in S if x>=s)
        base = tuple(range(s,s+k))
        return [{**dict(enumerate(g)),**dict(zip(ext,p))} for g in rot for p in permutations(base)]
    def normal(S):
        f = {a:(a if a<s else s+i) for i,a in enumerate(x for x in S if x>=s)}
        return {**dict(enumerate(range(s))),**f}
    @lru_cache(None)
    def ucanonical(S,cs,x):
        return min((tuple(sorted(m[a] for a in S)),
                    tuple(sorted(cyc(tuple(m[a] for a in c)) for c in cs)),
                    -1 if x<0 else m[x]) for m in maps(S))
    def ukey(U,cs,x=-1):
        m = normal(U)
        return ucanonical(tuple(m[a] for a in U),tuple(sorted(cyc(tuple(m[a] for a in c)) for c in cs)),
                          -1 if x<0 else m[x])
    def fkey(F,rows):
        # Anonymous outside points are exactly specified by their six row-incidence bits.
        d = normal(F)
        S = tuple(d[a] for a in F)
        options = []
        for m in maps(S):
            n = {a:m[b] for a,b in d.items()}
            out = sorted((cyc(tuple(n[a] for a in c)),0 if pred<0 else 1+n[pred],xs)
                         for c,(pred,xs,_) in rows.items())
            mask = defaultdict(int)
            for i,(_,_,xs) in enumerate(out):
                for a in xs:
                    mask[a] |= 1<<i
            fixed = [0]*s
            for a in range(s):
                fixed[n[a]] = mask[a]
            options.append((tuple(sorted(n[a] for a in F)),tuple(v for _,v,_ in out),
                            tuple(fixed),tuple(sorted(b for a,b in mask.items() if a>=s and b))))
        return min(options)
    whole = []
    for root in (I,pin):
        inv = tuple(root.index(i) for i in I)
        actual = defaultdict(list)
        count = Counter()
        Fs,Us = defaultdict(dict),defaultdict(set)
        for e in centers:
            cs = decomp(tuple(inv[b] for b in e))
            typ = tuple(map(len,cs))
            count[typ] += 1
            if typ not in ((5,),(4,2)):
                continue
            if typ==(5,):
                c, = cs
                U = tuple(sorted(c))
                Us[U].add(c)
                terms = [(cyc(c[:i]+c[i+1:]),(c[i-1],(x,),c)) for i,x in enumerate(c)]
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
        assert len(Fs)==1820 and all(len(r)==6 for r in Fs.values())
        ucnt,fcnt,ucedges,fcedges = Counter(),Counter(),Counter(),Counter()
        for U in combinations(I,5):
            cs = Us[U]
            for a,b in combinations(cs,2):
                ap = dict(zip(a,a[1:]+a[:1]))
                bp = dict(zip(b,b[1:]+b[:1]))
                assert all(ap[i]!=bp[i] for i in U)
            ucnt[ukey(U,cs)] += 1
            for x in U:
                ucedges[ukey(U,cs,x)] += 1
        for F,rs in Fs.items():
            fcnt[fkey(F,rs)] += 1
            for x in I:
                if x not in F:
                    U = tuple(sorted(F+(x,)))
                    used = {c for _,xs,c in rs.values() if xs==(x,)}
                    assert used==Us[U]
                    fcedges[ukey(U,used,x)] += 1
        assert fcedges==ucedges and sum(fcedges.values())==21840
        print(name,"root",int(root!=I),"5 and (4,2)",count[(5,)],count[(4,2)],
              "U occupancy",sorted(Counter(map(len,Us.values())).items()),
              "F five-row histogram",sorted(Counter(sum(c is not None for _,_,c in rs.values()) for rs in Fs.values()).items()),
              "nonzero joint-stabilizer F/U/flag patterns",len(fcnt),len(ucnt),len(ucedges),flush=True)
        whole.append((count,fcnt,ucnt,ucedges))
    with (W/(name+".patterns")).open("wb") as file:
        pickle.dump(whole,file)
    print(name,"independently distinct hits",120*len(centers),"center-list SHA256",sha256(data).hexdigest(),flush=True)
if __name__=="__main__":
    for split in (False,True):
        run(split)
'''
(w/"validate.py").write_text(validation)
exec(compile(validation,str(w/"validate.py"),"exec"),{"__file__":str(w/"validate.py"),"__name__":"__main__"})
```
