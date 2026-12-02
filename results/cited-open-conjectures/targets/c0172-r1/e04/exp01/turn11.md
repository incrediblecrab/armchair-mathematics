```python
from itertools import product
from functools import lru_cache
from time import monotonic

# Keep incomparable chord-side tables separate rather than intersecting them.
# A table covers another if it can match its terminal colors and supply
# supersets of all requested neighbor-color masks. This order is preserved
# under gluing. A failed sector-basis test is NOT a failed coloring test.
start = monotonic()
C = range(4)
cap = tuple(15 if x.bit_count() >= 3 else x for x in range(16))
sat8 = tuple(cap[x & 15] | cap[x >> 4] << 4 for x in range(256))
order = (3,0,1,2)

def code(cs):
    return sum(c << (2*i) for i,c in enumerate(cs))

def canonical(cs):
    return tuple(dict.fromkeys(cs)) == order[:len(set(cs))]

def packed(ms):
    return sum(cap[m] << (4*i) for i,m in enumerate(ms))

def maxrows(ss):
    out = []
    for s in sorted(ss,key=lambda x:(-x.bit_count(),x)):
        if not any(t&s == s for t in out):
            out.append(s)
    return tuple(sorted(out))

tables, index, info = [],{},{}
def intern(d):
    key = tuple((k,maxrows(ss)) for k,ss in sorted(d.items()) if ss)
    if key not in index:
        index[key] = len(tables)
        tables.append(dict(key))
    return index[key]

def covers(t,s):
    A = tables[t]
    return all(all(any(x&y==y for x in A.get(k,())) for y in yy)
               for k,yy in tables[s].items())

def fan(w):
    d = {}
    for cs in product(C,repeat=len(w)+1):
        key = (3,cs[0],cs[-1])
        if not canonical(key): continue
        H = sum(1<<c for c in set(cs))
        sets = [8]*len(cs)
        for i,t in enumerate(w):
            a,b = cs[i:i+2]
            sets[i] |= 1<<b
            sets[i+1] |= 1<<a
            if t=="1":
                if len({3,a,b}) != 3: break
                H = sets[i] = sets[i+1] = 15
        else:
            if all(cap[x]==15 for x in sets[1:-1]):
                d.setdefault(code(key),set()).add(packed((H,sets[0],sets[-1])))
    return intern(d)

def leaf(t):
    d = {}
    for v,z in product(C,repeat=2):
        k = (3,v,z,z)
        if not canonical(k) or t and len(set(k))!=3: continue
        a,b = (1<<v)|(1<<z),8|(1<<z)
        q = 8|(1<<v)
        d[code(k)] = {packed((15,)*4 if t else (a,b,q,q))}
    return intern(d)

@lru_cache(None)
def orbits(n):
    out = [None]*(4**n)
    for cs in product(C,repeat=n):
        p = tuple(dict.fromkeys(cs+tuple(C)))
        k = code(tuple(order[p.index(c)] for c in cs))
        back = [p[order.index(c)] for c in C]
        mp = tuple(sum(1<<back[c] for c in C if m>>c&1) for m in range(16))
        out[code(cs)] = (k,mp)
    return out

@lru_cache(maxsize=1536)
def lifted(t,layout):
    out = []
    for k,mp in orbits(len(layout)):
        rr = []
        for s in tables[t].get(k,()):
            x = 0
            for i,j in enumerate(layout):
                x |= mp[s >> (4*i) & 15] << (4*j)
            rr.append(x)
        out.append(tuple(rr))
    return out

@lru_cache(None)
def recipe(fl,fr,has,mark,finish):
    if finish:
        # Chord (u,v) has rim endpoints a,b; close the last outer triangle
        # uvz and the sector at v, leaving sector terminals u,a,z.
        u,a,z,v = range(4)
        b = 4 if has else z
        layouts = [(u,v,a,b)]
        if has: layouts.append((v,b,z))
        face,nt = (u,v,z),3
    else:
        u,v,a,b,w = range(5)
        l = a if fl else b if fr and not has else 5
        r = b if fr else l if not has else max(4,l)+1
        assert has or l==r
        layouts = [(u,w,a,l),(w,v,r,b)]
        if has: layouts.append((w,l,r))
        face,nt = (u,w,v),4
    n = 1+max(max(q) for q in layouts)
    assert set().union(*map(set,layouts))==set(range(n))
    runs = []
    for tail in product(C,repeat=n-1):
        cs = (3,)+tail
        if not canonical(cs[:nt]): continue
        f = tuple(cs[j] for j in face)
        if mark and len(set(f))!=3: continue
        s = 0
        for i,j in enumerate(face):
            m = 15 if mark else (1<<f[i-1]) | (1<<f[(i+1)%3])
            s |= m << (4*j)
        runs.append((code(cs[:nt]),s,tuple(code(tuple(cs[j] for j in q)) for q in layouts)))
    ok = tuple(all(cap[x >> (4*i) & 15]==15 for i in range(n-nt))
               for x in range(1<<(4*(n-nt))))
    return layouts,runs,ok,nt

def glue(T,Lflag,S,Rflag,Q,m,finish=False):
    layouts,runs,ok,nt = recipe(Lflag,Rflag,Q is not None,m,finish)
    ids = [T] if finish else [T,S]
    if Q is not None: ids.append(Q)
    layers = [lifted(t,q) for t,q in zip(ids,layouts)]
    stop = 4*nt
    mask = (1<<stop)-1
    d = {}
    for key,core,cc in runs:
        opts = [ls[c] for ls,c in zip(layers,cc)]
        if not all(opts): continue
        for selected in product(*opts):
            s = core
            for x in selected: s |= x
            if ok[s >> stop]:
                a = s & mask
                d.setdefault(key,set()).add(sat8[a & 255] | sat8[a >> 8] << 8)
    return intern(d)

raw = [leaf(0),leaf(1)]
sectors = [None]+[fan(w) for w in ("0","1","00","000","0000")]
B = []
for i,t in enumerate(raw): info[t] = ("leaf",i)
def offer(t,desc):
    if any(covers(t,s) for s in B): return False
    B[:] = [s for s in B if not covers(s,t)]
    B.append(t)
    info.setdefault(t,desc)
    return True

def finish_gaps(t):
    gaps = []
    for j,q in enumerate(sectors):
        for m in range(2):
            out = glue(t,False,None,False,q,m,True)
            if not any(covers(out,b) for b in sectors[3:]):
                gaps.append((j,m,out))
    return gaps

tested,finished = set(),set()
ops = 0
for rnd in range(30):
    snapshot = frozenset(B)
    choices = [(s,True) for s in raw]+[(s,False) for s in B]
    new = 0
    for t,fl in choices:
        for s,fr in choices:
            if (t,s,fl,fr) in tested: continue
            if (not fl and t not in B) or (not fr and s not in B): continue
            tested.add((t,s,fl,fr))
            for j,q in enumerate(sectors):
                if q is None and fl and fr: continue
                for m in range(2):
                    g = glue(t,fl,s,fr,q,m)
                    new += offer(g,(t,s,j,m))
                    ops += 1
            if monotonic()-start >= 245: break
        if monotonic()-start >= 245: break
    print("round",rnd+1,"basis",len(B),"accepted",new,"pair cases",len(tested),
          "individual compositions",ops,"distinct tables",len(tables),
          "seconds",round(monotonic()-start,1),flush=True)
    for t in B:
        if t in finished: continue
        gaps = finish_gaps(t)
        if gaps:
            def history(v):
                q = info[v]
                if q[0]=="leaf": return q
                a,b,j,m = q
                return ("join",history(a),history(b),j,m)
            print("sector-basis gap, not an obstruction",history(t),gaps,flush=True)
            raise SystemExit
        finished.add(t)
        if monotonic()-start>=260: break
    if monotonic()-start>=245:
        print("partial only; current representatives finish-checked",
              len(set(B)&finished),"of",len(B),flush=True)
        break
    if frozenset(B)==snapshot:
        necessary = {(a,b,f,g) for a,f in choices for b,g in choices}
        assert necessary<=tested
        print("CLOSED: nonleaf representatives",len(B),
              "leaf-pair cases",40,"mixed cases",48*len(B),
              "two-nonleaf cases",12*len(B)**2,
              "final sector tests",12*len(B),"failures",0)
        print("basis color-orbit counts and maximal-row counts",
              sorted((len(tables[t]),sum(map(len,tables[t].values()))) for t in B))
        break
```
