```python
from collections import Counter, defaultdict
from functools import lru_cache
from math import comb, isqrt
from time import monotonic
import numpy as np

end = monotonic() + 260
sizes = [25775,25777,28269,28275,28481,28483,28545,29225,30101,
         31439,31445,31447,31449,31705,31707,31941,32427]
L = 32767
isp = bytearray(b"\1")*(L+1)
isp[:2] = b"\0\0"
for p in range(2,isqrt(L)+1):
    if isp[p]:
        isp[p*p::p] = bytes((L-p*p)//p+1)
P = [p for p in range(2,L+1) if isp[p]]

# x_k=1 iff sigma_k=-1. Generate necessary folded Pascal-window
# congruences from the same deficit-four condition as the two moments.
def raw_rows(n):
    rows = set()
    for t in range(4):
        m = n-t
        for p in P:
            if p>m:
                break
            v,step,c = m,1,1
            digits = []
            while v:
                d,v = v%p,v//p
                c *= d+1
                if c>360:
                    break
                if d:
                    digits.append((step,d))
                step *= p
            if c>360:
                continue
            terms = [(0,1)]
            for step,d in digits:
                terms = [(j+i*step,w*a%p)
                         for i,a in enumerate(comb(d,i)%p for i in range(d+1))
                         for j,w in terms]
            for h in range(t//2+1):
                half = 2*h==t
                D = Counter()
                for j,a in terms:
                    if half and 2*j>m:
                        continue
                    D[min(h+j,n-h-j)] += a
                w = tuple(sorted((k,a%p) for k,a in D.items() if k and a%p))
                rows.add((p,w,pow(2,m-1-int(half),p)))
    return sorted(rows,key=lambda r:(len(r[1]),-r[0],r[1],r[2]))

class UF:
    def __init__(self):
        self.parent = {}
        self.changes = 0

    def find(self,k):
        if k not in self.parent:
            return k,0
        j,b = self.parent[k]
        r,e = self.find(j)
        self.parent[k] = (r,b^e)
        return self.parent[k]

    def link(self,k,j,e):
        r,a = self.find(k)
        s,b = self.find(j)
        if r==s:
            assert a^b==e
        else:
            self.parent[max(r,s)] = min(r,s),e^a^b
            self.changes += 1

def reduce_row(p,w,t,uf):
    D = Counter()
    for k,a in w:
        j,e = uf.find(k)
        if e:
            t -= a
            a = -a
        if j:
            D[j] += a
    return p,tuple(sorted((k,a%p) for k,a in D.items() if a%p)),t%p

def canonical(p,w,t):
    if not w:
        return p,(),int(bool(t))
    first = pow(w[0][1],-1,p)
    return p,tuple((k,v*first%p) for k,v in w),t*first%p

def impossible(row):
    p,w,t = row
    if not t:
        return False
    a = 1
    mask = (1<<p)-1
    for _,v in w:
        a |= ((a<<v) | (a>>(p-v))) & mask
        if (a>>t)&1:
            return False
    return True

def add_eliminations(red,width):
    # Cancel shared coefficients before imposing the join-width bound.
    byp = defaultdict(list)
    for p,w,t in red:
        if w and len(w)<=width+12:
            byp[p].append((dict(w),t))
    extra = set()
    for p,rows in byp.items():
        for i,(a,t) in enumerate(rows):
            for b,u in rows[i+1:]:
                common = a.keys() & b.keys()
                if not common:
                    continue
                ratios = Counter(a[k]*pow(b[k],-1,p)%p for k in common)
                union = sorted(a.keys() | b.keys())
                for v,c in ratios.items():
                    if len(union)-c >= min(len(a),len(b)):
                        continue
                    w = tuple((k,z) for k in union
                              if (z:=(a.get(k,0)-v*b.get(k,0))%p))
                    extra.add(canonical(p,w,(t-v*u)%p))
    return red | extra

def subset(vals,p):
    x = np.empty(1<<len(vals), dtype=np.int64)
    x[0] = 0
    for i,a in enumerate(vals):
        d = 1<<i
        x[d:2*d] = (x[:d]+a)%p
    return x

def joint(keys,rows,uf):
    # For every matching residue key take a spanning tree of the complete
    # bipartite match graph. This suffices for ALL unary and binary xor facts:
    # within a half every admissible mask occurs; across halves equality on
    # the tree forces the bit on each shore to be constant on that component.
    g = len(keys)
    l = g//2
    left = np.zeros(1<<l,dtype=np.int64)
    right = np.zeros(1<<(g-l),dtype=np.int64)
    for p,w,t in rows:
        a = dict(w)
        vals = [a.get(k,0) for k in keys]
        left = left*p + subset(vals[:l],p)
        right = right*p + ((t-subset(vals[l:],p))%p)
    order = np.argsort(left)
    sk = left[order]
    ix = np.searchsorted(sk,right)
    rh = np.flatnonzero(sk[np.minimum(ix,len(sk)-1)]==right)
    if not len(rh):
        return False
    rr = np.argsort(right[rh])
    rh = rh[rr]
    kk = right[rh]
    cut = np.r_[True,kk[1:]!=kk[:-1]]
    reps = rh[cut]
    hi = np.searchsorted(sk,right[reps],side="right")
    lo = ix[reps]
    lengths = hi-lo
    starts = np.cumsum(lengths)-lengths
    intervals = np.arange(int(lengths.sum()))+np.repeat(lo-starts,lengths)
    lm = order[intervals]
    rm = np.repeat(reps,lengths)
    masks = np.concatenate((lm | (rm<<l),
                            order[ix[rh[~cut]]] | (rh[~cut]<<l)))
    seen = {bytes((len(masks)+7)//8):0}
    for i,k in enumerate(keys):
        col = ((masks>>i)&1).astype(np.uint8)
        phase = int(col[0])
        key = np.packbits(col^phase).tobytes()
        if key in seen:
            j = seen[key]
            if j:
                pos = abs(j)-1
                uf.link(k,keys[pos],phase^(j<0))
            else:
                uf.link(k,0,phase)
        else:
            seen[key] = -(i+1) if phase else i+1
    return True

def independent_selection(pool,keys):
    # Four possibly different moduli fit in a signed 64-bit join key.
    # Avoid spending a coordinate on a dependent row of the same modulus.
    bases = defaultdict(dict)
    out = []
    for row in sorted(pool,key=lambda r:(-r[0],len(r[1]),r[1],r[2])):
        p,w,t = row
        a = dict(w)
        while a:
            k = min(a)
            if k not in bases[p]:
                z = pow(a[k],-1,p)
                bases[p][k] = {i:x*z%p for i,x in a.items()}
                out.append(row)
                break
            z = a[k]
            for i,b in bases[p][k].items():
                a[i] = (a.get(i,0)-z*b)%p
                if not a[i]:
                    del a[i]
        if len(out)==4:
            break
    return tuple(out)

def test(n,seconds):
    local = min(end,monotonic()+seconds)
    raw = raw_rows(n)
    uf = UF()
    checked,seen_single = set(),set()
    joins = 0
    furthest = 0
    for width in (12,20,26,32,36,39):
        while monotonic()<local:
            red = {canonical(*reduce_row(*r,uf)) for r in raw}
            red = add_eliminations(red,width)
            for row in sorted(red-seen_single,key=lambda r:len(r[1])):
                seen_single.add(row)
                if impossible(row):
                    return True,("single",row[0],len(row[1]),uf.changes,joins)
            localrows = [(r,frozenset(k for k,_ in r[1])) for r in red
                         if 0<len(r[1])<=width]
            localrows.sort(key=lambda z:(len(z[1]),-z[0][0],z[0][1]))
            supports = {s for _,s in localrows}
            for i,(_,a) in enumerate(localrows):
                for _,b in localrows[i+1:]:
                    if not a.isdisjoint(b) and len(a|b)<=width:
                        supports.add(a|b)
            jobs = []
            for s in supports:
                pool = [r for r,a in localrows if a<=s]
                rows = independent_selection(pool,s)
                if not rows or rows in checked:
                    continue
                k = tuple(sorted({j for _,w,_ in rows for j,_ in w}))
                jobs.append((len(k),-len(rows),k,rows))
            jobs.sort()
            before = uf.changes
            for g,_,k,rows in jobs:
                if monotonic()>=local:
                    return False,("time",width,uf.changes,joins,furthest)
                if rows in checked:
                    continue
                checked.add(rows)
                joins += 1
                furthest = max(furthest,g)
                if not joint(k,rows,uf):
                    return True,("join",tuple(p for p,_,_ in rows),g,uf.changes,joins)
                if uf.changes!=before:
                    break
            if uf.changes==before:
                break
    return False,("unfinished",uf.changes,joins,furthest)

# Verify every inferred xor, not just emptiness, including cross-modulus joins.
from random import Random
rng = Random(62177)
for _ in range(60):
    g = rng.randrange(3,12)
    keys = list(range(1,g+1))
    rows = []
    for d in range(rng.randrange(1,5)):
        p = rng.choice((2,3,5,11,29))
        w = tuple((k,a) for k in keys if (a:=rng.randrange(p)))
        rows.append((p,w,rng.randrange(p)))
    sol = [m for m in range(1<<g)
           if all(sum(a*((m>>(k-1))&1) for k,a in w)%p==t for p,w,t in rows)]
    uf = UF()
    assert joint(keys,rows,uf)==bool(sol)
    if sol:
        for i in [0]+keys:
            for j in [0]+keys:
                r,a = uf.find(i)
                s,b = uf.find(j)
                phases = {(((m<<1)>>i)^((m<<1)>>j))&1 for m in sol}
                assert (len(phases)==1)==(r==s)
                if r==s:
                    assert phases=={a^b}

done,unfinished = [],[]
for i,n in enumerate(sizes):
    if monotonic()>=end:
        break
    ok,info = test(n,min(22,max(4,(end-monotonic())/(len(sizes)-i))))
    (done if ok else unfinished).append(n)
    print(n,info,flush=True)
print("excluded:",done)
print("unfinished:",unfinished,"unattempted:",sizes[len(done)+len(unfinished):])
```
