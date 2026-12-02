```python
from pathlib import Path
from tempfile import mkdtemp
work = Path(mkdtemp(prefix="starcover-")).resolve()
print("WORK", work, flush=True)

src = r'''
from itertools import combinations, permutations
from collections import Counter
from functools import lru_cache

def bits(m):
    return [i for i in range(m.bit_length()) if m >> i & 1]

def sizes(n, lo=1):
    if not n:
        yield ()
    for k in range(lo,n+1):
        for t in sizes(n-k,k):
            yield (k,)+t

def pairbits(n):
    return {(1<<i)|(1<<j):1<<k for k,(i,j) in enumerate(combinations(range(n),2))}

def subset_pairs(s, pb):
    return sum(pb[(1<<i)|(1<<j)] for i,j in combinations(bits(s),2))

def permmap(g):
    v=[0]
    for i in g:
        v += [m|(1<<i) for m in v]
    return v

def red_halves(a,b):
    pb=pairbits(a)
    for sz in sizes(a):
        if sum(i*j for i,j in combinations(sz,2)) < b:
            continue
        cls=tuple(((1<<k)-1)<<sum(sz[:i]) for i,k in enumerate(sz))
        options=[]
        for m in range(1<<a):
            if m.bit_count()>=2 and all((c&m).bit_count()<=1 for c in cls):
                options.append((m,subset_pairs(m,pb)))
        goal=0
        for _,q in options:
            goal |= q
        by={e:[(m,q) for m,q in options if q&e] for e in pb.values()}
        aut=[]
        for g in permutations(range(a)):
            f=permmap(g)
            if set(map(f.__getitem__,cls))==set(cls):
                aut.append((g,f))
        seen=set()
        def pack(rows, bins, occupied, i=0):
            if len(bins)+len(rows)-i<b:
                return
            if i==len(rows):
                sig=tuple(sorted(tuple(sorted(t)) for t in bins))
                if sig in seen:
                    return
                stab=[]
                for g,f in aut:
                    image=[tuple(sorted(f[m] for m in t)) for t in sig]
                    key=tuple(sorted(image))
                    seen.add(key)
                    if key==sig:
                        # Each nonempty bin contains its own distinct stars.
                        stab.append((g,tuple(sig.index(t) for t in image)))
                yield cls,sig,stab
                return
            m=rows[i]
            for j in range(len(bins)):
                if not occupied[j]&m:
                    occupied[j]^=m
                    bins[j].append(m)
                    yield from pack(rows,bins,occupied,i+1)
                    bins[j].pop()
                    occupied[j]^=m
            if len(bins)<b:
                bins.append([m]); occupied.append(m)
                yield from pack(rows,bins,occupied,i+1)
                bins.pop(); occupied.pop()
        def covers(left,rows,degs):
            if len(rows)+left.bit_count()<b:
                return
            if not left:
                yield from pack(rows,[],[])
                return
            for m,q in by[left&-left]:
                if q&left!=q:
                    continue
                ds=tuple(d+((m>>i)&1) for i,d in enumerate(degs))
                if max(ds)<=b-2:
                    yield from covers(left^q,rows+(m,),ds)
        yield from covers(goal,(),(0,)*a)

@lru_cache(None)
def bin_choices(allowed):
    # All collections of disjoint leaf sets, omitting unused edges.
    if not allowed:
        return ((),)
    h=allowed&-allowed
    rem=allowed^h
    out=list(bin_choices(rem))
    s=rem
    while s:
        for t in bin_choices(rem^s):
            out.append((s|h,)+t)
        s=(s-1)&rem
    return tuple(out)

def enumerate_types(a,b,onreal=None):
    counts=Counter()
    pb=pairbits(b)
    want=(1<<len(pb))-1
    for rc,rs,stab in red_halves(a,b):
        counts['red_halves']+=1
        allowed=[(1<<b)-1 for _ in range(a)]
        for j,t in enumerate(rs):
            for m in t:
                for i in bits(m):
                    allowed[i]^=1<<j
        opts=[]
        for mask in allowed:
            opts.append([(tuple(sorted(t)),sum(subset_pairs(m,pb) for m in t))
                         for t in bin_choices(mask) if t])
        order=sorted(range(a),key=lambda i:len(opts[i]))
        act=[(g,permmap(h)) for g,h in stab]
        done=set()
        bs=[() for _ in range(a)]
        def visit(k,used):
            if k<a:
                i=order[k]
                for t,q in opts[i]:
                    if not used&q:
                        bs[i]=t
                        visit(k+1,used|q)
                return
            if tuple(bs) in done:
                return
            # The uncovered blue pairs must be exactly the within-class pairs.
            c=[1<<j for j in range(b)]
            for m,q in pb.items():
                if not used&q:
                    i,j=bits(m)
                    c[i]|=m; c[j]|=m
            if any(c[i]!=c[j] for i in range(b) for j in bits(c[i])):
                return
            bc=tuple(sorted(set(c)))
            for g,h in act:
                im=[()] * a
                for i,t in enumerate(bs):
                    im[g[i]]=tuple(sorted(h[m] for m in t))
                done.add(tuple(im))
            counts['exact_covers']+=1
            stars=[m.bit_count() for t in (*rs,*bs) for m in t]
            lines=Counter([1+m.bit_count() for m in (*rc,*bc)]+[1+s for s in stars])
            lines[2]+=a*b-sum(stars)
            assert sum(v*k*(k-1)//2 for k,v in lines.items())==(1+a+b)*(a+b)//2
            if sum((3-k)*v for k,v in lines.items())>=3:
                counts['melchior']+=1
                if onreal:
                    onreal((a,b,rc,rs,bc,tuple(bs)),dict(lines))
        visit(0,0)
    return dict(counts)
'''
(work/"cover.py").write_text(src)
exec(src)
import json, time
saved=[]
for a,b in [(4,4),(4,5),(4,6),(5,5)]:
    start=time.monotonic()
    def save(obj,lines):
        saved.append(obj)
        if len(saved)<=4:
            print("SURVIVOR",obj,lines,flush=True)
    stats=enumerate_types(a,b,save)
    print("SIZES",a,b,"COUNTS",stats,"SECONDS",round(time.monotonic()-start,2),flush=True)
(work/"small.json").write_text(json.dumps(saved))
print("SAVED",len(saved))
```
