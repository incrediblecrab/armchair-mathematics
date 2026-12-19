```python
from itertools import combinations, product
from functools import lru_cache
from collections import Counter
import base64, zlib, time

clock = time.monotonic()
catalog = {
    7: "c-lL4g*|L5HvkKH0=x",
    8: "c-m7;eZ}nd`U5Ld*IIT-&uDG{HS-0c",
    9: "c-mtW$;)DN1Q9$wuRk#AfCxd6)3aCwC-tmhWprA7gH>To>Mhnlp0j-H4q{<5*@Xm;%wuO{>RQV#Aaipim&(zm4_peoZqnR_ik{KjE*scNxs_&k{Nw=uC9E8O",
}
def graphs(n):
    b = (n*(n-1)//2+7)//8
    raw = zlib.decompress(base64.b85decode(catalog[n]))
    for off in range(0,len(raw),b):
        z = int.from_bytes(raw[off:off+b],"little")
        nb = [set() for _ in range(n)]
        for h,(i,j) in enumerate(combinations(range(n),2)):
            if z>>h&1: nb[i].add(j); nb[j].add(i)
        yield z,nb

def minrot(t): return min(t[i:]+t[:i] for i in range(len(t)))
def cyc(t): return min(minrot(t),minrot(t[::-1]))
def emb(fs):
    return min(tuple(sorted(minrot(f) for f in fs)),
               tuple(sorted(minrot(f[::-1]) for f in fs)))

def placements(nb):
    n=len(nb); v=max(range(n),key=lambda j:len(nb[j])); u=min(nb[v])
    drawn={v,u}; states={emb(((v,u),))}
    while len(drawn)<n:
        x=max(set(range(n))-drawn,key=lambda a:(len(drawn&nb[a]),len(nb[a]),-a))
        for h,b in enumerate(sorted(nb[x]&drawn)):
            ns=set()
            for fs in states:
                for j,f in enumerate(fs):
                    for i,a in enumerate(f):
                        if a!=b: continue
                        t=f[i:]+f[:i]; other=fs[:j]+fs[j+1:]
                        if not h: ns.add(emb(other+((b,x)+t,)))
                        else:
                            for q,z in enumerate(t):
                                if z==x: ns.add(emb(other+(t[:q+1],t[q:]+(b,))))
            states=ns
        drawn.add(x)
    out=set()
    for fs in states:
        for i,outer in enumerate(fs):
            others=fs[:i]+fs[i+1:]
            if all(len(f)>=3 and len(set(f))==len(f) for f in others):
                out.add((cyc(outer),tuple(sorted(map(cyc,others)))))
    return sorted(out)

@lru_cache(None)
def triang(f):
    if len(f)==2: return ((frozenset(),()),)
    out=[]
    for j in range(1,len(f)-1):
        split=frozenset((a,b) for ok,a,b in
            ((j>1,f[0],f[j]),(j<len(f)-2,f[j],f[-1])) if ok)
        for ea,ta in triang(f[:j+1]):
            for eb,tb in triang(f[j:]):
                out.append((split|ea|eb,ta+tb+((f[0],f[j],f[-1]),)))
    return tuple(out)

@lru_cache(None)
def words(k):
    if k==1: return ((0,),)
    return tuple(p+(c,) for p in words(k-1) for c in range(min(4,max(p)+2)))

def colors(w,nb):
    s=0
    for v in nb: s|=1<<w[v]
    return s
def satmask(s): return 15 if s.bit_count()>=3 else s

# Real filling H is completely arbitrary. The tables here are tests for its
# actual joint corner contributions, not independent per-corner projections.
# Glue H to a reference disk D on the sphere and use Theorem 1.5. Then replace
# D by the exterior part of the marked core, preserving the coloring of H.
@lru_cache(None)
def references(k):
    rim=tuple(range(k))
    poly=triang(rim)
    types=[("wheel",frozenset(),tuple((j,(j+1)%k,k) for j in rim))]
    types += [("polygon",ch,fs) for ch,fs in poly]
    refs=[]
    for kind,ch,ts in types:
        wheel=kind=="wheel"
        nb=[set() for _ in range(k+wheel)]
        for t in ts:
            for a,b in combinations(t,2): nb[a].add(b); nb[b].add(a)
        for guard in sorted(range(1<<len(ts)),key=lambda g:(-g.bit_count(),g)):
            covered=set().union(*(set(t) for i,t in enumerate(ts) if guard>>i&1))
            table=set()
            for ix,w in enumerate(words(k)):
                for tail in ([(c,) for c in range(4)] if wheel else [()]):
                    y=w+tail
                    if wheel and k not in covered and len(set(w))<3: continue
                    for i,t in enumerate(ts):
                        d=len({y[a] for a in t})
                        if d < (3 if guard>>i&1 else 2): break
                    else:
                        # Guarded rainbow triangle: the missing color passes
                        # its three corners jointly, hence dominates all lifts.
                        s=tuple(15 if j in covered else satmask(colors(y,nb[j])) for j in rim)
                        table.add((ix,s))
            assert table
            refs.append((ch,(kind,tuple(sorted(ch)),ts,guard),tuple(sorted(table))))
    refs.sort(key=lambda r:(len(r[0]),len(r[2])))
    return refs

def exterior(nb,f):
    k=len(f); n=len(nb); lab=f+tuple(sorted(set(range(n))-set(f)))
    inv={v:i for i,v in enumerate(lab)}
    ns=[tuple(inv[j] for j in nb[v]) for v in lab]
    tables=[]
    for w in words(k):
        rows=set()
        # Fixing a boundary orbit does NOT identify colors on the remaining
        # vertices. Include all unused-color alignments, and improper maps.
        for ext in product(range(4),repeat=n-k):
            y=w+ext
            if all(colors(y,ns[i]).bit_count()>=min(3,len(ns[i])) for i in range(k,n)):
                rows.add(tuple(satmask(colors(y,ns[i])) for i in range(k)))
        tables.append(tuple(rows))
    return ns,tables

@lru_cache(None)
def minimal_incoming(rim_mask,exterior_mask):
    if exterior_mask==15: return (rim_mask,)
    assert rim_mask & ~exterior_mask == 0
    need=3-exterior_mask.bit_count()
    return tuple(rim_mask|sum(1<<c for c in s)
                 for s in combinations([c for c in range(4) if not exterior_mask>>c&1],need))

def certify(nb,f):
    k=len(f); ns,tabs=exterior(nb,f)
    rim=tuple(range(k)); ws=words(k)
    rings=[tuple((1<<w[i-1])|(1<<w[(i+1)%k]) for i in rim) for w in ws]
    chords0=frozenset((a,b) for a,b in combinations(rim,2)
                    if b in ns[a] and b-a not in (1,k-1))
    # Every actual cap chord set is a subset of a polygon triangulation
    # minus the chords already in the core. Keep only the maximal profiles.
    profiles={ch-chords0 for ch,ts in triang(rim)}
    profiles={ch for ch in profiles if not any(ch<other for other in profiles)}
    pending=set(profiles); used=[]
    @lru_cache(None)
    def corner(ix,j,h):
        return sum(1<<a for a,r in enumerate(tabs[ix]) if (r[j]|h).bit_count()>=3)
    @lru_cache(None)
    def covers(ix,s):
        full=(1<<len(tabs[ix]))-1
        if not full: return False
        clauses=[]
        for j in rim:
            q={corner(ix,j,h) for h in minimal_incoming(rings[ix][j],s[j])}
            if 0 in q: return False
            if q!={full}: clauses.append(q)
        # Exact forall incoming tuples, exists ONE common exterior coloring.
        left={full}
        for q in sorted(clauses,key=len):
            left={a&b for a in left for b in q}
            if 0 in left: return False
            left={a for a in left if not any(a!=b and b&a==b for b in left)}
        return True
    for ch,desc,rows in references(k):
        tests={p for p in pending if not (p&ch)}
        if not tests: continue
        if all(covers(ix,s) for ix,s in rows):
            used.append((desc,len(tests),len(rows)))
            pending-=tests
            if not pending: break
    return len(profiles),len(pending),used

for n in (7,8,9):
    stats=Counter(); byk=Counter(); hard=None; fail=None
    for key,nb in graphs(n):
        cache={}
        for outer,bounded in placements(nb):
            holes=[f for f in bounded if len(f)>3]
            if len(holes)!=1 or len(holes[0])>6: continue
            f=holes[0]; stats["eligible placements"]+=1
            if len(outer)==3:
                # A non-simple length-three facial walk is impossible here.
                stats["sphere directly"]+=1
                continue
            if f not in cache: cache[f]=certify(nb,f)
            p,left,used=cache[f]
            byk[len(f),not left]+=1
            stats["legal maximal chord profiles"]+=p
            stats["profiles without certificate"]+=left
            if left and fail is None: fail=(key,outer,bounded,p,left)
            if not left:
                stats["arbitrary filling certified"]+=1
                rank=(len(used),sum(s for _,_,s in used))
                if hard is None or rank>hard[0]:
                    hard=(rank,key,outer,bounded,used)
    print("order",n,dict(stats),"rim length and certified",dict(byk),
          "hardest certificate (mask indexes listed triangles)",hard,
          "first uncovered, NOT a zero",fail,"elapsed",round(time.monotonic()-clock,2),flush=True)
```
