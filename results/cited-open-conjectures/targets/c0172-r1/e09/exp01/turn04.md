```python
from functools import lru_cache
from itertools import combinations, product
from collections import Counter
from time import monotonic
from pysat.solvers import Minisat22

# A pocket attaches to the rest of the disk along the induced path P.
# U is exactly the private vertex set. Every pocket face meets U, and
# every exterior face is marked. Test the actual color relation on P.
def bands(a, b):
    for advances in combinations(range(len(a)+len(b)-2), len(a)-1):
        advance = set(advances)
        i = j = 0
        faces = []
        for t in range(len(a)+len(b)-2):
            if t in advance:
                faces.append((a[i],a[i+1],b[j]))
                i += 1
            else:
                faces.append((a[i],b[j],b[j+1]))
                j += 1
        yield faces

def neighborhoods(n, F):
    N = [set() for _ in range(n)]
    for f in F:
        for i,j in combinations(f,2):
            N[i].add(j)
            N[j].add(i)
    return N

def deficiency(N,p):
    slots = []
    for ns in N[p:]:
        inside = [v for v in ns if v>=p]
        slots.extend([inside]*max(0,min(3,len(ns))-(len(ns)-len(inside))))
    owner = {}
    def aug(i,seen):
        for v in slots[i]:
            if v not in seen:
                seen.add(v)
                if v not in owner or aug(owner[v],seen):
                    owner[v]=i
                    return True
        return False
    return sum(not aug(i,set()) for i in range(len(slots)))

def words(p):
    def grow(w):
        if len(w)==p:
            if w[-1]!=w[0]:
                yield w
        else:
            for c in range(min(3,max(w)+1)+1):
                if c!=w[-1]:
                    yield from grow(w+(c,))
    return tuple(grow((0,1)))

# All polygon dissections, with a hub adjacent to every vertex of
# each nontriangular cell. Its boundary words are computed exactly.
@lru_cache(None)
def dissections(a,b):
    if b==a+1:
        return ((),)
    D = []
    for k in range(1,b-a):
        for middle in combinations(range(a+1,b),k):
            root = (a,*middle,b)
            for sub in product(*(dissections(i,j) for i,j in zip(root,root[1:]))):
                D.append((root,)+sum(sub,()))
    return tuple(D)

def cap_data(p,W):
    ds = dissections(0,p-1)
    cells = {c for d in ds for c in d}
    valid = {}
    for c in cells:
        valid[c] = sum(1<<j for j,w in enumerate(W)
            if all(w[c[i-1]]!=w[v] for i,v in enumerate(c))
            and len({w[v] for v in c})<=3)
    allw = (1<<len(W))-1
    caps = []
    for d in ds:
        lang = allw
        for c in d:
            lang &= valid[c]
        assert lang
        kind = "wheel" if len(d)==1 else "triangulation" if all(len(c)==3 for c in d) else "mixed"
        caps.append((kind,lang,d))
    return caps

def cap_faces(n,d):
    f = []
    for c in d:
        if len(c)==3:
            f.append(c)
        else:
            f.extend((c[i-1],v,n) for i,v in enumerate(c))
            n += 1
    return n,f

def exact_pocket(N,p,W):
    x = lambda v,c: 1+4*v+c
    clauses = []
    for v,ns in enumerate(N):
        clauses.append([x(v,c) for c in range(4)])
        clauses.extend([-x(v,a),-x(v,b)] for a,b in combinations(range(4),2))
        if v>=p:
            for S in combinations(range(4),min(3,len(ns))-1):
                clauses.append([x(u,c) for u in ns for c in range(4) if c not in S])
    lang = 0
    wheel_witness = None
    with Minisat22(bootstrap_with=clauses) as s:
        for j,w in enumerate(W):
            if s.solve(assumptions=[x(i,c) for i,c in enumerate(w)]):
                pos = set(s.get_model())
                col = tuple(next(c for c in range(4) if x(i,c) in pos) for i in range(len(N)))
                assert col[:p]==w
                assert all(len({col[u] for u in ns})>=min(3,len(ns)) for ns in N[p:])
                lang |= 1<<j
                if wheel_witness is None and len(set(w))<=3:
                    wheel_witness = col
    return lang,wheel_witness

def full_check(F,p,col):
    # Exhibit a full centered witness on an actual larger disk: a wheel
    # exterior with eight octahedral face inserts, all exterior faces marked.
    col = list(col)
    n = len(col)
    col.append(min(set(range(4))-set(col[:p])))
    ext = [(i-1 if i else p-1,i,n) for i in range(p)]
    for _ in range(8):
        f = ext.pop()
        n = len(col)
        col.extend([col[v] for v in f])
        ext.extend(t for t in product(*[(v,n+i) for i,v in enumerate(f)]) if t!=f)
    full = list(F)
    for f in ext:
        c = {col[v] for v in f}
        assert len(c)==3
        z = len(col)
        col.append(6-sum(c))
        full.extend((f[i-1],v,z) for i,v in enumerate(f))
    N = neighborhoods(len(col),full)
    assert all(len({col[v] for v in ns})>=min(3,len(ns)) for ns in N)
    return len(col)

def scan(p,b):
    P,B = tuple(range(p)),tuple(range(p,p+b))
    W = words(p)
    caps = cap_data(p,W)
    wheel = next(lang for kind,lang,d in caps if kind=="wheel")
    triangles = [lang for kind,lang,d in caps if kind=="triangulation"]
    allwords = (1<<len(W))-1
    counts,classes,deficits = Counter(),Counter(),Counter()
    examples = {}
    for top in bands(P,B):
        for base_n,bot in [(p+b,[])]+[(p+b+2,t) for t in bands(B,(p+b,p+b+1))]:
            skeleton = top+bot
            for insert in range(-1,len(skeleton)):
                counts["pockets"] += 1
                F = skeleton.copy()
                n = base_n
                if insert>=0:
                    f = F.pop(insert)
                    F.extend(t for t in product(*[(v,n+i) for i,v in enumerate(f)]) if t!=f)
                    n += 3
                assert all(max(f)>=p for f in F)
                N = neighborhoods(n,F)
                h = deficiency(N,p)
                if not h:
                    continue
                deficits[h] += 1
                counts["hall"] += 1
                lang,col = exact_pocket(N,p,W)
                counts["word_tests"] += len(W)
                counts["accepted_words"] += lang.bit_count()
                for kind,t,d in caps:
                    if not t&lang:
                        nn,ext = cap_faces(n,d)
                        print("CANDIDATE",dict(base_order=nn,pocket_faces=F,exterior_faces=ext,
                              marked=ext,U=list(range(p,n))),flush=True)
                        raise SystemExit
                assert col is not None
                full_order = full_check(F,p,col)
                counts["full_verified"] += 1
                counts["actual_cap_pairs"] += len(caps)
                # If one cap language is contained in the pocket language,
                # draw that auxiliary cap on the omitted pocket side of ANY
                # exterior, apply 4CT, discard the cap and extend the word.
                if lang==allwords:
                    c = "all_cyclic_words"
                elif wheel&~lang==0:
                    c = "wheel_suffices"
                elif any(t&~lang==0 for t in triangles):
                    c = "triangulation_suffices"
                elif any(t&~lang==0 for _,t,_ in caps):
                    c = "mixed_suffices"
                else:
                    c = "no_universal_cap"
                classes[c] += 1
                if c not in examples:
                    examples[c] = dict(p=p,b=b,n=n,F=F,h=h,accepted=lang.bit_count(),
                        words=len(W),full_order=full_order,
                        rejected=next((''.join(map(str,w)) for i,w in enumerate(W)
                                       if not (lang>>i)&1),None))
    return counts,classes,deficits,examples

start = monotonic()
tot,cl,dh,ex = Counter(),Counter(),Counter(),{}
for p in range(4,8):
    for b in (2,3,4):
        c,k,d,e = scan(p,b)
        tot.update(c)
        cl.update(k)
        dh.update(d)
        for key,val in e.items():
            ex.setdefault(key,val)
        print("p b",p,b,"counts",dict(c),"classes",dict(k),flush=True)
        if monotonic()-start>175:
            break
    if monotonic()-start>175:
        break
print("TOTAL",dict(tot),"CLASSES",dict(cl),"DEFICITS",sorted(dh.items()))
print("EXAMPLES",ex)
```
