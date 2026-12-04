```python
from itertools import permutations, combinations
from collections import Counter
from time import monotonic
from math import comb

def tab(p):
    return bytes.maketrans(bytes(range(len(p))), bytes(p))
def closure(n, gens, cap=None):
    e = bytes(range(n))
    seq, seen = [e], {e}
    gs = list(map(tab, gens))
    for p in seq:
        for g in gs:
            q = p.translate(g)
            if q not in seen:
                seq.append(q)
                seen.add(q)
                if cap and len(seq) > cap:
                    return []
    return seq
def inv(p):
    return bytes(p.index(i) for i in range(len(p)))
def parity(p):
    return sum(a>b for a,b in combinations(p,2)) % 2
def mul(a,b):
    v=0
    while b:
        if b&1: v^=a
        a=(a<<1)^(11 if a&4 else 0)
        b>>=1
    return v

H=closure(9, [[x^1 for x in range(8)]+[8], [mul(2,x) for x in range(8)]+[8],
              [8]+[next(y for y in range(1,8) if mul(x,y)==1) for x in range(1,8)]+[0],
              [mul(x,x) for x in range(8)]+[8]])
assert len(H)==1512 and not any(map(parity,H))
rank, reps = {}, []
for t in permutations(range(3,9)):
    p=bytes((0,1,2)+t)
    if p in rank: continue
    idx=len(reps)
    reps.append(p)
    tr=tab(p)
    for h in H: rank[h.translate(tr)]=idx
N=len(reps)
assert N==240 and len(rank)==362880
I=bytes(range(12))
T=[]
for i,j in combinations(I,2):
    t=bytearray(I)
    t[i],t[j]=t[j],t[i]
    T.append(bytes(t))
prefixes=[bytes(u) for u in permutations(I,3)]

# Icosahedral vertices = right cosets of C5 in A5. The nonidentity
# centralizing involution acts by left multiplication by an inverter.
A5=[bytes(p) for p in permutations(range(5)) if not parity(p)]
cy=bytes([1,2,3,4,0])
C5=closure(5,[cy])
cos, cr = {}, []
for p in A5:
    if p in cos: continue
    j=len(cr)
    cr.append(p)
    for c in C5: cos[c.translate(tab(p))]=j
act=lambda a: bytes(cos[r.translate(tab(a))] for r in cr)
ico=[act(a) for a in A5]
b=bytes([(-i)%5 for i in range(5)])
ant=bytes(cos[b.translate(tab(r))] for r in cr)
assert ant!=I and all(ant.translate(tab(g))==g.translate(tab(ant)) for g in ico)
tr=bytes([(i+1)%11 for i in range(11)]+[11])
sc=bytes([3*i%11 for i in range(11)]+[11])
gA=closure(12,[tr,sc])
A4=[p for p in permutations(range(4)) if not parity(p)]
grid=[bytes(3*p[x//3]+q[x%3] for x in I) for p in A4 for q in permutations(range(3))]

# S6 acting on its six letters and its six pentads (one-factorizations
# of K6); this is its diagonal action with the exceptional automorphism.
def match(xs):
    if not xs: yield (); return
    a=xs[0]
    for j in range(1,len(xs)):
        for t in match(xs[1:j]+xs[j+1:]):
            yield ((a,xs[j]),)+t
duads=list(combinations(range(6),2))
syn=list(match(tuple(range(6))))
em=[sum(1<<duads.index(e) for e in s) for s in syn]
pent=[f for f in combinations(range(15),5) if sum(em[i] for i in f)==(1<<15)-1
      and len({e for i in f for e in syn[i]})==15]
assert len(pent)==6
def outer(p):
    sm=[syn.index(tuple(sorted(tuple(sorted((p[a],p[b]))) for a,b in s))) for s in syn]
    return bytes(tuple(p)+tuple(6+pent.index(tuple(sorted(sm[i] for i in f))) for f in pent))
diag=[outer(p) for p in permutations(range(6))]

def experiment(name,K,budget):
    assert not any(map(parity,K))
    norm, bases, rems, stabilizers, osizes={},[],[],[],[]
    for u in prefixes:
        if u in norm: continue
        j=len(bases)
        rem=bytes(x for x in I if x not in u)
        bases.append(u)
        rems.append(rem)
        st=[]
        for k in K:
            kt=tab(k)
            v=u.translate(kt)
            images=rem.translate(kt)
            norm.setdefault(v,(j,bytes.maketrans(images,bytes(range(9)))))
            if v==u:
                st.append(tab([rem.index(x) for x in images]))
        stabilizers.append(st)
        osizes.append(len(K)//len(st))
    assert sum(osizes)==1320
    # Number each full H--K orbit. Its weight is its number of H-cosets.
    orbit={}
    w=[]
    choices=[]
    for j,(u,rem,st) in enumerate(zip(bases,rems,stabilizers)):
        opts=[]
        for a,r in enumerate(reps):
            if (j,a) in orbit: continue
            members={rank[r.translate(s)] for s in st}
            o=len(w)
            w.append(osizes[j]*len(members))
            for z in members: orbit[j,z]=o
            p=u+r.translate(bytes.maketrans(bytes(range(9)),rem))
            if len(members)==1 and not parity(p): opts.append(p)
        choices.append(opts)
    def cell(p):
        j,t=norm[p[:3]]
        return orbit[j,rank[p[3:].translate(t)]]
    masks,weights,seeds,parts=[],[],[],[]
    for j,opts in enumerate(choices):
        part=[]
        for p in opts:
            t=tab(p)
            hits={cell(s.translate(t)) for s in T}
            if sum(w[o] for o in hits)!=66*osizes[j]: continue
            part.append(len(seeds))
            masks.append(sum(1<<o for o in hits))
            seeds.append(p)
            weights.append(osizes[j])
        parts.append(part)
    print(name,"order",len(K),"parts",len(parts),"self-compatible choice histogram",
          sorted(Counter(map(len,parts)).items()),flush=True)
    # Search by exact disjointness of transposition-product orbit sets.
    # Record positive partial results as well as an exhaustive NO if obtained.
    pm=[sum(1<<v for v in U) for U in parts]
    occ={}
    for v,m in enumerate(masks):
        while m:
            bit=m&-m
            occ[bit]=occ.get(bit,0)|(1<<v)
            m^=bit
    full=(1<<len(masks))-1
    adj=[]
    for v,m in enumerate(masks):
        ban=0
        while m:
            bit=m&-m
            ban|=occ[bit]
            m^=bit
        adj.append(full^ban)
    best=[]
    bestw=0
    nodes=0
    deadline=monotonic()+budget
    def save(sel):
        nonlocal best,bestw
        z=sum(weights[v] for v in sel)
        if z>bestw: best,bestw=sel[:],z
    # Deterministic greedy maximal partial selections, including in groups
    # having an impossible prefix orbit.
    import random
    rng=random.Random(16812)
    for _ in range(96):
        sel=[]
        avail=full
        js=list(range(len(parts)))
        rng.shuffle(js)
        js.sort(key=lambda j:-osizes[j])
        for j in js:
            vs=[v for v in parts[j] if avail>>v&1]
            if vs:
                v=max(rng.sample(vs,min(7,len(vs))),key=lambda v:(avail&adj[v]).bit_count())
                sel.append(v)
                avail&=adj[v]
        save(sel)
    def dfs(left, avail, sel):
        nonlocal nodes
        nodes+=1
        if nodes%1024==0 and monotonic()>deadline: raise TimeoutError
        if not left:
            save(sel)
            return True
        j=min(left,key=lambda j:(pm[j]&avail).bit_count())
        rest=[k for k in left if k!=j]
        opts=pm[j]&avail
        vs=[]
        while opts:
            b=opts&-opts
            vs.append(b.bit_length()-1)
            opts^=b
        vs.sort(key=lambda v:-(adj[v]&avail).bit_count())
        for v in vs:
            if dfs(rest,avail&adj[v],sel+[v]): return True
        return False
    if bestw==1320:
        outcome="YES"
    else:
        try: outcome="YES" if dfs(list(range(len(parts))),full,[]) else "NO"
        except TimeoutError: outcome="incomplete"
    # Verify the best packing without orbit weights or K normalization.
    pats={}
    for v in best:
        for k in K:
            p=seeds[v].translate(tab(k))
            u=p[:3]
            r=bytes(x for x in I if x not in u)
            z=rank[p[3:].translate(bytes.maketrans(r,bytes(range(9))))]
            assert u not in pats or pats[u][0]==z
            pats[u]=(z,p)
    odd=set()
    reduce={u:bytes.maketrans(bytes(x for x in I if x not in u),bytes(range(9))) for u in prefixes}
    for _,p in pats.values():
        t=tab(p)
        for s in T:
            q=s.translate(t)
            odd.add((q[:3],rank[q[3:].translate(reduce[q[:3]])]))
    assert len(pats)==bestw and len(odd)==bestw*66
    print(name,"full search",outcome,"DFS nodes",nodes,"verified prefix fibers",bestw,
          "centers",bestw*1512,"distinct S16 products",bestw*1512*120,
          "seeds",["".join(format(x,"x") for x in seeds[i]) for i in best],flush=True)
    return bestw==1320

groups=[
    ("icosahedral with antipodes",ico+[p.translate(tab(ant)) for p in ico],12),
    ("icosahedral rotations",ico,22),
    ("affine on eleven fixing infinity",gA,32),
    ("A4 x S3 on 4 x 3",grid,12),
    ("outer diagonal S6",diag,12),
    ("outer diagonal A6",[p for p in diag if not parity(p[:6])],12),
    ("outer diagonal point S5",[p for p in diag if p[0]==0],18),
    ("outer diagonal point A5",[p for p in diag if p[0]==0 and not parity(p[:6])],20),
    ("translations on eleven fixing infinity",closure(12,[tr]),25)]
for name,K,budget in groups:
    if experiment(name,K,budget): break
```
