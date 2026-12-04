```python
from itertools import permutations, combinations
from collections import Counter
from time import monotonic

# Permit the target triple stabilizer to permute the three PSL(2,8)
# subpackets of a fiber. In particular they need not be three separately
# invariant translates or form a single PGammaL packet.
def tab(p):
    return bytes.maketrans(bytes(range(len(p))), bytes(p))
def closure(n, gens, cap=None):
    e=bytes(range(n))
    seq,seen=[e],{e}
    gs=list(map(tab,gens))
    for p in seq:
        for g in gs:
            q=p.translate(g)
            if q not in seen:
                seq.append(q)
                seen.add(q)
                if cap is not None and len(seq)>cap: return []
    return seq
def parity(p):
    return sum(a>b for a,b in combinations(p,2))&1
def mul(a,b):
    v=0
    while b:
        if b&1: v^=a
        a=(a<<1)^(11 if a&4 else 0)
        b>>=1
    return v
H=closure(9,[[x^1 for x in range(8))]+[]] if False else [
    [x^1 for x in range(8)]+[8], [mul(2,x) for x in range(8)]+[8],
    [8]+[next(y for y in range(1,8) if mul(x,y)==1) for x in range(1,8)]+[0]])
assert len(H)==504 and not any(map(parity,H))
rank, reps={},[]
for tail in permutations(range(3,9)):
    p=bytes((0,1,2)+tail)
    k=len(reps)
    reps.append(p)
    tr=tab(p)
    for h in H: rank[h.translate(tr)]=k
assert len(rank)==362880 and len(reps)==720

J=bytes(range(11))
a=J[1:]+J[:1]
b=bytearray(J)
for cyc in ((2,6,10,7),(3,9,4,5)):
    for i,x in enumerate(cyc): b[x]=cyc[(i+1)%4]
M=closure(11,[a,b])
assert len(M)==7920
for s in M:
    if s!=J and s.translate(tab(s))==J:
        L=closure(11,[a,s],660)
        if len(L)==660: break
assert len(L)==660
cos,cr={},[]
for p in M:
    if p not in cos:
        j=len(cr)
        cr.append(p)
        for l in L: cos[l.translate(tab(p))]=j
assert len(cr)==12
G=[bytes(cos[r.translate(tab(p))] for r in cr) for p in M]
I=bytes(range(12))
Gfix=[p+bytes([11]) for p in M]
prefix=[bytes(u) for u in permutations(I,3)]
rem={u:bytes(x for x in I if x not in u) for u in prefix}
red={u:bytes.maketrans(rem[u],bytes(range(9))) for u in prefix}
T=[]
for i,j in combinations(I,2):
    t=bytearray(I)
    t[i],t[j]=t[j],t[i]
    T.append(bytes(t))

def run(name,K,budget=13):
    Kt=list(map(tab,K))
    norm,bases,sts,osize={},{},[],[]
    for u in prefix:
        if u in norm: continue
        j=len(bases)
        bases[j]=u
        st=[]
        for k in Kt:
            v=u.translate(k)
            rr=rem[u].translate(k)
            norm.setdefault(v,(j,bytes.maketrans(rr,bytes(range(9)))))
            if v==u: st.append(tab(rr.translate(red[u])))
        sts.append(st)
        osize.append(len(K)//len(st))
    assert sum(osize)==1320
    weight, cellmap, opts=[],{},[]
    for j,u in bases.items():
        rr=rem[u]
        lift=bytes.maketrans(bytes(range(9)),rr)
        us=[]
        for i,r in enumerate(reps):
            if (j,i) in cellmap: continue
            ids={rank[r.translate(s)] for s in sts[j]}
            c=len(weight)
            weight.append(len(ids)*osize[j])
            for z in ids: cellmap[j,z]=c
            p=u+r.translate(lift)
            if len(ids)<=3 and not parity(p): us.append((p,len(ids)))
        opts.append(us)
    def cell(q):
        j,tr=norm[q[:3]]
        return cellmap[j,rank[q[3:].translate(tr)]]
    masks,seed,sz,parts=[],[],[],[]
    for j,us in enumerate(opts):
        part=[]
        for p,m in us:
            tr=tab(p)
            hits={cell(t.translate(tr)) for t in T}
            if sum(weight[i] for i in hits)!=66*osize[j]*m: continue
            part.append(len(seed))
            seed.append(p)
            sz.append(m)
            masks.append(sum(1<<i for i in hits))
        parts.append(part)
    # First enumerate valid local configurations of mass three, but use
    # a lazy generator on large parts; no materialization of O(720^3).
    def configs(j,avail,limit=None):
        opts=[v for v in parts[j] if not masks[v]&avail]
        opts.sort(key=lambda v:(-sz[v],v))
        found=0
        def rec(start,left,used,sel):
            nonlocal found
            if left==0:
                found+=1
                yield sel,used
                return
            for i in range(start,len(opts)):
                if limit is not None and found>=limit: return
                v=opts[i]
                if sz[v]<=left and not masks[v]&used:
                    yield from rec(i+1,left-sz[v],used|masks[v],sel+(v,))
        yield from rec(0,3,0,())
    loc=[sum(1 for _ in configs(j,0,101)) for j in bases]
    print(name,"target order",len(K),"prefix orbit sizes",osize,
          "local triples per orbit (101 means >=101)",loc,flush=True)
    if 0 in loc: return False
    nodes=0
    deadline=monotonic()+budget
    def dfs(left,used,chosen):
        nonlocal nodes
        nodes+=1
        if monotonic()>deadline: raise TimeoutError
        if not left: return chosen
        j=min(left,key=lambda j:(loc[j],sum(not masks[v]&used for v in parts[j])))
        rest=[k for k in left if k!=j]
        for vs,mask in configs(j,used):
            sol=dfs(rest,used|mask,chosen+list(vs))
            if sol is not None: return sol
        return None
    try: sol=dfs(list(bases),0,[])
    except TimeoutError:
        print(" incomplete DFS nodes",nodes,flush=True)
        return False
    if sol is None:
        print(" exhaustive NO, nodes",nodes,flush=True)
        return False
    # Check by expanding the target group, independent of orbit weights,
    # then compare exact product sets modulo the free left group H only.
    packets={}
    def hcell(p):
        return p[:3],rank[p[3:].translate(red[p[:3]])]
    for v in sol:
        for k in Kt:
            p=seed[v].translate(k)
            packets[hcell(p)]=p
    assert len(packets)==3960 and set(Counter(u for u,r in packets).values())=={3}
    odd=set()
    for p in packets.values():
        tr=tab(p)
        for t in T: odd.add(hcell(t.translate(tr)))
    assert len(odd)==3960*66
    print("SOLUTION seeds",["".join(format(x,"x") for x in seed[v]) for v in sol],
          "centers",3960*504,"S12 products",len(odd)*504,
          "S16 products",3960*504*120,"DFS nodes",nodes,flush=True)
    return True

cases=[
    ("transitive M11",G),("M11 fixing infinity",Gfix),
    ("transitive-model M10",[q for p,q in zip(M,G) if p[0]==0]),
    ("fixed-infinity M10",[q for q in Gfix if q[0]==0]),
    ("12-point unordered pair",[q for q in G if {q[0],q[1]}=={0,1}]),
    ("11-point unordered pair",[q for p,q in zip(M,G) if {p[0],p[1]}=={0,1}]),
    ("12-point ordered pair",[q for q in G if q[:2]==bytes((0,1))]),
    ("11-point ordered pair",[q for p,q in zip(M,G) if p[:2]==bytes((0,1))]),
    ("fixed-infinity unordered pair",[q for q in Gfix if {q[0],q[1]}=={0,1}]),
    ("fixed-infinity ordered pair",[q for q in Gfix if q[:2]==bytes((0,1))]),
]
for action,D in (("twelve",G),("eleven plus infinity",Gfix)):
    for sub in ((0,1,2),(0,1,2,3)):
        block=set(sub)
        cases.append((action+" setwise "+str(sub),[q for q in D if {q[i] for i in sub}==block]))
for name,K in cases:
    if run(name,K): break
```
