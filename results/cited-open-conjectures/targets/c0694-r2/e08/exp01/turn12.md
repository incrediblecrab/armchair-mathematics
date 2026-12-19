```python
from itertools import permutations, combinations
from functools import lru_cache
from collections import Counter, defaultdict
from random import Random
from math import factorial
from hashlib import sha256
import networkx as nx

# Extend the pointwise size-55 witness to bounded counts for ALL parent
# orbits moving three outsiders, including all their fifth-marker rows.
# The extension does not impose any symmetry on the twelve copies.
I=bytes(range(16)); A=tuple(range(4)); U=tuple(range(4,16))
T=list(combinations(range(16),2)); edges=list(combinations(U,2))
W=[(0,)+s for s in permutations((1,2,3))]
def sw(g,i,j):
    a=bytearray(g);a[i],a[j]=a[j],a[i];return bytes(a)
def ins(g,i,p):
    a=bytearray(g);a[i],a[p]=p,a[i];return bytes(a)
def cyc(w):
    a=bytearray(I)
    for i,j in zip(w,w[1:]+w[:1]):a[i]=j
    return bytes(a)
def parity(s):return sum(i>j for i,j in combinations(s,2))&1
def dist(g,h):return sum(i!=j for i,j in zip(g,h))
base=[[bytes(s)+I[4:] for s in permutations(A) if parity(s)==a] for a in range(2)]
low=set()
for k in range(3):
    for sub in combinations(U,k):
        v=A+sub
        for s in permutations(v):
            if not parity(s) or any(x==y for x,y in zip(sub,s[4:])):continue
            g=bytearray(I)
            for x,y in zip(v,s):g[x]=y
            low.add(bytes(g))
S={h:{ins(h,i,p):(i,p) for i in A for p in U} for h in base[0]}
B={h:{sw(h,*e):e for e in edges} for h in base[0]}
keys=[(h,i,p) for h in base[1] for i in A for p in U]
idx={s:i for i,s in enumerate(keys)}
high={sw(ins(h,i,p),*e):(k,j) for k,(h,i,p) in enumerate(keys)
      for j,e in enumerate(edges) if p not in e}
target=low|high.keys()
@lru_cache(maxsize=130000)
def hits(g):
    v=[p for p in U if g[p]!=p]
    ts=T if len(v)<=3 else sorted({tuple(sorted((p,g.index(p)))) for p in v})
    return tuple(r for i,j in ts if (r:=sw(g,i,j)) in target)
def mask(xs):return sum(1<<j for j in xs)
def bits(x):
    while x:
        a=x&-x;yield a.bit_length()-1;x-=a
jobs={};tri=[]
for h in base[1]:
    for i,j in combinations(A,2):
        for p,q in permutations(U,2):
            jobs[ins(ins(h,i,p),j,q)]=idx[h,i,p],idx[h,j,q]
    for i in A:
        for p,q in permutations(U,2):
            jobs[ins(ins(h,i,p),p,q)]=idx[h,i,p],idx[h,i,q]
    for i,j,k in combinations(A,3):
        for p,q,s in permutations(U,3):
            tri.append((ins(ins(ins(h,i,p),j,q),k,s),
                        (ins(ins(h,j,q),k,s),ins(ins(h,i,p),k,s),ins(ins(h,i,p),j,q))))
Random(184761).shuffle(tri)
def initial(spec,seedno):
    rng=Random(seedno)
    seed=[I]+[sw(cyc(w),*v) if v[0]>=4 else ins(cyc(w),*v) for w,v in zip(W,spec)]
    E=set();used=set()
    def safe(g):return all(dist(g,h)>4 for h in seed)
    def take(g):
        rr=hits(g)
        assert rr and used.isdisjoint(rr) and g not in E
        E.add(g);used.update(rr)
    for g in seed:take(g)
    for h in base[0]:
        ss=set(S[h])-used;bb=set(B[h])-used
        if (len(ss)+len(bb))%2:
            vv=[(i,p,q) for i in A for p,q in permutations(U,2)]
            rng.shuffle(vv)
            for i,p,q in vv:
                g=ins(ins(h,i,p),p,q)
                if safe(g) and used.isdisjoint(hits(g)):take(g);break
            else:raise ValueError("parity")
            ss-=used;bb-=used
        orig=sorted(bb)
        for rep in range(50):
            bv=orig.copy();rng.shuffle(bv);pp=[]
            while len(bv)>len(ss):
                a=bv.pop()
                for j,b in enumerate(bv):
                    if set(B[h][a]).isdisjoint(B[h][b]) and safe(sw(a,*B[h][b])):
                        pp.append(sw(a,*B[h][b]));bv.pop(j);break
                else:break
            if len(bv)!=len(ss):continue
            adj={a:[b for b in bv if S[h][a][1] not in B[h][b] and
                    safe(g:=sw(a,*B[h][b])) and used.isdisjoint(hits(g))] for a in sorted(ss)}
            mate={}
            def aug(a,seen):
                for b in adj[a]:
                    if b in seen:continue
                    seen.add(b)
                    if b not in mate or aug(mate[b],seen):mate[b]=a;return True
                return False
            if all(aug(a,set()) for a in sorted(ss,key=lambda a:len(adj[a]))):
                for g in pp:take(g)
                for b,a in mate.items():take(sw(a,*B[h][b]))
                break
        else:raise ValueError("low matching")
    for g,rr in tri:
        if used.isdisjoint(rr) and safe(g):take(g)
    free=[mask(j for j,e in enumerate(edges) if p not in e) for h,i,p in keys]
    for r in used:
        if r in high:
            k,j=high[r];free[k]&=~(1<<j)
    J=defaultdict(list)
    for r,(a,b) in jobs.items():
        if r in used:continue
        dom=free[a]&free[b]
        near=[s for s in seed if dist(r,s)<=6]
        if near:dom=mask(j for j in bits(dom) if all(dist(sw(r,*edges[j]),s)>4 for s in near))
        J[a//48].append((r,a,b,dom))
    deg=Counter(k for js in J.values() for _,a,b,_ in js for k in (a,b))
    rem=[f.bit_count()-deg[k] for k,f in enumerate(free)]
    assert min(rem)>=0 and 1 not in rem
    reserved={}
    for k,(h,i,p) in enumerate(keys):
        if not rem[k]%2:continue
        pp=list(combinations([q for q in U if q!=p],3));rng.shuffle(pp)
        for a,b,c in pp:
            z=mask(edges.index(e) for e in ((a,b),(a,c),(b,c)))
            if free[k]&z!=z:continue
            g=bytearray(ins(h,i,p));g[a],g[b],g[c]=b,c,a;g=bytes(g)
            if safe(g):reserved[k]=g;free[k]^=z;break
        else:raise ValueError("reserve")
    for group,js in sorted(J.items()):
        for rep in range(25):
            avail=free.copy();left=list(range(len(js)));rng.shuffle(left);chosen=[]
            while left:
                mi=min(range(len(left)),key=lambda t:(avail[js[left[t]][1]]&
                       avail[js[left[t]][2]]&js[left[t]][3]).bit_count())
                t=left[mi];left[mi]=left[-1];left.pop();r,a,b,dom=js[t]
                opts=list(bits(avail[a]&avail[b]&dom))
                if not opts:break
                j=rng.choice(opts);avail[a]^=1<<j;avail[b]^=1<<j;chosen.append((r,j))
            if len(chosen)!=len(js):continue
            todo=[]
            for k in range(group*48,(group+1)*48):
                h,i,p=keys[k];u=ins(h,i,p);cs=list(bits(avail[k]))
                gr=nx.Graph();gr.add_nodes_from(cs)
                for x,y in combinations(cs,2):
                    if set(edges[x]).isdisjoint(edges[y]) and safe(sw(sw(u,*edges[x]),*edges[y])):
                        gr.add_edge(x,y)
                mm=nx.max_weight_matching(gr,maxcardinality=True)
                if len(mm)*2!=len(cs):break
                todo.extend(sw(sw(u,*edges[x]),*edges[y]) for x,y in mm)
            else:
                for r,j in chosen:take(sw(r,*edges[j]))
                for k in range(group*48,(group+1)*48):
                    if k in reserved:take(reserved[k])
                for g in todo:take(g)
                break
        else:raise ValueError("edge coloring")
    assert used==target
    return E

# Trace the three moved outside labels around marked cycles. A pure
# 3-cycle has one role of multiplicity 3. Otherwise all three slots
# have named, distinct roles. Parent size is respectively 440 or 1320.
def orbit(g):
    roles=[];a=bytearray(I);v=4
    for i in A:
        x=i;y=g[i]
        while y>=4:
            roles.append(y);a[x]=v;x,v,y=v,v+1,g[y]
        a[x]=y
    if not roles:
        a[4:7]=bytes((5,6,4))
        roles=tuple(j for j in U if g[j]!=j)
    return bytes(a),roles
OR={}
for s in permutations(range(7)):
    if not parity(s) or any(s[j]==j for j in (4,5,6)):continue
    if any(s[j]>=4 and s[s[j]]==j for j in (4,5,6)):continue
    o,roles=orbit(bytes(s)+I[7:])
    d=3 if all(o[j]>=4 for j in (4,5,6)) else 1
    OR[o]=d
assert sum(1320//d for d in OR.values())==322080
def extend(name,spec,seedno):
    E=initial(spec,seedno)
    cnt=Counter();role=Counter();byrow=Counter()
    for g in E:
        v=[p for p in U if g[p]!=p]
        ts=T if len(v)<=3 else sorted({tuple(sorted((p,g.index(p)))) for p in v})
        for i,j in ts:
            r=sw(g,i,j)
            if r in target:continue
            if sum(r[p]!=p for p in U)!=3:continue
            o,rr=orbit(r);d=OR[o]
            cnt[o]+=1;byrow[r]+=1
            for k,p in enumerate(rr):role[o,k//d,p]+=1
    # Compute residual counts in *every* fifth-marker suborbit.
    # Initial rows come from actual sets, so all exact double counts hold.
    neg=[];res={};ext=0
    for o,d in sorted(OR.items()):
        X=1320//d-cnt[o];z=[]
        for p in U:
            moved=[110-role[o,k,p] for k in range(3//d)]
            off=X-sum(moved)
            z.append((off,moved))
            if min([off]+moved)<0:neg.append((min([off]+moved),o.hex(),p))
        assert all(sum(z[p][1][k] for p in range(12))==d*X for k in range(3//d))
        assert sum(u for u,mm in z)==9*X
        res[o]=(X,z);ext+=X
    print(name,"initial centers",len(E),"new parent rows",len(OR),
          "individual new rows overcovered",sum(v>1 for v in byrow.values()),
          "negative residual suborbits",len(neg),"worst",sorted(neg)[:3],flush=True)
    if neg:return
    # Append a disjoint outside swap to each parent shape o. On deleting
    # that swap the odd result has precisely its old marked roles. Give
    # off-role capacity either to endpoints of the swap or to fixed points.
    # New even orbits were absent from the construction: the only k=5
    # centers there have one mixed insertion and TWO exterior swaps.
    oldshape=set()
    for g in E:
        if sum(g[p]!=p for p in U)==5:
            assert sum(g[p]!=p and g[p]>=4 and g[g[p]]==p for p in U)==4
    dig=sha256();minimum=10**9
    for o,(X,z) in sorted(res.items()):
        d=OR[o];minimum=min(minimum,min(min([a]+b) for a,b in z))
        ep=[0]*12;need=2*X
        for i,(off,_) in enumerate(z):
            ep[i]=min(off,need);need-=ep[i]
        assert need==0
        # The fiber cardinalities follow also by orbit-stabilizer:
        # 36 choices of the outside swap; 7 off fixed points, 2 endpoints.
        parent_capacity=(1320//d)*36
        assert X<=parent_capacity
        vals=[]
        for i,(off,moved) in enumerate(z):
            f=[off-ep[i],ep[i]]+moved
            mult=[7,2]+[d]*(3//d)
            assert sum(f)==X and all(0<=v<=parent_capacity*m//12 for v,m in zip(f,mult))
            vals.append(f)
        assert list(map(sum,zip(*vals)))==[m*X for m in mult]
        dig.update(o+X.to_bytes(4,'big')+b''.join(v.to_bytes(4,'big') for f in vals for v in f))
    print("EXACT BOUNDED extension: all fifth-marker roles over k<=3, old+new mass",
          len(E),ext,"minimum residual",minimum,"initial SHA",sha256(b''.join(sorted(E))).hexdigest(),
          "extension SHA",dig.hexdigest(),flush=True)
for nm,sp,sd in [("matching",[(4+2*i,5+2*i) for i in range(6)],72451),
                 ("star",[(4,5+i) for i in range(6)],72452),
                 ("singletons",[(0,4+i) for i in range(6)],72453)]:
    extend(nm,sp,sd)
```
