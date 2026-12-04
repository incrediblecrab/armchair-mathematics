```python
from itertools import permutations, combinations
from collections import Counter
from random import Random
from time import monotonic
from hashlib import sha256

# Pack all 48,900 actual odd targets simultaneously, allowing repairs
# on the two-outsider boundary rather than freezing its first packing.
I=bytes(range(16)); A=tuple(range(4)); U=tuple(range(4,16))
edges=list(combinations(U,2)); T=list(combinations(I,2))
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
def pack(g):return sum(v<<(4*i) for i,v in enumerate(g))
tables=[(i,j,tuple(a*((1<<(4*i))+(1<<(4*j))) for a in range(16))) for i,j in T]
def footprint(g):
    v=pack(g)
    return tuple(v^lut[g[i]^g[j]] for i,j,lut in tables)
base=[[bytes(s)+I[4:] for s in permutations(A) if parity(s)==a] for a in (0,1)]
low=set()
for k in range(3):
    for sub in combinations(U,k):
        v=A+sub
        for s in permutations(v):
            if not parity(s) or any(x==y for x,y in zip(sub,s[4:])):continue
            g=bytearray(I)
            for x,y in zip(v,s):g[x]=y
            low.add(bytes(g))
keys=[(h,i,p) for h in base[1] for i in A for p in U]
high={sw(ins(h,i,p),*e):(k,j) for k,(h,i,p) in enumerate(keys)
      for j,e in enumerate(edges) if p not in e}
target={pack(r):r for r in sorted(low|high.keys())}
assert (len(low),len(high),len(target))==(17220,31680,48900)
rng=Random(519073); E={};occ={};vis={};role={}
def put(key,g,rr,name):
    assert key not in E
    E[key]=(g,rr);role[key]=name
    occ.update(dict.fromkeys(rr,key))
    vis[key]=tuple(r for r in rr if r in target)
def drop(key):
    g,rr=E.pop(key);del role[key],vis[key]
    for r in rr:del occ[r]
def can(g):
    v=pack(g)
    return all((v^lut[g[i]^g[j]]) not in occ for i,j,lut in tables)
seed=[I]+[sw(cyc(w),4+2*i,5+2*i) for i,w in enumerate(W)]
def frozen(g,name):
    assert can(g)
    put(-1-len(E),g,footprint(g),name)
for g in seed:frozen(g,"pin")
def special():
    for h in base[0]:
        S={ins(h,i,p):(i,p) for i in A for p in U}
        B={sw(h,*e):e for e in edges}
        ss=[s for s in sorted(S) if pack(s) not in occ]
        bb=[b for b in sorted(B) if pack(b) not in occ]
        if (len(ss)+len(bb))%2:
            vv=[(i,p,q) for i in A for p,q in permutations(U,2)]
            rng.shuffle(vv)
            for i,p,q in vv:
                g=ins(ins(h,i,p),p,q)
                if can(g):frozen(g,"parity");break
            else:raise ValueError("parity")
            ss=[s for s in ss if pack(s) not in occ];bb=[b for b in bb if pack(b) not in occ]
        fixed=set(E);ok=False
        for rep in range(30):
            for j in list(set(E)-fixed):drop(j)
            bv=bb.copy();rng.shuffle(bv)
            while len(bv)>len(ss):
                a=bv.pop()
                for j,b in enumerate(bv):
                    if set(B[a]).isdisjoint(B[b]) and can(g:=sw(a,*B[b])):
                        frozen(g,"purepair");bv.pop(j);break
                else:break
            if len(bv)!=len(ss):continue
            adj={a:[b for b in bv if S[a][1] not in B[b] and can(sw(a,*B[b]))] for a in ss}
            before=set(E)
            for att in range(90):
                for j in list(set(E)-before):drop(j)
                mate={}
                def aug(a,seen):
                    for b in adj[a]:
                        if b in seen:continue
                        seen.add(b)
                        if b not in mate or aug(mate[b],seen):mate[b]=a;return True
                    return False
                if not all(aug(a,set()) for a in sorted(ss,key=lambda a:len(adj[a]))):break
                for b,a in mate.items():
                    g=sw(a,*B[b])
                    if not can(g):adj[a].remove(b);break
                    frozen(g,"mixedpair")
                else:ok=True;break
            if ok:break
        assert ok
special()
tri=[]
for h in base[1]:
    for i,j,k in combinations(A,3):
        for p,q,r in permutations(U,3):
            tri.append(ins(ins(ins(h,i,p),j,q),k,r))
rng.shuffle(tri)
for g in tri:
    if can(g):frozen(g,"triangle")
jobs=sorted(r for r in low if pack(r) not in occ)
domains=[[e for e in edges if r[e[0]]==e[0] and r[e[1]]==e[1]] for r in jobs]
todo=list(range(len(jobs)));rng.shuffle(todo);steps=0;last={}
while todo:
    i=todo.pop();r=jobs[i];d=domains[i];rng.shuffle(d);score=10**9;pick=None
    for e in d:
        g=sw(r,*e);rr=footprint(g);bad={occ[v] for v in rr if v in occ}
        if any(j<0 for j in bad):continue
        s=8*len(bad)+(3 if last.get(i)==e else 0)+rng.randrange(3)
        if s<score:
            score=s;pick=(g,rr,e,bad)
            if not bad:break
    assert pick is not None
    g,rr,last[i],block=pick
    for j in sorted(block):drop(j);todo.append(j)
    put(i,g,rr,"private");steps+=1
    if steps%50==0 and todo:
        j=rng.randrange(len(todo));todo[j],todo[-1]=todo[-1],todo[j]
assert all(pack(r) in occ for r in low)
print("initial low packing",len(E),"uncovered high",sum(pack(r) not in occ for r in high),flush=True)

# For each marked insertion, finish as many residual exterior swaps as
# possible in disjoint pairs, with an exterior triangle for odd degree.
serial=len(jobs)
for h,i,p in keys:
    u=ins(h,i,p)
    z=[e for e in edges if p not in e and pack(sw(u,*e)) not in occ]
    if len(z)%2:
        for a,b,c in combinations(U,3):
            if not all(e in z for e in ((a,b),(a,c),(b,c))):continue
            g=bytearray(u);g[a],g[b],g[c]=b,c,a;g=bytes(g)
            if can(g):
                put(serial,g,footprint(g),"high3");serial+=1
                for e in ((a,b),(a,c),(b,c)):z.remove(e)
                break
    rng.shuffle(z)
    while z:
        a=z.pop()
        for j,b in enumerate(z):
            if set(a).isdisjoint(b) and can(g:=sw(sw(u,*a),*b)):
                put(serial,g,footprint(g),"high2");serial+=1
                z.pop(j);break

missing=set(target)-occ.keys();best=len(missing)
bestE=sorted(g for g,rr in E.values());beststep=0
print("after greedy corrections:",len(E),"centers, missing",best,flush=True)
rng.seed(8197631)
until={};st=monotonic();lastbest=0
for it in range(1,65001):
    if not missing or monotonic()-st>170:break
    r=rng.choice(sorted(missing));g0=target[r]
    # The delta is exact: each victim's target footprint is disjoint from
    # every other victim's, and the proposed center replaces all of them.
    bestscore=10**6;pick=None
    for a,b in T:
        g=sw(g0,a,b);rr=footprint(g)
        bad={occ[v] for v in rr if v in occ}
        if any(-7<=j<0 for j in bad):continue
        seen=tuple(v for v in rr if v in target)
        delta=sum(len(vis[j]) for j in bad)-len(seen)
        tabu=until.get(g,0)>it
        score=100*delta+11*len(bad)+rng.randrange(32)
        if tabu and len(missing)+delta>=best:score+=220
        if it-lastbest>1200:score+=rng.randrange(90)
        if score<bestscore:
            bestscore=score;pick=g,rr,seen,bad
    if pick is None:continue
    g,rr,seen,bad=pick
    for j in bad:
        until[E[j][0]]=it+25+rng.randrange(45)
        missing.update(vis[j]);drop(j)
    put(serial,g,rr,"repair");serial+=1;missing.difference_update(seen)
    if len(missing)<best:
        best=len(missing);lastbest=beststep=it
        if best<20 or best%25==0:print("best",best,"move",it,flush=True)
        bestE=sorted(g for g,rr in E.values())
    if it%3000==0:
        print("repair moves",it,"best/current",best,len(missing),"sec",round(monotonic()-st,1),flush=True)
print("best move",beststep,"missing",best,"centers",len(bestE),flush=True)
# Free the occurrence table before performing independent full enumeration.
E.clear();occ.clear();vis.clear()
fact=set()
for g in bestE:
    assert not parity(g)
    for a,b in T:
        r=sw(g,a,b)
        assert r not in fact
        fact.add(r)
assert all(g in bestE for g in seed)
deficit=Counter(high[r][0] for r in high if r not in fact)
assert len(low-fact)+sum(deficit.values())==best
print("EXACT disjoint products",len(fact),"low missing",len(low-fact),
      "high missing",sum(deficit.values()),"deficit histogram",sorted(Counter(deficit.values()).items()),
      "SHA256",sha256(b''.join(bestE)).hexdigest(),flush=True)
```
