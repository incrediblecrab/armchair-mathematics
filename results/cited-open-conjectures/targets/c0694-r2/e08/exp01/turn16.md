```python
from itertools import permutations, combinations
from collections import Counter
from random import Random
from time import monotonic
from hashlib import sha256

# Try to realize the coupled small-orbit counts by a genuine packing.
# Unlike a projected witness, no two centers may collide even OUTSIDE
# the tested odd rows. Test the six-disjoint-edge assignment at n=16.
I=bytes(range(16)); A=tuple(range(4)); U=tuple(range(4,16))
edges=list(combinations(U,2))
T=list(combinations(range(16),2))
rng=Random(519073)
W=[(0,)+s for s in permutations((1,2,3))]
def sw(g,i,j):
    h=bytearray(g);h[i],h[j]=h[j],h[i];return bytes(h)
def ins(g,i,p):
    h=bytearray(g);h[i],h[p]=p,h[i];return bytes(h)
def cyc(w):
    h=bytearray(I)
    for i,j in zip(w,w[1:]+w[:1]):h[i]=j
    return bytes(h)
def parity(s):return sum(i>j for i,j in combinations(s,2))&1
def pack(g):return sum(v<<(4*i) for i,v in enumerate(g))
# Precompute the XOR masks for all swaps of input positions.
tables=[(i,j,tuple(a*((1<<(4*i))+(1<<(4*j))) for a in range(16)))
        for i,j in T]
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
assert len(low)==17220
E={};occ={};role={}
def put(key,g,rr,name):
    assert key not in E and all(r not in occ for r in rr)
    E[key]=(g,rr);role[key]=name
    occ.update(dict.fromkeys(rr,key))
def drop(key):
    g,rr=E.pop(key);del role[key]
    for r in rr:del occ[r]
def can(g):
    v=pack(g)
    return all((v^lut[g[i]^g[j]]) not in occ for i,j,lut in tables)
seed=[I]+[sw(cyc(w),4+2*i,5+2*i) for i,w in enumerate(W)]
def frozen(g,name):
    key=-1-sum(j<0 for j in E) if len(E)<25 else -1-len(E)
    put(key,g,footprint(g),name)
for g in seed:frozen(g,"pin")

def build_special():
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
            else:return "parity"
            ss=[s for s in ss if pack(s) not in occ]
            bb=[b for b in bb if pack(b) not in occ]
        fixed=set(E); pairsOK=False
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
                else:pairsOK=True;break
            if pairsOK:break
        if not pairsOK:return "matching"
    return "ok"

def audit(label):
    centers=sorted(g for g,rr in E.values())
    # Independent byte permutations, no XOR lookup in this check.
    fact=set()
    for g in centers:
        assert not parity(g)
        for i,j in T:
            r=sw(g,i,j)
            assert r not in fact
            fact.add(r)
    hist=Counter(sum(g[p]!=p for p in U) for g in low&fact)
    print(label,"centers",len(centers),"distinct products",len(fact),
          "target covered by outside support",sorted(hist.items()),
          "roles",sorted(Counter(role.values()).items()),
          "SHA256",sha256(b''.join(centers)).hexdigest(),flush=True)
    return len(low-fact)

def run():
    st=monotonic()
    status=build_special()
    print("special packing",status,"centers",len(E),"sec",round(monotonic()-st,1),flush=True)
    if status!="ok":
        audit("partial");return
    tri=[]
    for h in base[1]:
        for i,j,k in combinations(A,3):
            for p,q,r in permutations(U,3):
                tri.append(ins(ins(ins(h,i,p),j,q),k,r))
    rng.shuffle(tri)
    # Triangle centers cover three generic rows each. Keep these fixed
    # initially; reserve extra exterior swaps for the remaining rows.
    for g in tri:
        if can(g):frozen(g,"triangle")
    jobs=sorted(r for r in low if pack(r) not in occ)
    assert all(sum(r[p]!=p for p in U)==2 and
               any(r[p]<4 for p in U if r[p]!=p) for r in jobs)
    domains=[[e for e in edges if r[e[0]]==e[0] and r[e[1]]==e[1]]
             for r in jobs]
    todo=list(range(len(jobs)));rng.shuffle(todo)
    print("frozen",len(E),"generic jobs",len(jobs),"elapsed",round(monotonic()-st,1),flush=True)
    # Private options hit exactly their own low row. Unplace conflicting
    # private options, but never displace a pin or an earlier frozen center.
    stalled=[];last={};best=len(jobs);steps=0
    while todo and monotonic()-st<185:
        i=todo.pop();r=jobs[i];d=domains[i];rng.shuffle(d)
        score=10**9;pick=block=None
        for e in d:
            g=sw(r,*e);rr=footprint(g)
            bad={occ[v] for v in rr if v in occ}
            if any(j<0 for j in bad):continue
            s=8*len(bad)+(3 if last.get(i)==e else 0)+rng.randrange(3)
            if s<score:
                score=s;pick=(g,rr,e);block=bad
                if not bad:break
        if pick is None:
            stalled.append(i);continue
        for j in sorted(block):
            drop(j);todo.append(j)
        g,rr,last[i]=pick;put(i,g,rr,"private")
        steps+=1
        left=len(todo)+len(stalled)
        if left<best:
            best=left
            if best in (2000,500,100,20,5,0):
                print("remaining",best,"steps",steps,"elapsed",round(monotonic()-st,1),flush=True)
        if steps%50==0 and todo:
            j=rng.randrange(len(todo));todo[j],todo[-1]=todo[-1],todo[j]
    miss=audit("exact packing")
    print("uncovered low targets",miss,"frozen-domain failures",len(stalled),
          "best unfinished",best,"complete",miss==0,flush=True)
run()
```
