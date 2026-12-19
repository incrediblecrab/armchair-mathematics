```python
from math import comb
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter, defaultdict
from time import monotonic
import base64,zlib
from pysat.solvers import Solver

blob="c-jrov1=1y7{K9Qxp?p0*Bg2S8@Q=@$$fY4;7|kE1KB!A3npO5WGHAd6iPb@f<fE_rwk#8g>>?7a1u<=(px-lsf(M46$(Y@pwGYXyj-K^@Wdf^C>^{CNd>L2U14&I(52(D?{eUB<gyeBVaucK(ec>v*!4K{IQD27T85sXZx|XzhN)p@m>X7xFNR-+KZd^s)~Qv=tCUqHw+S~{)+lN;BU%x?h<?N{ViYlrm_^JZ+IP6R%SOy*OfBYp%;%W%m^|iNOc~?VN$O~w?K;mJOd7mx@V&uW!g|6+LYUA=*iSe}I7%2;#+JF|o#lh&qvexjX*suiwG@^gmY<g2mMhCvN;{>KvXio#a+q?QvdCCvoMjXl7a5ls*BLh%j^Zl!l>16kX(<nsuF_K;DShR!GE|-_BjuU$LV2aUR^BL6Wv0ya|Amx}gsu!k#v)6RLS*5~%9k@=3STaKx%B1Qmm6OkBd(GB#FQr{T$tslDNaqk7nFNJ_%IlBgK;<b2TEFJF8"
raw=zlib.decompress(base64.b85decode(blob))
S=[divmod(int.from_bytes(raw[i:i+3],"little"),4096) for i in range(0,len(raw),3)]
assert len(S)==162
def C(n,k):return comb(n,k) if 0<=k<=n else 0
@lru_cache(None)
def parts(n,h):
    if not n:return ((),)
    return tuple((k,)+q for k in range(min(n,h),0,-1) for q in parts(n-k,k))
@lru_cache(None)
def sec(n,h):
    if not n:return ((),)
    return tuple((k,)+q for k in range(2,h+1) if C(k,2)<=n for q in sec(n-C(k,2),k))
def profiles(n,m):
    out=[]
    for p in parts(n,n):
        for o in sec(C(n,2)-sum(C(k,2) for k in p),len(p)):
            if len(o)<m or sum(o)>n*(m-2):continue
            L=max(p+o)
            if sum(C(k-1,2) for k in p+o)-C(L-1,2)>C(n-L,2):continue
            for h in set(p):
                d=n-h;dp=[0]+[1000]*d
                for k in o:
                    for j in range(d,k-2,-1):dp[j]=min(dp[j],dp[j-k+1]+1)
                if dp[d]>m-2:break
            else:out.append((p,o))
    return out

# A half-turn sweep of n affine points with no three on the pivot line
# is not assumed: many disjoint collinear sets may reverse at one direction.
# Put a pencil group G at infinity together with p. Every secant of the
# opposite color is swept at a marked direction, at p, or at a direction
# of a secant owned by a point outside G. Ungar's real direction bound
# therefore constrains how many secants these exterior owners must own.
# Combine that sweep bound with exact local incidence/owner packing.
def groups(p):
    t=0;out=[]
    for h in p:out.append(tuple(range(t,t+h)));t+=h
    return out

@lru_cache(None)
def local(p,o,q,v,sweep):
    n=sum(p);m=sum(q)
    if max(q)==m or max(v,default=0)==m:
        # The opposite color is collinear; Ungar then does not apply.
        ub=0
    else:ub=2*(m//2)
    kinds=sorted(set(o)); ks=sorted(set(v))
    oc=Counter(o); vc=Counter(v)
    # Choose for each point: counts of its own majority secants by size,
    # and counts of opposite-majority secants for which it is the owner.
    # Work in pencil groups, quotienting only permutations of indistinguishable
    # points within a group. No projective or reflection equivalence is used.
    @lru_cache(None)
    def opts(h):
        def solve(balance,K,capacities,exact):
            def rec(i,left,row):
                if i==len(K):
                    if left==0 or not exact:yield tuple(row)
                    return
                for z in range(min(capacities[i],left//K[i])+1):
                    yield from rec(i+1,left-z*K[i],row+[z])
            return rec(0,balance,[])
        ret=[]
        for t in solve(n-h,[k-1 for k in kinds],[oc[k] for k in kinds],True):
            for z in solve(m-sum(t),ks,[vc[k] for k in ks],False):
                if sum(z)>0:ret.append(t+z)
        return tuple(sorted(ret))
    count=tuple(k*oc[k] for k in kinds)+tuple(vc[k] for k in ks)
    gpmax=tuple(oc[k] for k in kinds)+tuple(vc[k] for k in ks)
    d=len(kinds)
    # When G goes to infinity, at most h marked red directions and one
    # p direction occur. Each other direction needs its own exterior-owned
    # opposite secant. Thus #owned in G <= len(v)+h+1-ub.
    def gen_group(h):
        O=opts(h); pool=set()
        mx=len(v)+h+1-ub if sweep else len(v)
        def dfs(l,start,s):
            if l==0:
                pool.add(s);return
            for j in range(start,len(O)):
                w=tuple(i+k for i,k in zip(s,O[j]))
                if sum(w[d:])+l-1>mx or any(i>k for i,k in zip(w,gpmax)):continue
                dfs(l-1,j,w)
        dfs(h,0,(0,)*len(count))
        return pool
    G=[gen_group(h) for h in p]
    if not all(G):return False
    G.sort(key=len)
    lo=[None]*(len(G)+1);hi=lo.copy()
    lo[-1]=hi[-1]=(0,)*len(count)
    for i in reversed(range(len(G))):
        coord=list(zip(*G[i]))
        lo[i]=tuple(x+min(y) for x,y in zip(lo[i+1],coord))
        hi[i]=tuple(x+max(y) for x,y in zip(hi[i+1],coord))
    @lru_cache(None)
    def check(i,s):
        if any(not l<=x<=h for l,x,h in zip(lo[i],s,hi[i])):return False
        if i==len(G):return True
        return any(check(i+1,tuple(x-y for x,y in zip(s,t))) for t in G[i])
    return check(0,count)

P,Q=profiles(8,11),profiles(11,8)
start=monotonic()
K=[(i,j) for i,j in S if local(*P[i],*Q[j],False) and local(*Q[j],*P[i],False)]
U=[(i,j) for i,j in K if local(*P[i],*Q[j],True) and local(*Q[j],*P[i],True)]
print("162 -> coupled size-by-owner and incidence packing",len(K),"-> with direction sweep bound",len(U),
      "time",round(monotonic()-start,1),flush=True)
print("remaining red IDs",Counter(i for i,j in U),"blue IDs",len(set(j for i,j in U)),flush=True)
for i in sorted(set(i for i,j in U)):print("red ID",i,P[i])

# Direct coupled SAT for every remaining profile. A k>=2 majority
# secant is indexed by its exact set and its unique owner. Cover all
# non-pencil same-color pairs exactly once; each point owns >=1 secant;
# each red-blue pair is consumed at most once. Unused mixed pairs are
# the ordinary lines. Pencil groups have fixed labels but no order.
from pysat.formula import IDPool
from pysat.card import CardEnc,EncType
def joint(p,o,q,v,limit):
    pool=IDPool(); clauses=[]
    def card(method,vs,k):
        if method==CardEnc.atmost and len(vs)<=k:return
        if method==CardEnc.equals and len(vs)==k:
            clauses.extend([x] for x in vs);return
        if method==CardEnc.equals and len(vs)<k:clauses.append([]);return
        clauses.extend(method(lits=vs,bound=k,vpool=pool,encoding=EncType.seqcounter).clauses)
    a=sum(p);b=sum(q)
    cross=defaultdict(list); selected=[]; anchors=[]
    for c,(pm,om,m) in enumerate(((p,o,b),(q,v,a))):
        G=groups(pm); n=sum(pm); tag={i:g for g,L in enumerate(G) for i in L}
        pairs={u:[] for u in combinations(range(n),2) if tag[u[0]]!=tag[u[1]]}
        owned=[[] for _ in range(m)]
        count=Counter(om); sels=defaultdict(list); candidates=[]
        for k in set(om):
            for L in combinations(range(n),k):
                if len({tag[i] for i in L})!=k:continue
                t=pool.id(); sels[k].append(t); candidates.append((k,L,t))
                for u in combinations(L,2):pairs[u].append(t)
                opts=[]
                for j in range(m):
                    x=pool.id();opts.append(x);owned[j].append(x);selected.append((c,L,j,x))
                    for i in L:cross[(i,j) if c==0 else (j,i)].append(x)
                    clauses.append([-x,t])
                clauses.append([-t]+opts)
                # Incidence in any mixed cell already ensures owner uniqueness
                # for overlapping *different* secants, not for one selected
                # secant with multiple different owners.
                card(CardEnc.atmost,opts,1)
        for k,vs in sels.items():
            if k!=2:card(CardEnc.equals,vs,count[k])
        for vs in pairs.values():card(CardEnc.equals,vs,1)
        clauses.extend(owned)
        # One largest unowned secant may be moved among all its pencil-label
        # orbits before solving. Use a single clause of representatives:
        # the two colors can be relabeled independently.
        orbit={}
        for k,L,t in candidates:
            if k==max(om): orbit.setdefault(tuple(sorted(pm[tag[i]] for i in L)),t)
        clauses.append(list(orbit.values()))
    for vs in cross.values():card(CardEnc.atmost,vs,1)
    with Solver(name='cadical195',bootstrap_with=clauses) as so:
        so.conf_budget(limit)
        val=so.solve_limited()
        if val:
            pos=set(x for x in so.get_model() if x>0)
            witness=[(c,L,j) for c,L,j,x in selected if x in pos]
            assert all(Counter(len(L) for d,L,j in witness if d==c)==Counter(z) for c,z in ((0,o),(1,v)))
            return True,witness
        return val,None

stats=Counter(); sat=[]; uns=[]; unknown=[]
for t,(i,j) in enumerate(U):
    if monotonic()-start>230:
        unknown+=U[t:];break
    res,model=joint(*P[i],*Q[j],450)
    stats[str(res)]+=1
    if res:
        sat.append((i,j))
        if len(sat)<=2:print("coupled SAT example",i,j,"blue profile",Q[j],"off-pencil (majority color, majority set, owner)",model,flush=True)
    elif res is False:uns.append((i,j))
    else:unknown.append((i,j))
print("coupled SAT counts",stats,"including unattempted: unknown",len(unknown),"seconds",round(monotonic()-start,1))
for name,lst in (("sat",sat),("unsat",uns),("unresolved",unknown)):
    packed=b''.join(((i<<12)|j).to_bytes(3,'little') for i,j in lst)
    print(name,len(lst),base64.b85encode(zlib.compress(packed,9)).decode())
```
