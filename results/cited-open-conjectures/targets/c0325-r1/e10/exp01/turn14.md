```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, permutations, product
from math import comb
from time import monotonic
import base64,zlib
from pysat.card import CardEnc,EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

def unpack(s):
    z=zlib.decompress(base64.b85decode(s))
    return [divmod(int.from_bytes(z[k:k+3],"little"),4096) for k in range(0,len(z),3)]

rows=unpack("c-jrov1=1i9Ki8!xp?pKYla@d9^6!Y$$NLd!J!7S2eNf26>PxZWGHAd6iPb@f<fF|GlU=(+R4AcNid}?y~Q(&E^Z<!6hv^)&%f|_u|gX0IHHVLM%Ws@hSu1uF}Xn!(~H@Q*^fDlSr{tAhNWxiS+*=YmIKR?r7d)XzAzAm!bq43Ghr^A2^Ye5;g|47V3o8%*<jgVa+748MM{;@&gf+HGX@#Mj8VokW0o<`=-%S`HfxS`N9uU%ICoq*O2;S1(qWtUCfa1P$+H%d7Oz`;X|dv2^{jakPtUXG+4mfJ9tOsNdEiapUEqD-LtqiO3VaMyfv<sYfggeEz(!6tr<b#pvy*d>bCh#Za8__xP!)VG_*w9~;BP^s+)?f-ZKb1ZE4xZxd7uoGN6JunqKuTM%5&wV@=BR1Gi9#-7fceHu`!h~k(gLac`V6^RHstjt0(vC<K6l{Zwyz?")
assert len(rows)==len(set(rows))==145

@lru_cache(None)
def parts(n,h):
    if not n:return ((),)
    return tuple((k,)+q for k in range(min(n,h),0,-1) for q in parts(n-k,k))
@lru_cache(None)
def sec(n,h):
    if not n:return ((),)
    return tuple((k,)+q for k in range(2,h+1) if comb(k,2)<=n for q in sec(n-comb(k,2),k))
def profiles(n,m):
    out=[]
    for p in parts(n,n):
        for o in sec(comb(n,2)-sum(comb(k,2) for k in p),len(p)):
            if len(o)<m or sum(o)>n*(m-2):continue
            L=max(p+o)
            if sum(comb(k-1,2) for k in p+o)-comb(L-1,2)>comb(n-L,2):continue
            for h in p:
                d=n-h;dp=[0]+[1000]*d
                for k in o:
                    for j in range(d,k-2,-1):dp[j]=min(dp[j],dp[j-k+1]+1)
                if dp[d]>m-2:break
            else:out.append((p,o))
    return out

def masks(n,k):
    return [sum(1<<j for j in v) for v in combinations(range(n),k)]
def bits(x):
    return tuple(j for j in range(x.bit_length()) if x>>j&1)

P,Q=profiles(8,11),profiles(11,8)
@lru_cache(None)
def red_templates(i):
    p,o=P[i]; pencil=[]; s=0
    for h in p:pencil.append(((1<<h)-1)<<s);s+=h
    bysize=defaultdict(list)
    for G in pencil:bysize[G.bit_count()].append(G)
    # Generate the FULL pencil stabilizer: permute equal-sized groups
    # and permute the points of each group. No order on directions fixed.
    perms=[]
    for dest in product(*(permutations(V) for V in bysize.values())):
        targets=dict(zip((G for V in bysize.values() for G in V),(G for v in dest for G in v)))
        for inside in product(*(permutations(bits(targets[G])) for G in pencil)):
            perm=[0]*8
            for G,L in zip(pencil,inside):
                for x,y in zip(bits(G),L):perm[x]=y
            img=[0]*256
            for x in range(1,256):img[x]=img[x&(x-1)]|1<<perm[(x&-x).bit_length()-1]
            perms.append(img)
    big=tuple(k for k in o if k>=3)
    cross=[m for m in masks(8,2) if not any(m&G==m for G in pencil)]
    cand={k:[L for L in masks(8,k) if all((L&G).bit_count()<=1 for G in pencil)] for k in set(big)}
    allstruct=set()
    def design(sofar):
        d=len(sofar)
        if d==len(big):
            lines=tuple(sorted(sofar+[m for m in cross if not any(m&L==m for L in sofar)]))
            assert Counter(x.bit_count() for x in lines)==Counter(o)
            allstruct.add(lines);return
        for L in cand[big[d]]:
            if d and big[d]==big[d-1] and L<=sofar[-1]:continue
            if all((L&S).bit_count()<=1 for S in sofar):design(sofar+[L])
    design([])
    templates=[]
    while allstruct:
        L=min(allstruct); aut=[]
        for pm in perms:
            M=tuple(sorted(pm[x] for x in L));allstruct.discard(M)
            if M==L:aut.append(tuple(L.index(pm[x]) for x in L))
        # Unlabelled blue points are bins of red secants, all nonempty.
        # Distinct secants sharing an owner must be disjoint on the red side.
        bundles=set()
        def own(k,bins,used):
            if len(bins)+len(L)-k<11:return
            if k==len(L):
                if len(bins)==11:bundles.add(tuple(sorted(bins)))
                return
            if len(bins)<11:own(k+1,bins+[(k,)],used+[L[k]])
            for j,u in enumerate(used):
                if not u&L[k]:
                    own(k+1,bins[:j]+[bins[j]+(k,)]+bins[j+1:],
                        used[:j]+[u|L[k]]+used[j+1:])
        own(0,[],[])
        while bundles:
            b=min(bundles);baut=[]
            for pm in aut:
                bb=[tuple(sorted(pm[t] for t in y)) for y in b]
                image=tuple(sorted(bb));bundles.discard(image)
                if image==b:baut.append(tuple(b.index(y) for y in bb))
            forbidden=tuple(sum(L[t] for t in B) for B in b)
            assert all(x.bit_count()==sum(L[t].bit_count() for t in B) for x,B in zip(forbidden,b))
            templates.append((pencil,L,b,forbidden,tuple(set(baut))))
    return templates

def solve(template,q,v,budget):
    pencil,L,b,forbidden,aut=template
    pool=IDPool(); clauses=[]
    def card(vs,k,exact):
        if k<0 or exact and k>len(vs):clauses.append([]);return
        if not exact and k>=len(vs):return
        if k==0:clauses.extend([-x] for x in vs);return
        if exact and k==len(vs):clauses.extend([x] for x in vs);return
        if k==1 and len(vs)<=8:
            if exact:clauses.append(vs)
            clauses.extend([-x,-y] for x,y in combinations(vs,2));return
        fn=CardEnc.equals if exact else CardEnc.atmost
        clauses.extend(fn(lits=vs,bound=k,vpool=pool,encoding=EncType.seqcounter).clauses)
    pairs={tuple(z):[] for z in combinations(range(11),2)}
    onp=[[] for _ in range(11)]; own=[[] for _ in range(8)]
    mx=[[[] for j in range(11)] for i in range(8)]
    sels=[]; biggest={}
    for k,count in Counter(q).items():
        if k==1:continue
        vs=[]
        for m in masks(11,k):
            x=pool.id();vs.append(x);sels.append((x,19,m))
            if k==q[0]:biggest[m]=x
            J=bits(m)
            for j in J:onp[j].append(x)
            for u in combinations(J,2):pairs[u].append(x)
        card(vs,count,True)
    for vs in onp:card(vs,1,1 not in q)
    # Anchor one largest blue pencil group, retaining one representative
    # from EVERY orbit under genuine automorphisms of the red-owner template.
    if biggest:
        left=set(biggest);reps=[]
        while left:
            m=min(left);reps.append(biggest[m])
            for sigma in aut:left.discard(sum(1<<sigma[j] for j in bits(m)))
        clauses.append(reps)
    for k,count in Counter(v).items():
        vs=[]
        for i in range(8):
            free=[j for j in range(11) if not forbidden[j]>>i&1]
            for J in combinations(free,k):
                x=pool.id();vs.append(x);own[i].append(x)
                for j in J:mx[i][j].append(x)
                for u in combinations(J,2):pairs[u].append(x)
                sels.append((x,i,sum(1<<j for j in J)))
        if k!=2:card(vs,count,True)
    for vs in pairs.values():card(vs,1,True)
    for vs in own:clauses.append(vs)
    for col in mx:
        for vs in col:card(vs,1,False)
    with Solver(name="cadical195",bootstrap_with=clauses) as so:
        so.conf_budget(budget)
        res=so.solve_limited()
        if res is not True:return res
        pos=set(x for x in so.get_model() if x>0)
    selected=[(i,u) for x,i,u in sels if x in pos]
    assert Counter(u.bit_count() for i,u in selected if i!=19)==Counter(v)
    lines=[(1<<19)|u for u in pencil]+[L[t]|1<<(8+j) for j,B in enumerate(b) for t in B]
    lines += [(1<<i)|(u<<8) for i,u in selected]
    for j in range(11):
        if not any(i==19 and u>>j&1 for i,u in selected):lines.append(1<<19|1<<(j+8))
    for i,j in product(range(8),range(8,19)):
        u=1<<i|1<<j
        if not any(z&u==u for z in lines):lines.append(u)
    assert sum(comb(z.bit_count(),2) for z in lines)==190
    assert len({pair for z in lines for pair in combinations(bits(z),2)})==190
    return True

start=monotonic()
for i in sorted(set(i for i,j in rows)):
    T=red_templates(i)
    print("red ID",i,"complete red/blue-owner templates up to pencil isomorphism",len(T),
          "blue action sizes",[len(t[-1]) for t in T],flush=True)

sat=set();uns=set();dead=set()
for limit in (800,4000,16000,60000):
    for i,j in rows:
        if monotonic()-start>235:break
        row=i,j
        if row in sat or row in uns:continue
        T=red_templates(i)
        for k,t in enumerate(T):
            key=i,j,k
            if key in dead:continue
            result=solve(t,*Q[j],limit)
            if result is True:
                sat.add(row);break
            if result is False:dead.add(key)
            if monotonic()-start>235:break
        if all((i,j,k) in dead for k in range(len(T))):uns.add(row)
    print("conflict budget",limit,"incidence SAT/UNSAT/undecided",len(sat),len(uns),
          len(rows)-len(sat)-len(uns),"elapsed",round(monotonic()-start,1),flush=True)
    if monotonic()-start>235 or len(sat)+len(uns)==len(rows):break
print("whole-profile exclusions",sorted(uns),"unresolved",sorted(set(rows)-sat-uns))
```
