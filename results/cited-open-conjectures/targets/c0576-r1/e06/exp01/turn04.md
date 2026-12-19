```python
# Exact integer branching below the unrestricted MILP roots. First dispose of
# the single-positive-line faces, including every possible off-pencil support.
# No solver status, rounded LP decision, or previous-run file is used.
from itertools import combinations, permutations, product
from math import comb
from collections import Counter
import time
start=time.monotonic()
E=255
pts=[1<<i for i in range(8)]
ls=[sum(t) for t in combinations(pts,2)]
ps=[pts[i]|pts[i+4] for i in range(4)]
X=ps[0]|ps[2]
sub=lambda a,b:a&b==a
nm=lambda a:''.join(str(i+1) for i in range(8) if a>>i&1)
quad=[a|b for a,b in combinations(ps,2) if a|b!=X]
hs=sorted(quad+[sum(x) for x in combinations(pts,3) if not any(sub(sum(x),q) for q in quad)])
n=len(hs)
G=[]
for pi in permutations(range(4)):
    if {pi[0],pi[2]}!={0,2}:continue
    for flip in product(range(2),repeat=4):
        img=[1<<(pi[i%4]+4*(i//4^flip[i%4])) for i in range(8)]
        G.append([sum(img[i] for i in range(8) if s>>i&1) for s in range(256)])
def reps(S,g):
    S=set(S)
    while S:
        s=min(S)
        yield s
        S-={a[s] for a in g}
def profiles(v,p,m,must6):
    # Baseline V,P already includes the marked line and its entire pencil.
    def rec(t,v,p,slots,counts):
        if t==2:
            if p<=-1:yield tuple(counts)
            return
        if p>=0 and v*comb(t,3)<(p+1)*t**3:return
        for k in range(int(must6 and t==6),1+min(slots,v//t**3)):
            yield from rec(t-1,v-k*t**3,p-k*comb(t,3),slots-k,counts+[k])
    return list(rec(6,v-1,p,m,[]))
def packrows(B,u):
    # Each row is sum_{i in I} c_i <= K. Use all disjoint packings on
    # [empty,E] and [p,E], and all exact pencil budgets [line,E].
    rows={}
    def add(I,k):
        I=tuple(sorted(I))
        if I and (I not in rows or rows[I]>k):rows[I]=k
    for l in ls:
        I=[i for i,h in enumerate(hs) if sub(l,h)]
        add(I,12+((len(I)-1)*u if l==B else 0))
    for p in [0]+pts:
        allowed=[(i,h&~p,u if p and p&B and sub(B,h) else 0)
                 for i,h in enumerate(hs) if sub(p,h)]
        def gen(at,mask,I,offset):
            for j in range(at,len(allowed)):
                i,S,d=allowed[j]
                if mask&S:continue
                J=I+[i]
                add(J,12-(u if p&B else 0)+offset+d)
                if p==0 and not (mask|S)&B:add(J,12-u)
                gen(j+1,mask|S,J,offset+d)
        gen(0,0,[],0)
    return rows
def search(B,u,deadline):
    pen=[i for i,h in enumerate(hs) if sub(B,h)]
    off=[i for i in range(n) if i not in pen]
    sta=[a for a in G if a[B]==B]
    allrows=packrows(B,u)
    stats=Counter(); alive=[]
    for mask in range(1<<len(pen)) if u==5 else [0]:
        high={hs[pen[j]] for j in range(len(pen)) if mask>>j&1}
        if tuple(sorted(high))!=min(tuple(sorted(g[s] for s in high)) for g in sta):continue
        cfix={i:(6 if hs[i] in high else u) for i in pen}
        delta=12+(len(pen)-1)*u-sum(cfix.values())
        if delta<0:continue
        V=1728-sum(t**3 for t in cfix.values())+(len(pen)-1)*u**3-3*delta*u*u
        P=165-sum(comb(t,3) for t in cfix.values())+(1-delta)*comb(u,2)+(len(pen)-1)*comb(u,3)
        prof=profiles(V,P,len(off),6 not in cfix.values())
        stats['pencil_orbits']+=1;stats['profiles']+=len(prof)
        if not prof:continue
        reduced={}
        for I,k in allrows.items():
            J=tuple(i for i in I if i not in cfix)
            k-=sum(cfix.get(i,0) for i in I)
            if k<6*len(J):reduced[J]=min(k,reduced.get(J,k))
        if any(k<0 for k in reduced.values()):continue
        groups=list(reduced); slack=[reduced[J] for J in groups]
        hit={i:[j for j,J in enumerate(groups) if i in J] for i in off}
        gr=[g for g in sta if {g[s] for s in high}==high]
        def dfs(level,ct,ix,left,selected):
            stats['nodes']+=1
            if stats['nodes']%8192==0 and time.monotonic()>deadline:raise TimeoutError
            if level==4:
                stats['packing_survivors']+=1
                if len(alive)<3:alive.append((sorted((nm(hs[i]),v) for i,v in cfix.items()),
                                              [(nm(hs[i]),t) for i,t in selected]))
                return
            t=6-level
            if left==0:
                dfs(level+1,ct,0,ct[level+1] if level<3 else 0,selected)
                return
            used={i for i,_ in selected}
            candidates=[i for i in off[ix:] if i not in used and all(slack[j]>=t for j in hit[i])]
            if len(candidates)<left:return
            if not selected:
                orbits=set(reps([hs[i] for i in candidates],gr))
                # Assign the orbit representative as first plane without
                # requiring it to be the smallest of the whole same-height
                # set. The globally smallest in its own set can always be
                # mapped to a representative no larger than any image in that set
                # by using the globally smallest plane in the union of its orbits.
                candidates=[i for i in candidates if hs[i] in orbits]
            for i in candidates:
                for j in hit[i]:slack[j]-=t
                dfs(level,ct,off.index(i)+1,left-1,selected+[(i,t)])
                for j in hit[i]:slack[j]+=t
        for ct in prof:dfs(0,ct,0,ct[0],[])
    return dict(stats),alive
for u in (6,5):
    for B in reps(ls,G):
        if time.monotonic()-start>262:break
        try:
            s,a=search(B,u,min(start+270,time.monotonic()+22))
            print(nm(B),u,s,"examples surviving necessary cuts",a[:1],flush=True)
        except TimeoutError:
            print(nm(B),u,"incomplete; not an exclusion",flush=True)
```
