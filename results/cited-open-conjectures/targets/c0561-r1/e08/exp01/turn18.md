```python
from itertools import permutations, product
from collections import Counter
from functools import lru_cache
from fractions import Fraction
from time import monotonic

# Decompose deviations from the full four-layer by Johnson-connected components
# of missing four-sets. Include ALL compatible off-layer members, not just holes.
start=monotonic()
cap=18
pc=int.bit_count
L=[x for x in range(512) if pc(x)==4]
ix={x:i for i,x in enumerate(L)}
bit=[1<<i for i in range(126)]
ranks=[sum(1<<x for x in range(512) if pc(x)==s) for s in range(5)]
roots=sum(ranks)
def bits(m):
    while m:
        u=m&-m;yield u.bit_length()-1;m-=u
def subs(x):
    y=x
    while True:
        yield y
        if not y:break
        y=(y-1)&x
adj=[sum(bit[j] for j,y in enumerate(L) if pc(x&y)>=3) for x in L]
nb=[sum(1<<y for y in L if not x&y) for x in L]
cells=[]
gens=set()
for x in bits(roots):
    for tr in subs(x):
        c=sum(bit[j] for j,y in enumerate(L) if x&y==tr)
        if pc(c)<=cap:
            cells.append((x,tr,c))
            if pc(x)<4 or x!=tr:gens.add(c)
off=[]
for a in range(512):
    if pc(a)==4:continue
    c=sum(bit[j] for j,y in enumerate(L) if a&y in (a,y))
    if pc(c)<=cap:off.append((a,c));gens.add(c)
gens=sorted(gens)
print("generator sizes",sorted(Counter(map(pc,gens)).items()),"off-layer ranks",
      sorted(Counter(pc(a) for a,c in off).items()),flush=True)

@lru_cache(maxsize=90000)
def canon(H):
    sets=[L[i] for i in bits(H)]
    col=[0]*9
    while True:
        desc=[[] for _ in col]
        for x in sets:
            vs=list(bits(x));sig=tuple(sorted(col[i] for i in vs))
            for i in vs:desc[i].append(sig)
        ss=[(v,tuple(sorted(d))) for v,d in zip(col,desc)]
        pal={v:j for j,v in enumerate(sorted(set(ss)))}
        c=[pal[v] for v in ss]
        if len(set(c))==len(set(col)):break
        col=c
    opts=[]
    for h in sorted(set(c)):
        group=[j for j in range(9) if c[j]==h];tw=[]
        for v in group:
            for g in tw:
                flip=(1<<v)|(1<<g[0])
                if all(pc(x&flip)!=1 or H&bit[ix[x^flip]] for x in sets):
                    g.append(v);break
            else:tw.append([v])
        if len(tw)==1:opts.append([tuple(group)])
        else:opts.append([p for p in permutations(group)
                          if all(p.index(a)<p.index(b) for g in tw for a,b in zip(g,g[1:]))])
    ans=None
    for parts in product(*opts):
        p=sum(parts,());f=[0]*9
        for j,i in enumerate(p):f[i]=1<<j
        z=sum(bit[ix[sum(f[i] for i in bits(x))]] for x in sets)
        if ans is None or z<ans:ans=z
    return ans

best=[None,None];tot=0
def check(H):
    global tot
    m=pc(H);holes=[L[j] for j in bits(H)]
    A=[a for a,c in off if c&~H==0]
    inc=[sum(1<<j for j,b in enumerate(A) if a&b not in (a,b)) for a in A]
    missing={};tc={};bc={}
    for x,tr,c in cells:
        if c&~H:continue
        k=sum(1<<j for j,a in enumerate(A) if a&x==tr)
        missing[k]=missing.get(k,0)|(1<<x)
    for y in holes:
        k=sum(1<<j for j,a in enumerate(A) if a&y==y)
        tc[k]=tc.get(k,0)|nb[ix[y]]
        co=511^y
        k=sum(1<<j for j,a in enumerate(A) if a&y==a or a&co==co)
        bc[k]=bc.get(k,0)|(1<<y)
    def families(P,S):
        yield S
        while P:
            v=P&-P;P-=v
            yield from families(P&inc[v.bit_length()-1],S|v)
    n=0
    for S in families((1<<len(A))-1,0):
        sh=roots
        for k,r in missing.items():
            if not S&k:sh &= ~r
        h=tuple(pc(sh&r) for r in ranks)
        size=126-m+pc(S)
        D=sum(x*w for x,w in zip(h,(252,224,189,144,84)))-252*size
        assert D>=0
        ts=bs=0
        for k,r in tc.items():
            if not S&k:ts|=r
        for k,r in bc.items():
            if not S&k:bs|=r
        b,t=pc(bs&sh),pc(ts&sh)
        for i,z in enumerate((b,t)):
            if z and (best[i] is None or D*best[i][0].denominator<z*best[i][0].numerator):
                best[i]=(Fraction(D,z),holes,[A[j] for j in bits(S)],size,h,D,b,t)
        n+=1
    tot+=n

# Every off-layer member forces its entire connected set of comparable
# four-sets to be holes. For each missing trace retain its (connected) cell,
# except that an absent full trace on a four-set need not be retained.
# Restoring q other holes creates at most q new shattered roots, all at rank 4;
# it destroys at most q b-marks or 5q t-marks.
#
# For disjoint Johnson components, a trace cell completely missing from the
# four-layer belongs to a single component. Every off-layer member realizing
# that trace is comparable to a four-set in that very cell. Thus components
# cannot restore one another's missing traces, and D is superadditive over
# components. A b-mark belongs to the component of X itself; a t-mark can
# be assigned to the component of any uncovered disjoint Y.
levels=[set() for _ in range(cap+1)]
for c in gens:levels[pc(c)].add(canon(c))
check(1)
for m in range(1,cap+1):
    for H in levels[m]:check(H)
    if levels[m]:
        print("holes",m,"connected core orbits",len(levels[m]),"families examined",tot,
              "running minima D/b,D/t",[str(v[0]) if v else None for v in best],
              "seconds",round(monotonic()-start,1),flush=True)
    if m==cap or monotonic()-start>235:
        print("exhaustive through component size",m,"extremizers: ratio, holes, extras, size,h,D,b,t",
              best,flush=True)
        break
    for H in levels[m]:
        touch=0
        for j in bits(H):touch|=adj[j]
        for z in {H|c for c in gens if c&touch and c&~H and pc(H|c)<=cap}:
            levels[pc(z)].add(canon(z))
```
