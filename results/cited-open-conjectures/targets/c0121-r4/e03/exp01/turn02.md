```python
from itertools import combinations, product
from functools import cache
from collections import Counter, defaultdict
from fractions import Fraction
from math import prod
import sympy as sp

T=((0,3),(3,6),(6,9),(0,9),(0,6),(0,2),(3,5),(6,8),(9,11),(9,12))
n=len(T)
ix={e:i for i,e in enumerate(T)}
def edge(a,b): return min(a,b),max(a,b)
E=set(T)|{edge(i,(i+1)%13) for i in range(13)}
B=sp.zeros(n)
for a,b,c in combinations(range(13),3):
    es=((a,b),(b,c),(a,c))
    if set(es)<=E:
        for s,t in zip(es,es[1:]+es[:1]):
            if s in ix and t in ix:
                B[ix[s],ix[t]]+=1
                B[ix[t],ix[s]]-=1
assert B.det()==1
def rows(M): return tuple(tuple(map(int,M.row(i))) for i in range(n))
BB,BI=rows(B),rows(B.inv())
def mv(M,x): return tuple(sum(a*b for a,b in zip(r,x)) for r in M)
def unit(j): return tuple(int(i==j) for i in range(n))
W=tuple(64**i for i in range(n))
def pack(x): return sum(a*w for a,w in zip(x,W))
def unpack(h): return tuple((h//w)%64 for w in W)
def maskpack(m): return sum(w for i,w in enumerate(W) if m>>i&1)
V=tuple(mv(BI,unit(j)) for j in range(n))
step=tuple(map(pack,V))
tri=((0,1,4),(2,3,4))
def cross(a,b,u,v): return a<u<b<v or u<a<v<b
@cache
def lp(a,b,rev=False):
    if (a,b) in E: return {unit(ix.get((a,b),-1)):1}
    t=next(t for t in (reversed(T) if rev else T) if cross(a,b,*t))
    u,v=t
    P=Counter()
    for c,d in ((u,v),(v,u)):
        for x,m in lp(*edge(a,c),rev).items():
            for y,l in lp(*edge(b,d),rev).items():
                P[tuple(i+j-(k==ix[t]) for k,(i,j) in enumerate(zip(x,y)))]+=m*l
    return dict(P)
def sums(sets):
    z={0}
    for s in sets: z={x+y for x in z for y in s}
    return z
@cache
def fac(e):
    P=lp(*e)
    assert set(P.values())=={1}
    z=[mv(BI,x) for x in P]
    o=tuple(map(min,zip(*z)))
    bits=[]
    for x in z:
        a=tuple(i-j for i,j in zip(x,o))
        assert set(a)<={0,1}
        bits.append(sum(b<<i for i,b in enumerate(a)))
    G=defaultdict(lambda:defaultdict(set))
    for a,b in product(bits,repeat=2):
        G[a^b][a&b].add(maskpack(a)-maskpack(b))
    res={}
    for m,tab in G.items():
        rem={i for i in range(n) if m>>i&1}
        runs=[]
        while rem:
            todo=[rem.pop()]
            comp=[]
            while todo:
                i=todo.pop()
                comp.append(i)
                nei={j for j in rem if BB[i][j]}
                todo.extend(nei)
                rem-=nei
            runs.append(sum(1<<j for j in comp))
        D=sums(({maskpack(r),-maskpack(r)} for r in runs))
        assert all(v==D for v in tab.values())
        res[m]=(D,tuple(maskpack(c) for c in tab),tuple(runs))
    return o,tuple(map(maskpack,bits)),res
def multiply(P,terms):
    Q=defaultdict(int)
    for x,c in P.items():
        for y in terms: Q[x+y]+=c
    return Q
@cache
def projection_fails(runs,inds):
    m=sum(1<<i for i in inds)
    return 0 not in sums(({maskpack(r&m),-maskpack(r&m)} for r in runs))
def analyze(arcs):
    F=[fac(e) for e in arcs]
    k=len(arcs)
    gs=[f[2] for f in F]
    def cost(L):
        a,b=(prod(len(gs[i]) for i in I) for I in (L,set(range(k))-set(L)))
        return max(a,b),a
    L=min((I for l in range(1,k) for I in combinations(range(k),l)),key=cost)
    R=tuple(sorted(set(range(k))-set(L)))
    def halves(I):
        for mm in product(*(gs[i] for i in I)):
            p=0
            for m in mm: p^=m
            yield p,mm
    def diff(I,mm): return sums(gs[i][m][0] for i,m in zip(I,mm))
    @cache
    def common(I,mm): return sums(gs[i][m][1] for i,m in zip(I,mm))
    left=defaultdict(list)
    for p,l in halves(L): left[p].append((l,diff(L,l)))
    C=[set() for _ in range(n)]
    a=Counter(products=1)
    branch=Counter()
    hits=Counter()
    for p,r in halves(R):
        if p not in left: continue
        dr=diff(R,r)
        for l,dl in left[p]:
            a['even']+=1
            if not dl.isdisjoint(dr): continue
            a['no_zero']+=1
            small,big=(dl,dr) if len(dl)<=len(dr) else (dr,dl)
            js=[j for j,s in enumerate(step) if any(2*s-u in big for u in small)]
            if not js: continue
            a['mask_tuples_hit']+=1
            runs=tuple(sorted(q for i,m in zip(L+R,l+r) for q in gs[i][m][2]))
            fails=tuple(projection_fails(runs,tr) for tr in tri)
            h0=sum(map(maskpack,l+r))//2
            mid={h0+x+y for x in common(L,l) for y in common(R,r)}
            for j in js:
                C[j].update(mid)
                hits[j+1]+=1
                branch[fails]+=1
    common.cache_clear()
    a['products_with_hits']=int(any(C))
    P={0:1}
    for f in sorted(F,key=lambda f:len(f[1])): P=multiply(P,f[1])
    assert sum(P.values())==prod(len(f[1]) for f in F)
    o=tuple(map(sum,zip(*(f[0] for f in F))))
    def alpha(h): return mv(BB,tuple(x+y for x,y in zip(o,unpack(h))))
    def verify(j,h,t):
        x=alpha(h)
        Q={0:1}
        for e in arcs:
            q=lp(*e,True)
            assert all(v==1 for v in q.values())
            Q=multiply(Q,tuple(map(pack,q)))
        assert tuple(Q.get(pack(x)+d*W[j],0) for d in (-1,0,1))==t
        print("VERIFIED REVERSAL",arcs,"j",j+1,"alpha",x,t,flush=True)
    best=[None,None]
    def record(idx,j,h,A,b,c):
        if best[idx] is None or b*b*best[idx][0].denominator<=A*c*best[idx][0].numerator:
            item=(Fraction(b*b,A*c),arcs,j+1,alpha(h),(A,b,c))
            if best[idx] is None or item<best[idx]: best[idx]=item
    for j,s in enumerate(step):
        for h in C[j]:
            A,b,c=P[h-s],P.get(h,0),P[h+s]
            assert A and c
            a['target_triples']+=1
            a['target_equal']+=b*b==A*c
            record(0,j,h,A,b,c)
        for h,A in P.items():
            b=P.get(h+s,0)
            c=P.get(h+2*s,0)
            if c:
                a['all_triples']+=1
                if b*b<A*c:
                    if not a['negative']: verify(j,h+s,(A,b,c))
                    a['negative']+=1
                record(1,j,h+s,A,b,c)
            if not b and any(h+d*s in P for d in range(2,k+1)):
                a['gap_starts']+=1
    return a,branch,hits,best
def batch(name,cases):
    stats,br,hit=Counter(),Counter(),Counter()
    mins=[None,None]
    for arcs in cases:
        a,b,h,m=analyze(arcs)
        stats+=a; br+=b; hit+=h
        for i in range(2):
            if m[i] is not None and (mins[i] is None or m[i]<mins[i]): mins[i]=m[i]
    print(name,dict(stats),"obstructed masks by j",dict(sorted(hit.items())),
          "obstructed masks by (left,right) individually unbalanceable",dict(br),
          "min target, min overall",mins,flush=True)
def factors(v,d):
    return tuple(edge(v[i],v[(i+1)%4]) for i in range(4))+(edge(v[d],v[d+2]),)
for d in range(2):
    vs=product((1,2),(4,5),(7,8),(10,11,12))
    batch(("degree5",d),[factors(v,d) for v in vs])
    f=factors((1,4,7,10),d)
    batch(("degree6 original quad, one doubled",d),[f+(e,) for e in f])
```
