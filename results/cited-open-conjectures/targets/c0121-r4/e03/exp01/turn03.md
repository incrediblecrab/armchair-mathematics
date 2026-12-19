```python
from itertools import combinations, product
from functools import cache
from collections import Counter, defaultdict
from fractions import Fraction
from math import prod
import sympy as sp

T=((0,3),(3,6),(6,9),(0,9),(0,6),(0,2),(3,5),(6,8),(9,11),(9,12))
def edge(a,b): return min(a,b),max(a,b)
ix={e:i for i,e in enumerate(T)}
E=set(T)|{edge(i,(i+1)%13) for i in range(13)}
n=10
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
@cache
def pm(m): return sum(w for i,w in enumerate(W) if m>>i&1)
def cross(a,b,u,v): return a<u<b<v or u<a<v<b
V=tuple(mv(BI,unit(j)) for j in range(n))
st=tuple(map(pack,V))
tri=((0,1,4),(2,3,4))
tm=tuple(sum(1<<i for i in t) for t in tri)
pairs=tuple(sum(1<<i for i in p) for t in tri for p in combinations(t,2))
eligible=[j for j in range(n) if all(any(V[j][i] for i in t) for t in tri)]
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
def mul(P,F):
    Q=defaultdict(int)
    for x,c in P.items():
        for y in F: Q[x+y]+=c
    return Q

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
        G[a^b][a&b].add(pm(a)-pm(b))
    res={}
    for m,tab in G.items():
        rem={i for i in range(n) if m>>i&1}
        runs=[]
        while rem:
            todo=[rem.pop()]
            comp=[]
            while todo:
                i=todo.pop(); comp.append(i)
                ns={j for j in rem if BB[i][j]}
                todo.extend(ns); rem-=ns
            runs.append(sum(1<<i for i in comp))
        D=sums(({pm(r),-pm(r)} for r in runs))
        assert all(v==D for v in tab.values())
        pr=[r&t for t in tm for r in runs if r&t]
        assert all(p.bit_count()<=2 for p in pr)
        if any(p.bit_count()==1 for p in pr): continue
        key=m
        for p in pr: key^=1<<(10+pairs.index(p))
        res[m]=(key,D,tuple(sorted(tab)),tuple(runs))
    return o,tuple(sorted(bits)),res

# A projected run is a singleton or an unordered pair of triangle arms.
# For even arm degrees, zero signing fails exactly when there are no
# singletons and all three pair multiplicities are odd. Verify the
# criterion independently on every projected multiset up to six runs.
for size in range(7):
    from itertools import combinations_with_replacement
    for pp in combinations_with_replacement((1,2,4,3,5,6),size):
        parity=0
        for p in pp: parity^=p
        if parity: continue
        odd_triangle=all(pp.count(p)%2 for p in (3,5,6)) and all(p in (3,5,6) for p in pp)
        actual=(0 not in sums(({pm(p),-pm(p)} for p in pp)))
        assert actual==odd_triangle
# Seven through twelve runs can also arise if factors disagree on
# separated singletons. Include those cases in the same exact check.
for size in range(7,13):
    for pp in combinations_with_replacement((1,2,4,3,5,6),size):
        parity=0
        for p in pp: parity^=p
        if parity: continue
        odd_triangle=all(pp.count(p)%2 for p in (3,5,6)) and all(p in (3,5,6) for p in pp)
        # Exact zero signing by choosing the number of plus signs of each type.
        cc=Counter(pp)
        ok=False
        for a,b,c in product(range(cc[3]+1),range(cc[5]+1),range(cc[6]+1)):
            target=((cc[1]+cc[3]+cc[5])//2-a-b,
                    (cc[2]+cc[3]+cc[6])//2-a-c,
                    (cc[4]+cc[5]+cc[6])//2-b-c)
            if all(0<=v<=cc[s] for v,s in zip(target,(1,2,4))):
                ok=True; break
        assert (not ok)==odd_triangle

wanted=63<<10
def analyze(arcs):
    F=[fac(e) for e in arcs]; gs=[f[2] for f in F]; k=len(F)
    def cost(L):
        a,b=(prod(len(gs[i]) for i in I) for I in (L,set(range(k))-set(L)))
        return max(a,b),a
    L=min((I for l in range(1,k) for I in combinations(range(k),l)),key=cost)
    R=tuple(sorted(set(range(k))-set(L)))
    def halves(I):
        for mm in product(*(gs[i] for i in I)):
            p=0
            for i,m in zip(I,mm): p^=gs[i][m][0]
            yield p,mm
    @cache
    def diff(I,mm): return sums(gs[i][m][1] for i,m in zip(I,mm))
    @cache
    def common(I,mm): return sums(tuple(pm(c) for c in gs[i][m][2]) for i,m in zip(I,mm))
    left=defaultdict(list)
    for p,l in halves(L): left[p].append(l)
    C={}
    stats=Counter(products=1)
    hits=Counter()
    for p,r in halves(R):
        for l in left.get(p^wanted,()):
            stats['dual_even_mask_tuples']+=1
            dr,dl=diff(R,r),diff(L,l)
            assert dl.isdisjoint(dr)
            small,big=(dl,dr) if len(dl)<=len(dr) else (dr,dl)
            js=[j for j in eligible if any(2*st[j]-u in big for u in small)]
            if not js: continue
            mm=tuple(dict(zip(L+R,l+r))[i] for i in range(k))
            h0=sum(map(pm,mm))//2
            mid={h0+x+y for x in common(L,l) for y in common(R,r)}
            for j in js:
                hits[j+1]+=1
                for h in mid: C.setdefault((j,h),mm)
    diff.cache_clear(); common.cache_clear()
    if not C: return stats,hits,None
    stats['products_with_hits']=1
    o=tuple(map(sum,zip(*(f[0] for f in F))))
    P={0:1}
    for f in sorted(F,key=lambda f:len(f[1])): P=mul(P,tuple(pm(a) for a in f[1]))
    assert sum(P.values())==prod(len(f[1]) for f in F)
    best=None
    for (j,h),mm in C.items():
        A,b,c=P[h-st[j]],P.get(h,0),P[h+st[j]]
        assert A and c
        stats['distinct_target_triples']+=1
        stats['strictly_positive_determinants']+=int(b*b>A*c)
        item=(Fraction(b*b,A*c),arcs,j+1,mv(BB,tuple(x+y for x,y in zip(o,unpack(h)))),
              (A,b,c),unpack(h),mm)
        if best is None or item<best: best=item
        if b*b<A*c: print("NEGATIVE",item,flush=True)
    return stats,hits,best
def verify(item):
    ratio,arcs,j,alpha,triple,H,mm=item
    F=[fac(e) for e in arcs]; h=pack(H); j-=1
    Q={0:1}
    for e in arcs:
        P=lp(*e,True)
        assert set(P.values())=={1}
        Q=mul(Q,tuple(map(pack,P)))
    assert tuple(Q.get(pack(alpha)+d*W[j],0) for d in (-1,0,1))==triple
    cc=next(c for c in product(*(f[2][m][2] for f,m in zip(F,mm)))
            if 2*sum(map(pm,c))+sum(map(pm,mm))==2*h)
    runs=tuple(f[2][m][3] for f,m in zip(F,mm))
    D={0:1}
    for f,m,c in zip(F,mm,cc):
        terms=[pm(a)-pm(b) for a,b in product(f[1],repeat=2) if a^b==m and a&b==c]
        D=mul(D,terms)
    assert all(0 not in sums(({pm(r&t),-pm(r&t)} for rs in runs for r in rs)) for t in tm)
    assert D.get(0,0)==0 and D[2*st[j]]>0
    print("INDEPENDENT PTOLEMY & CLASS CERTIFICATE",item,"common bits",cc,
          "runs",runs,"class counts at (equal, positive 2e_j)",(D.get(0,0),D[2*st[j]]),flush=True)
for diag in range(2):
    stats,hits=Counter(),Counter()
    best=None
    for v in product((1,2),(4,5),(7,8),(10,11,12)):
        f=tuple(edge(v[i],v[(i+1)%4]) for i in range(4))+(edge(v[diag],v[diag+2]),)
        for e in f:
            a,b,item=analyze(f+(e,))
            stats+=a; hits+=b
            if item is not None and (best is None or item<best): best=item
    print("all sector choices, one doubled, diag",diag,dict(stats),"dual hits by j",dict(sorted(hits.items())),flush=True)
    if best: verify(best)
```
