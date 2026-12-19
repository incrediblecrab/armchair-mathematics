```python
from itertools import combinations, product
from functools import cache
from collections import Counter, defaultdict
from fractions import Fraction
from math import comb, prod
import sympy as sp

T=((0,3),(3,6),(6,9),(0,9),(0,6),(0,2),(3,5),(6,8),(9,11),(9,12))
n=10
def edge(a,b): return min(a,b),max(a,b)
ix={e:i for i,e in enumerate(T)}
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
def mv(M,x): return tuple(sum(a*b for a,b in zip(row,x)) for row in M)
def unit(j): return tuple(int(i==j) for i in range(n))
W=tuple(64**i for i in range(n))
def pack(x): return sum(a*w for a,w in zip(x,W))
def unpack(h): return tuple(h//w%64 for w in W)
@cache
def pm(m): return sum(w for i,w in enumerate(W) if m>>i&1)
guard=32*sum(W)
V=tuple(mv(BI,unit(j)) for j in range(n))
step=tuple(map(pack,V))
tri=((0,1,4),(2,3,4))
tm=tuple(sum(1<<i for i in t) for t in tri)
pairs=tuple(sum(1<<i for i in p) for t in tri for p in combinations(t,2))
eligible=[j for j in range(n) if all(any(V[j][i] for i in t) for t in tri)]
def cross(a,b,u,v): return a<u<b<v or u<a<v<b
@cache
def lp(a,b,rev=False):
    if (a,b) in E: return {unit(ix.get((a,b),-1)):1}
    t=next(t for t in (reversed(T) if rev else T) if cross(a,b,*t))
    P=Counter()
    for c,d in (t,t[::-1]):
        for x,m in lp(*edge(a,c),rev).items():
            for y,l in lp(*edge(b,d),rev).items():
                P[tuple(i+j-(k==ix[t]) for k,(i,j) in enumerate(zip(x,y)))]+=m*l
    return dict(P)
def sums(sets):
    z={0}
    for s in sets: z={a+b for a in z for b in s}
    return z
def mul(P,F):
    Q=defaultdict(int)
    for x,c in P.items():
        for y in F: Q[x+y]+=c
    return Q
@cache
def fac(e):
    P=lp(*e)
    assert set(P.values())=={1} and P==lp(*e,True)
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
        if any(p.bit_count()!=2 for p in pr): continue
        key=m
        for p in pr: key^=1<<(10+pairs.index(p))
        res[m]=(key,D,tuple(map(pm,tab)))
    return o,tuple(sorted(bits)),res
def centers(F):
    k=len(F)
    gs=[f[2] for f in F]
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
    def aggregate(I,mm,t): return sums(gs[i][m][t] for i,m in zip(I,mm))
    left=defaultdict(list)
    for p,l in halves(L): left[p].append(l)
    out=set()
    for p,r in halves(R):
        for l in left.get(p^(63<<10),()):
            dl,dr=aggregate(L,l,1),aggregate(R,r,1)
            assert dl.isdisjoint(dr)
            if len(dr)<len(dl): dl,dr=dr,dl
            js=[j for j in eligible if any(2*step[j]-x in dr for x in dl)]
            if js:
                h0=sum(map(pm,l+r))//2
                out.update((j,h0+x+y) for j in js for x in aggregate(L,l,2) for y in aggregate(R,r,2))
    aggregate.cache_clear()
    return sorted(out)

@cache
def binrow(m,d): return tuple(comb(m,k) for k in range(d+1))
def ev(a,m): return sum(x*y for x,y in zip(a,binrow(m,len(a)-1)))
def newton(v):
    r=[]
    while v:
        r.append(v[0]); v=[y-x for x,y in zip(v,v[1:])]
    while len(r)>1 and r[-1]==0: r.pop()
    return r
def update(dic,k,v):
    if k not in dic or v<dic[k]: dic[k]=v
def alpha(o,h): return mv(BB,tuple(a+b for a,b in zip(o,unpack(h))))

# Hold one of the dual-obstruction classes fixed in six labeled factors.
# Append m copies of a compatible factor, agreeing at the same chosen
# bit string on both sides. Compute FULL coefficients for every m >= 0.
def rays(arcs,H,stats,mins):
    F=[fac(e) for e in arcs]
    o=tuple(map(sum,zip(*(f[0] for f in F))))
    P={0:1}
    cap=0
    for _,bits,_ in F:
        P=mul(P,tuple(map(pm,bits)))
        cap+=pm(max(bits))  # the all-ones string on the active positions
        assert all(b & ~max(bits)==0 for b in bits)
    assert sum(P.values())==prod(len(f[1]) for f in F)
    assert all(not ((h | (cap-h)) & guard) for h in P)
    for e in sorted(set(arcs)):
        of,bits,_=fac(e)
        for s in bits:
            shifts=tuple(pm(a)-pm(s) for a in bits if a!=s)
            beta=alpha(of,pm(s))
            @cache
            def series(z):
                if (z | (cap-z)) & guard: return ()
                # Coefficient in P R^k, R=sum of all non-agreement
                # terms divided by the agreement term. Every step
                # moves strictly away from s in reflected bit counts.
                out=[P.get(z,0)]
                for d in shifts:
                    g=series(z-d)
                    if len(out)<len(g)+1: out.extend([0]*(len(g)+1-len(out)))
                    for i,c in enumerate(g): out[i+1]+=c
                while out and not out[-1]: out.pop()
                return tuple(out)
            for j,h in H:
                pol=tuple(series(h+d*step[j]) for d in (-1,0,1))
                assert all(a and a[0]>0 for a in pol)
                A,b,C=pol
                deg=max(2*(len(b)-1),len(A)+len(C)-2)
                vals=[tuple(ev(a,m) for a in pol) for m in range(deg+1)]
                ds=newton([y*y-x*z for x,y,z in vals])
                desc=(arcs,j+1,alpha(o,h),e,beta)
                stats['rays']+=1
                stats['max_actual_det_degree']=max(stats['max_actual_det_degree'],len(ds)-1)
                stats['nonnegative_Newton_at_0']+=all(y>=0 for y in ds)
                for m in (0,1,4,16,64,256):
                    x,y,z=(ev(a,m) for a in pol)
                    update(mins,m,(Fraction(y*y,x*z),desc,(x,y,z)))
                db,dx,dz=len(b)-1,len(A)-1,len(C)-1
                if 2*db<dx+dz: update(mins,'limit',(Fraction(0),desc))
                elif 2*db==dx+dz:
                    from math import factorial
                    lim=Fraction(b[-1]**2*factorial(dx)*factorial(dz),
                                 A[-1]*C[-1]*factorial(db)**2)
                    update(mins,'limit',(lim,desc))
                t=0
                while ds[0]>0 and min(ds)<0 and t<512:
                    ds=[x+y for x,y in zip(ds,ds[1:])]+[ds[-1]]
                    t+=1
                if ds[0]<=0:
                    print("NONPOSITIVE",desc,"m",t,"triple",tuple(ev(a,t) for a in pol),flush=True)
                if ds[0]>0 and min(ds)>=0:
                    stats['all_m_strict_proved']+=1
                    stats['max_rebase']=max(stats['max_rebase'],t)
                else:
                    print("UNRESOLVED OR HIT",desc,"coefficient polynomials (binomial basis)",pol,flush=True)
            series.cache_clear()

for diag in range(2):
    stats=Counter()
    mins={}
    for v in product((1,2),(4,5),(7,8),(10,11,12)):
        f=tuple(edge(v[i],v[(i+1)%4]) for i in range(4))+(edge(v[diag],v[diag+2]),)
        for doubled in f:
            arcs=f+(doubled,)
            H=centers([fac(e) for e in arcs])
            if H:
                stats['base_products']+=1
                stats['base_centers']+=len(H)
                rays(arcs,H,stats,mins)
    print("DIAGONAL",diag,dict(stats),flush=True)
    print("min ratios at finite m",{m:r[0] for m,r in mins.items() if isinstance(m,int)},
          "min limiting ratio",mins.get('limit'),flush=True)
    print("m=256 witness",mins.get(256),flush=True)
```
