```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, combinations_with_replacement, product
from math import comb, prod

# Close the first defect not automatically covered by the graphic chart.
# For defect K, each of the three moving bottoms has support in an interval
# of length at most T+K (T is its fixed unary top). Thus for K=3 a
# negative top with positive endpoints MUST be -1; the center bottom is
# -2 for the first two pools and 1 for the last. Do not divide by an edge:
# leave its tiny binomial intact in BOTH copies. For the other pools use
# exact orientation counts conditional on intersection and union.
K=3
def C(n,k): return comb(n,k) if 0<=k<=n else 0
def add(x,y): return tuple(a+b for a,b in zip(x,y))
O=(0,)*5

@cache
def states(typ,neg):
    out=[]
    for s in ((1,) if typ==0 else (0,1)):
        for k in ((0,1) if typ in (0,2) else (0,)):
            j=int(typ in (0,2))
            sh=(-s,k,s,j,0)
            elig=(int(s and typ!=0),j-k,int(not s and typ==3))
            options=[range(1 if i in neg else elig[i]+1) for i in range(3)]
            for bits in product(*options):
                out.append((sh[:2]+tuple(sh[i+2]-bits[i] for i in range(3)),
                            tuple(elig[i] if i in neg else 0 for i in range(3))))
    return out

@cache
def layers(types,neg):
    if not types: return {(O,(0,0,0)):1}
    out=Counter()
    for (x,a),v in layers(types[:-1],neg).items():
        for y,b in states(types[-1],neg):
            out[add(x,y),add(a,b)]+=v
    return out

def topbot(P,i,load):
    A,m,n,B,c,F=P
    a,b,g,d,f=load
    return ((n,A,m+n-g,A+B+F-a,B+c+n-d),
            (g,a-K,i-g,b-(m+n-i)-c,f-(m+n-i)))
@cache
def coarse(P,neg):
    A,m,n,B,c,F=P
    out=Counter()
    for ty in combinations_with_replacement(range(4),K):
        mult=prod(C(sz,ty.count(j)) for j,sz in enumerate((m,B,c,F)))
        if mult:
            for k,v in layers(ty,neg).items(): out[k]+=v*mult
    return out

w,u,v,s,t,e=(tuple(int(i==j) for j in range(6)) for i in range(6))
zero=(0,)*6
J=(s,add(s,e),t)
bases=((zero,u,v),(w,add(e,v),add(e,s),add(add(u,e),s)),
       (*(add(w,x) for x in J),add(add(e,t),v)),
       (zero,e,v,add(e,v),*(add(x,u) for x in J)),
       (v,add(e,v),*J,*(add(x,u) for x in J)),(zero,v,add(u,s),add(u,t)))
for P in ((1,1,3,1,2,4),(1,3,3,1,4,1),(1,3,2,1,1,5),(1,1,1,1,1,5)):
    raw={zero:1}
    for power,base in zip(P,bases):
        for _ in range(power):
            out=Counter()
            for x,mult in raw.items():
                for y in base: out[add(x,y)]+=mult
            raw=out
    cnt=Counter()
    for (l,*load),L in raw.items():
        R=raw.get((l+2,*load),0)
        if not R or load[2]+load[3]!=K+P[2]: continue
        top,bot=topbot(P,l+1,load)
        neg=tuple(j for j in range(3) if top[j+2]<0)
        if not neg: continue
        assert all(top[j+2]==-1 and bot[j+2]==(-2,-2,1)[j] for j in neg)
        got=[0]*3
        for (x,elig),wt in coarse(P,neg).items():
            for o in (-1,0,1):
                got[o+1]+=wt*prod(C(N+ex,b+sx+o*(j>=2))
                                  for j,(N,ex,b,sx) in enumerate(zip(top,(0,0,*elig),bot,x)))
        assert tuple(got)==(L,raw.get((l+1,*load),0),R)
        if got[1]**2<L*R:
            shifts=((-1,-1,0,0,0,0),(-1,0,0,-1,0,-1),(0,0,-1,-1,-1,-2),
                    (0,-1,0,0,-1,-1),(0,0,-1,0,-1,-1),(-1,-1,1,0,0,0))
            I,U,V,S,T,E=(y+sum(p*a[j] for p,a in zip(P,shifts))
                         for j,y in enumerate((l+1,*load)))
            print("FULL REVERSAL",P,(U,I+V,-U-V+T,S,E-S-T,T),got,flush=True)
            raise SystemExit
        cnt[neg]+=1
    print("direct expansion negative K=3 triples",P,dict(cnt),flush=True)

# For |delta|=2h+pi and a positive pool's symmetric difference 2D+pi,
# normalized orientation counts are (D)_h/(D+pi+1)^(rising h).
# Clear the common positive denominator (D+pi+1)(D+pi+2).
@cache
def unary(delta):
    h,pi=divmod(abs(delta),2)
    assert h<=2
    vals=[prod(range(D-h+1,D+1))*prod(range(D+pi+1+h,D+pi+3))
          for D in (0,1,2)]
    a,b,c=vals
    return a,b-a,c-2*b+a

@cache
def profile(types,neg):
    pos=[j for j in range(5) if j-2 not in neg]
    out=defaultdict(lambda:[0,0,0])
    for (x,elig),wt in layers(types,neg).items():
        code=sum((x[j]+3)<<(4*k) for k,j in enumerate(pos))
        for o in (-1,0,1):
            out[code][o+1]+=wt*prod(C(-1+elig[j],(-2,-2,1)[j]+x[j+2]+o) for j in neg)
    return [(code,*tr) for code,tr in out.items() if any(tr)]

@cache
def assignments(common,singles):
    out=Counter()
    for ids in combinations(range(len(singles)),K-len(common)):
        l=tuple(sorted(common+tuple(singles[j] for j in ids)))
        r=tuple(sorted(common+tuple(singles[j] for j in range(len(singles)) if j not in ids)))
        out[l,r]+=1
    return out

for nneg in (3,2,1):
    for neg in combinations(range(3),nneg):
        pos=[j for j in range(5) if j-2 not in neg]
        bits=96
        width=3**len(pos)
        mask=sum(1<<(bits*j+bits-1) for j in range(width))
        bias=sum(7<<(4*j) for j in range(len(pos)))
        @cache
        def kernel(diff,endpoint):
            return prod(sum(c<<(bits*z*3**k) for z,c in enumerate(
                        unary(((diff+bias)>>(4*k)&15)-7-2*endpoint*(j>=2))))
                        for k,j in enumerate(pos))
        stats=Counter()
        first=None
        for nc in range(K+1):
            for common in combinations_with_replacement(range(4),nc):
                for singles in combinations_with_replacement(range(4),2*(K-nc)):
                    union=common+singles
                    # Necessary power bounds: m<=2, B+F<=2, B+c<=2,
                    # respectively. Union counts are lower bounds on powers.
                    if any(v>=K for j,v in enumerate((union.count(0),
                           union.count(1)+union.count(3),union.count(1)+union.count(2))) if j in neg):
                        continue
                    diffs=defaultdict(int)
                    for (left,right),mult in assignments(common,singles).items():
                        for a,L,M,_ in profile(left,neg):
                            if not (L or M): continue
                            for b,_,mm,rr in profile(right,neg):
                                h=a+b
                                if M*mm: diffs[h]+=mult*M*mm*kernel(a-b,0)
                                if L*rr: diffs[h]-=mult*L*rr*kernel(a-b,1)
                    stats["slot patterns"]+=1
                    for h,Pdiff in diffs.items():
                        if not Pdiff: stats["zero polynomials"]+=1
                        elif (mask+Pdiff)&mask==mask: stats["nonnegative Newton"]+=1
                        else:
                            stats["unresolved polynomials"]+=1
                            if first is None:
                                cs=[((Pdiff+mask)>>(bits*j)&((1<<bits)-1))-(1<<(bits-1)) for j in range(width)]
                                ix=next(j for j,v in enumerate(cs) if v<0)
                                val=next(((D,w) for D in product(range(4),repeat=len(pos))
                                          if (w:=sum(v*prod(C(d,(k//3**i)%3) for i,d in enumerate(D))
                                                     for k,v in enumerate(cs)))<0),None)
                                first=(common,singles,tuple((h>>(4*j)&15)-6 for j in range(len(pos))),
                                       ix,cs[ix],val)
        print("negative pool indices",neg,dict(stats),"first fiber obstruction",first,flush=True)
        kernel.cache_clear()
```
