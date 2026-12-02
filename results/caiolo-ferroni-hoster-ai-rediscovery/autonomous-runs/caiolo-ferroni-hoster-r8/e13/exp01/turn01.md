```python
from collections import Counter, defaultdict
from functools import cache
from math import prod
import sympy as sp

# W = U^perp, where U is an ambient subspace in the represented matroid.
# T has ordered basis (e1, e2+2e3). Encode a coefficient pair (x,y) by 5*x+y.
P = range(25)
dirs = (5, 6, 7, 8, 9, 1)
add = [[5*((a//5+b//5)%5)+(a%5+b%5)%5 for b in P] for a in P]
mul = [[5*((t*(a//5))%5)+(t*(a%5))%5 for a in P] for t in range(5)]
dot = [[((a//5)*(b//5)+(a%5)*(b%5))%5 for b in P] for a in P]
sub = [[add[a][mul[4][b]] for b in P] for a in P]
normdir = {mul[t][v]:(i,t) for i,v in enumerate(dirs) for t in range(1,5)}
kill = [sum(1<<i for i,v in enumerate(dirs) if not dot[g][v]) for g in P]
masks = (0,1,2,4,8,16,32,63)
dim = {m:(2 if m==63 else int(bool(m))) for m in masks}
contained = {m:[v for i,v in enumerate(dirs) if m>>i&1] for m in masks}
qnum = [(5**i-1)//4 for i in range(16)]
top_profile = tuple((v//5)**2 % 5 for v in dirs)

def disc(a):
    assert a%5
    return 1 if a%5 in (1,4) else 2

def times(a,b):
    return 1 if a==b else 2

@cache
def norms(n,d):
    assert n>=0 and (n or d==1)
    if n==0:
        return (1,0,0,0,0)
    old=norms(n-1,1)
    return tuple(sum(old[(s-d*t*t)%5] for t in range(5)) for s in range(5))

# Profile entry at a projective direction a of T:
# -1 if <a,->|W does not annihilate rad W, 5 if identically zero,
# otherwise the norm of its representing vector u_a in W/rad W.
def scaled(v,t):
    return v if v in (-1,5) else v*t*t%5

@cache
def geom(p):
    z=[5]+[scaled(p[i],t) for i,t in (normdir[a] for a in range(1,25))]
    D=[a for a in P if z[a]!=-1]
    K=[a for a in D if z[a]==5]
    def reps(items,subspace):
        return [a for a in items if a==min(add[a][h] for h in subspace)]
    S=reps(D,K)
    bs=reps(P,D)
    gs={}
    for g in P:
        if all(dot[g][h]==0 for h in K):
            gs.setdefault(tuple(dot[g][a] for a in S),g)
    inside=defaultdict(list)
    for h in S:
        sig=tuple((3*(z[add[a][h]]-z[a]-z[h]))%5 for a in S)
        inside[gs[sig],z[h]%5].append(h)
    decomps={}
    for b in bs:
        row=[]
        for v in dirs:
            opts=[(sub[v][mul[t][b]],t) for t in (range(5) if b else (0,))
                  if z[sub[v][mul[t][b]]]!=-1]
            row.append(opts[0] if opts else None)
        decomps[b]=row
    return z,D,K,S,bs,gs,inside,decomps

@cache
def canonical(p,c):
    opts=[]
    for t in range(1,5):
        ix=[(t*i)%5 for i in range(5)]+[5]
        pp=tuple(p[i] for i in ix[:5])+(scaled(p[5],t),)
        cc=sum(((c>>j)&1)<<i for i,j in enumerate(ix))
        opts.append((pp,cc))
    return min(opts)

@cache
def known_cuts(n,d,p):
    z,D,K,S,bs,gs,inside,decomps=geom(p)
    out=Counter()
    N=norms(n,d)
    for sig,g in gs.items():
        shifts=[(z[a]+2*v)%5 for a,v in zip(S,sig)]
        for s in range(5):
            # Character orthogonality, after translating w by each u in S.
            numerator=(1-len(S))*5**n+5*sum(N[(s+j)%5] for j in shifts)
            num,rem=divmod(numerator,5*len(S))
            assert rem==0
            hs=inside.get((g,s),())
            assert num>=len(hs)
            cases=[(h,1) for h in hs]
            if num>len(hs):
                cases.append((None,num-len(hs)))
            for h,count in cases:
                for b in bs:
                    # f = <b,-> + <w,->, where w in W/rad W.
                    if b:
                        nn,dd=n,d
                        tags=[]
                        for at in decomps[b]:
                            if at is None:
                                tags.append(-1)
                                continue
                            a,t=at
                            zero=(z[a]==5 and not t) if h is None else z[sub[a][mul[t][h]]]==5
                            tags.append(5 if zero else (z[a]-2*t*dot[g][a]+t*t*s)%5)
                    else:
                        if h==0:
                            continue  # zero functional, not a cut
                        nn=n-(1 if s else 2)
                        dd=times(d,disc(s)) if s else d
                        line={a for a in D if any(z[sub[a][mul[t][h]]]==5 for t in range(5))} if h is not None else set(K)
                        tags=[]
                        for v in dirs:
                            if z[v]==-1 or (not s and dot[g][v]):
                                tags.append(-1)
                            elif v in line:
                                tags.append(5)
                            else:
                                tags.append((z[v]-(pow(s,-1,5)*dot[g][v]**2 if s else 0))%5)
                    # f(c)=b_1*c_1+<w,u_c> for c in C=W intersect T.
                    mask=kill[add[5*(b//5)][g]]
                    out[nn,dd,tuple(tags),mask]+=count
    return tuple(out.items())

def hyperplanes(k,state):
    n,d,p,c=state
    # All f, less those whose radical restriction is represented by T.
    # An unrepresented radical restriction leaves the old profile unchanged.
    total=Counter({c:5**(k-dim[c])-1})
    for cc in masks:
        if dim[cc]+1==dim[c] and cc&c==cc:
            total[cc]+=4*5**(k-dim[c])
    out=Counter()
    for (nn,dd,pp,mask),v in known_cuts(n,d,p):
        cc=c&mask
        total[cc]-=v
        out[nn,dd,*canonical(pp,cc)]+=v
    for cc,v in total.items():
        assert v>=0
        if v:
            out[n,d,*canonical(p,cc)]+=v
    assert sum(out.values())==5**k-1 and all(v%4==0 for v in out.values())
    return [(s,v//4) for s,v in out.items() if v]

@cache
def extra(p,bmask):
    z,D,*_=geom(p)
    pure=sum(1<<i for i,v in enumerate(dirs) if z[v]!=-1)&bmask
    def q(v):
        return ((v//5)**2-z[v])%5
    if not pure:
        h,e=0,1
    elif pure!=63:
        val=q(contained[pure][0])
        h,e=(1,disc(val)) if val else (0,1)
    else:
        a,b=q(5),q(1)
        off=3*(q(6)-a-b)%5
        det=(a*b-off*off)%5
        if det:
            h,e=2,disc(det)
        elif a or b:
            h,e=1,disc(a or b)
        else:
            assert not off
            h,e=0,1
    return 2*(dim[bmask]-dim[pure])+h,e

names=("mask5","A","B","AB")
def pointcounts(r,k,state):
    n,d,p,c=state
    cnt=[]
    for bm in (0,1,63):  # U, U intersect H, U intersect K
        m=k+dim[bm]-dim[c&bm]  # dim X, X=W+marked subspace
        h,e=extra(p,bm)
        nr=n+h
        rad=m-nr
        nd=r-m-rad
        assert rad>=0 and nd>=0
        vals=norms(nd,times(d,e))
        scale=5**rad
        cnt.append(((scale*vals[0]-1)//4,scale*(vals[2]+vals[3])//4))
    (i,_),(_,nh),(ik,nk)=cnt
    return (i+nh,i+nk,i-ik+nh,i-ik+nk)

def lattice(r):
    # A state is a single orbit even before allowing rescaling of the second
    # mark: Witt extension on W+T uses the profile and C=W intersect T.
    levels=[[(r,1,*canonical(top_profile,63))]]
    edges=[]
    sizes=[[1]]
    flat=[[(True,)*4]]
    points=[(0,)*4]
    for i in range(r):
        loc={}; nxt=[]; pop=[]; npts=[]; ok=[]; rows=[]
        for idx,state in enumerate(levels[-1]):
            row=[]
            for ss,m in hyperplanes(r-i,state):
                j=loc.get(ss)
                if j is None:
                    j=len(nxt);loc[ss]=j;nxt.append(ss);pop.append(0)
                    npts.append(pointcounts(r,r-i-1,ss));ok.append([True]*4)
                row.append((j,m))
                pop[j]+=sizes[-1][idx]*m
                for a,(x,y) in enumerate(zip(points[idx],npts[j])):
                    assert x<=y
                    if x==y:
                        ok[j][a]=False
            rows.append(row)
        assert all(v%qnum[i+1]==0 for v in pop)
        edges.append(rows); levels.append(nxt); points=npts
        sizes.append([v//qnum[i+1] for v in pop]); flat.append(ok)
    assert sizes[-1]==[1] and all(flat[-1][0])
    return levels,edges,sizes,flat,points[0]

def chow(r,levels,edges,flat,a):
    # Exact integer packing: sum of absolute chain weights at x=1 is at
    # most 4^r times the number of ambient maximal flags.
    base=1<<(4**r*prod(qnum[1:r+1])).bit_length()
    b=[(-1)**j*((base**(j+1)-1)//(base-1)) for j in range(r+1)]
    rhs=[[(-base)**(r-i)]*len(levels[i]) for i in range(r+1)]
    for j in range(r,0,-1):
        col=[v if flags[a] else 0 for v,flags in zip(rhs[j],flat[j])]
        for i in range(j-1,-1,-1):
            # Count actual flat endpoints j above each U, with all ambient
            # intermediate hyperplanes, not just spanned ones.
            den=qnum[j-i]
            nxt=[]
            for row in edges[i]:
                v,rem=divmod(sum(m*col[t] for t,m in row),den)
                assert rem==0
                nxt.append(v)
            rhs[i]=[x-b[j-i]*v for x,v in zip(rhs[i],nxt)]
            col=nxt
    v=rhs[0][0]; coeff=[]
    for _ in range(r):
        v,c=divmod(v,base); coeff.append(c)
    assert not v and coeff==coeff[::-1] and coeff[0]>0
    return coeff

X=sp.Symbol("x")
def certify(coeff):
    p=sp.Poly.from_list(coeff[::-1],X,domain=sp.ZZ)
    sf=p.sqf_part()
    seq=[sf,sf.diff()]
    while not seq[-1].is_zero:
        f,g=seq[-2:]
        h=-f.prem(g)
        if g.LC()<0 and (f.degree()-g.degree()+1)%2:
            h=-h
        if h.is_zero:
            break
        seq.append(h.primitive()[1])
    def variations(vals):
        s=[1 if v>0 else -1 for v in vals if v]
        return sum(a!=b for a,b in zip(s,s[1:]))
    vminus=variations([f.LC()*(-1)**f.degree() for f in seq])
    vzero=variations([f.eval(0) for f in seq])
    return p,(p.degree(),sf.degree(),vminus,vzero,int(p.eval(0)==0))

def gap(p):
    ints=[(a,b) for (a,b),m in p.intervals(eps=sp.Rational(1,10**19)) if b<0][::-1]
    if len(ints)<3:
        return None
    a,b=ints[1]; c,d=ints[2]
    return (int(sp.floor(10**12*d/a)),int(sp.ceiling(10**12*c/b)))

for r in (14,*range(6,14)):
    levels,edges,sizes,flat,pts=lattice(r)
    interaction=[sum(v for v,f in zip(ns,fs) if f[1] and f[2] and not f[3])
                 for ns,fs in zip(sizes,flat)]
    print("rank",r,"point counts",dict(zip(names,pts)),
          "interaction-only losses by rank",{i:v for i,v in enumerate(interaction) if v},flush=True)
    for a,name in enumerate(names):
        coeff=chow(r,levels,edges,flat,a)
        p,cert=certify(coeff)
        deficit=cert[1]-(cert[2]-cert[3]+cert[4])
        print(name,"(deg,sqf,Vminus,Vzero,zero)",cert,"deficit",deficit,
              "10^12 times third/second magnitude in",gap(p),
              "low-half coefficients" if deficit or (r==14 and a==3) else "constant",
              coeff[:(r+1)//2] if deficit or (r==14 and a==3) else coeff[0],flush=True)
```
