```python
from collections import Counter
from functools import cache
from itertools import product, combinations
from math import prod
from time import monotonic

# Cover every nonempty full subset F of a ternary line R, allowing thin
# points anywhere, not just in one affine chart. Condition the increment
# bound on the exact number of thin points already inserted outside R.
start = monotonic()
K = 12

def subsets(s):
    t = s
    while True:
        yield t
        if not t:
            return
        t = (t-1) & s

@cache
def points(d):
    return [v for v in product(range(3),repeat=d) if next((a for a in v if a),0)==1]

subs,hyps = [],[]
for d in range(5):
    ix = {v:i for i,v in enumerate(points(d))}
    sub = []
    for e in range(d):
        for piv in combinations(range(d),e):
            slots = [(i,j) for i,a in enumerate(piv) for j in range(a+1,d) if j not in piv]
            for vals in product(range(3),repeat=len(slots)):
                rows = [[int(a==j) for j in range(d)] for a in piv]
                for (i,j),x in zip(slots,vals):
                    rows[i][j] = x
                y,loc = 0,{0:0}
                for b,w in enumerate(points(e)):
                    x = tuple(sum(w[i]*rows[i][j] for i in range(e))%3 for j in range(d))
                    a = next(z for z in x if z)
                    i = ix[tuple(a*z%3 for z in x)]
                    y |= 1<<i
                    loc.update({u|(1<<i):v|(1<<b) for u,v in loc.items()})
                sub.append((e,y,loc))
    subs.append(sub)
    hyps.append([y for e,y,_ in sub if e==d-1])

@cache
def spans(d,s):
    return all(s&~y for y in hyps[d])

def pm(pred):
    return sum(1<<i for i,x in enumerate(points(4)) if pred(x))

R = pm(lambda x:x[:2]==(0,0))
Rpts = [s for s in subsets(R) if s.bit_count()==1]
v = pm(lambda x:x==(1,0,0,0))
w = pm(lambda x:x==(0,1,0,0))
Aplane = pm(lambda x:x[1]==0)
through = [y for e,y,_ in subs[4] if e==2 and y&v]
traces = [next(y for y in through if y&p) for p in Rpts]
Bplanes = [next(y for y in hyps[4] if y&v and y&R==p) for p in Rpts]
assert len(Rpts)==4 and (Aplane&~R).bit_count()==9

bound = prod((3**i-1)//2 for i in range(1,K+5))
bits = bound.bit_length()+12
B = 1<<bits
D = [1,1]
for n in range(2,K+5):
    D.append(D[-1]-B*D[-2])

@cache
def gb(n,j):
    if not 0<=j<=n: return 0
    if not j: return 1
    return gb(n-1,j-1)+3**j*gb(n-1,j)

@cache
def weights(d,e,h):
    arr=[]
    for k in range(K+1):
        row=[]
        for j in range(k-h+1):
            c=d+k-e-j
            if c<=0: continue
            m=(-1 if c%2==0 else 1)*gb(k,j)*prod(3**(k-j)-3**a for a in range(h))
            row.append((j,m*D[c],m*D[c-1]))
        arr.append(row)
    return arr

def lin(terms):
    out=[0]*(2*K+2)
    for a,m in terms:
        for i,x in enumerate(a): out[i]+=m*x
    return out

class Record:
    def __init__(self,d,f,sub,kid,selfs):
        self.d=d
        self.kids=[(u,h,m) for (u,h),m in kid.items()]
        rhs=lin([(u.whole(d),m) for u,m in sub.items()] +
                [(u.part(d,h),m) for u,h,m in self.kids])
        self.kids.extend((self,h,m) for h,m in selfs.items())
        A,H=rhs[:K+1],rhs[K+1:]
        if not d: A[0]=H[0]=1
        for k in range(1,K+1):
            if not f:
                A[k]=H[k]=0
                continue
            for h,m in selfs.items():
                for j,wa,wh in weights(d,d,h)[k]:
                    b=A[j]*m
                    A[k]+=b*wa; H[k]+=b*wh
        self.A,self.H=A,H

    @cache
    def part(self,d,h):
        return tuple(sum(self.A[z[0]]*z[l] for z in row)
                     for l in (1,2) for row in weights(d,self.d,h))

    @cache
    def whole(self,d):
        return lin([(u.part(d,h),m) for u,h,m in self.kids])

@cache
def rec(d,f,t):
    assert not f&t and (d==4 or spans(d,f|t))
    sub,kid,selfs=Counter(),Counter(),Counter({0:1})
    for e,y,loc in subs[d]:
        fy,ty=f&y,t&y
        if spans(e,loc[fy]|loc[ty]):
            sub[rec(e,loc[fy],loc[ty])]+=1
        if spans(d,f|ty):
            if ty==t: selfs[d-e]+=1
            else: kid[rec(d,f,ty),d-e]+=1
    return Record(d,f,sub,kid,selfs)

seps=[
    [(1,2)],[(1,4),(1,1)],[(1,4),(1,1)],[(1,4),(1,1),(2,1)],
    [(1,8),(1,2),(1,1)],[(1,8),(1,2),(1,1),(3,1)],[(1,8),(1,2),(1,1),(2,1)],
    [(1,8),(1,4),(1,1),(2,1),(4,1)],[(1,8),(1,4),(1,2),(1,1),(3,1)],
    [(1,16),(1,4),(1,2),(1,1),(2,1),(6,1)],[(1,16),(1,4),(1,2),(1,1),(2,1),(4,1)]
]
tests=[]; groups={}
for r,row in enumerate(seps,6):
    d=(r-1)//2
    for i,(a,b) in enumerate(row,1):
        choices=[(a,b)]
        if i==1 and r==9: choices.extend([(3,16),(1,8)])
        if i==1 and r==14: choices.extend([(3,32),(1,16)])
        groups[r,i]=[]
        for a,b in choices:
            groups[r,i].append((len(tests),a,b))
            tests.append((r,tuple((-1)**i*(-a)**j*b**(d-j) for j in range(d+1))))
tests.append((6,(-5,2,-1)))
N=len(tests)

def gammas(f,t):
    H=rec(4,f,t).H
    out={}
    for r in range(6,17):
        z=H[r-4]; a=[]
        for j in range((r-1)//2+1):
            x=(z+B//2)%B-B//2
            a.append(x); z=(z-x)//B
        assert z==0
        out[r]=tuple(a)
    return out

@cache
def scores(f,t):
    g=gammas(f,t)
    return tuple(sum(a*b for a,b in zip(g[r],c)) for r,c in tests)

@cache
def delta(f,t):
    assert not t&v
    return tuple(b-a for a,b in zip(scores(f,t),scores(f,t|v)))

def threefold(rows):
    current=rows
    for _ in range(2):
        out=[]
        for m in range(len(current)+9):
            terms=[(current[m-u],rows[u]) for u in range(10) if 0<=m-u<len(current)]
            out.append(tuple(min(x[i]+y[i] for x,y in terms) for i in range(N)))
        current=out
    assert len(current)==28
    return current

@cache
def localB(f,pstatus):
    # All p of the same full/nonfull status are conjugate fixing R,v,A.
    pidx=next(i for i,p in enumerate(Rpts) if bool(p&f)==(pstatus==2))
    p,Y,l=Rpts[pidx],Bplanes[pidx],traces[pidx]
    fixed=p if pstatus==1 else 0
    skew=[u for u in through if u&~Y==0 and not u&R]
    assert len(skew)==3 and Y&Aplane==l
    mins=[[None]*10 for _ in range(3)]
    for s in subsets(Y&~(v|R)):
        t=s|fixed
        j=(s&l).bit_count(); b=(s&~l).bit_count()
        a=delta(f,t)
        x,y,z=[delta(f,t&u) for u in skew]
        val=tuple(4*aa-3*(xx+yy+zz) for aa,xx,yy,zz in zip(a,x,y,z))
        old=mins[j][b]
        mins[j][b]=val if old is None else tuple(map(min,old,val))
    return [threefold(row) for row in mins]

overall=[None]*N
for nf in range(1,5):
    F=sum(Rpts[:nf])
    for nt in range(int(nf==1),5-nf):
        fixed=sum(Rpts[nf:nf+nt])
        seed=4*[0]
        seed=tuple(4*x for x in scores(F,fixed|v|w))
        # Verify the formal proper-slice reconstruction for actual spanning
        # sets, including both the seed and a dense set in all four fibers.
        for t in (fixed|v|w, fixed|(((1<<40)-1)^R)):
            direct=rec(4,F,t).H
            for k in (2,5,10,12):
                assert direct[k]==sum({0:-729,1:27,2:-3,3:1}[e]*rec(4,F,t&y).H[k]
                                      for e,y,_ in subs[4])
        stage=[None]*36
        tables=[localB(F,2 if F&p else int(bool(fixed&p))) for p in Rpts]
        baseline=tuple(108*x for x in delta(F,0))
        for s in subsets(Aplane&~(v|R)):
            a=s.bit_count()
            t=fixed|s
            dt=delta(F,t)
            lvals=[delta(F,t&u) for u in traces]
            bias=tuple(b+4*y-12*(x1+x2+x3+x4)
                       for b,y,x1,x2,x3,x4 in zip(baseline,dt,*lvals))
            tabs=[tab[(s&u).bit_count()] for u,tab in zip(traces,tables)]
            for off in range(28):
                m=a+off
                if m<2: continue
                val=tuple(b+x1+x2+x3+x4 for b,x1,x2,x3,x4 in
                          zip(bias,*(tab[off] for tab in tabs)))
                old=stage[m]
                stage[m]=val if old is None else tuple(map(min,old,val))
        run=seed; low=seed
        for m in range(2,36):
            run=tuple(x+y for x,y in zip(run,stage[m]))
            low=tuple(map(min,low,run))
        overall=[min(x,y) if x is not None else y for x,y in zip(overall,low)]
        misses=[(r,i) for (r,i),choices in groups.items() if not any(low[j]>0 for j,a,b in choices)]
        print("(#full,#thin on R)",(nf,nt),"uncertified (rank,cut) positions:",misses,
              "4*(-5A+2B1-C) lower bound",low[-1],"elapsed",round(monotonic()-start,1),flush=True)
    scores.cache_clear(); delta.cache_clear(); localB.cache_clear()
    rec.cache_clear(); Record.part.cache_clear(); Record.whole.cache_clear()
    import gc
    gc.collect()

for r in range(6,17):
    cuts=[]
    for i in range(1,(r-1)//2):
        good=[(a,b,overall[j]) for j,a,b in groups[r,i] if overall[j]>0]
        cuts.append(good[0] if good else None)
    print("rank",r,"universal (separator magnitude numerator, denominator, certified 4*signed margin):",cuts)
print("universal 4*(-5A+2B1-C) margin:",overall[-1])
```
