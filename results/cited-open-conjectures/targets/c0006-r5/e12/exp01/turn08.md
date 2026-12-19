```python
from itertools import combinations
from threading import Timer
from time import monotonic
import numpy as np
from pysat.card import ITotalizer
from pysat.solvers import Solver

# Follow the first middle that passes both one-end tests. With xM and My
# avoiding, red xy can fail only through a five-vertex red path from F to Y.
# Blue xy can fail only through a blue AP5 whose minimum is blue to y.
# At most one such minimum exists: an earlier blue neighbour would make
# an AP7 entirely inside My. Count its AP5s, not just its membership in D.
start = monotonic()
n = 37
E = list(combinations(range(n),2))
T38 = {1:[36,37],2:[8,9],3:[9],4:[7,8,9,36,37],5:[7,8,9,10,36,37],
       31:[36,38],32:[36,37,38],33:[36,37]}
T39 = {1:[37,38],2:[8,9],3:[9],4:[7,8,9,37,38],5:[7,8,9,10,37,38],
       28:[34],31:[39],32:[37,39],33:[37,38,39],34:[37,38]}
T3 = {1:[7,8,9,10,11],2:[7,37,38],3:[7,8,37,38],4:[10],
      5:[7,8,9,10,37,38],6:[8,9,10,11,37,38],32:[37,39],
      33:[37,38,39],34:[37,38]}
TC = {1:[35,37],2:[8,9,10,11],3:[9,10],4:[7,8,9,35,37,39],
      5:[7,8,9,10,35,37,39],6:[8,9,10,11,35,37,39],8:[14],9:[15],
      10:[13,15],13:[19],14:[18],15:[21],16:[20],18:[24],19:[24],
      20:[26],21:[25],25:[31],26:[30,32,33],27:[32],28:[32],
      30:[35,36,38],31:[35],32:[35,37,38],33:[35,37],34:[35,37,39]}

def key(T,v):
    return tuple((v[j]-v[i]>=6) ^ (v[j] in T.get(v[i],())) for i,j in E)

seeds = set()
for N,T in [(38,T38),(39,T39)]:
    for s in combinations(range(1,N+1),N-n):
        if N==39 and not (set(s)&set(range(28,35)) and set(s)&{31,32,33,34,35,36,39}):
            continue
        seeds.add(key(T,[i for i in range(1,N+1) if i not in s]))
assert len(seeds)==140
seeds.add(key(T3,list(range(2,39))))
ck = key(TC,list(range(2,39)))
def envelope(ks):
    return {ij for t,ij in enumerate(E) if len({k[t] for k in ks})>1}
old = envelope(seeds)
compact = envelope(seeds|{ck})
def dilate(w):
    return {ij for ij in E if any(max(abs(ij[0]-i),abs(ij[1]-j))<=w for i,j in old)}
families = [("compatible-plus-seeds",compact),("dilation-1",dilate(1)),("dilation-2",dilate(2))]
assert compact<=families[1][1]

def options(k):
    r=np.zeros((n,n),dtype=np.int64)
    for ij,v in zip(E,k): r[ij]=v
    B=np.triu(1-r,1)
    A=B
    for s in range(3,8):
        H=np.zeros_like(A)
        if s%2: H[:-1]=np.cumsum(A[:0:-1],axis=0)[::-1]
        else: H[:,1:]=np.cumsum(A[:,:-1],axis=1)
        A=B*H
        if s==5: ways=A.sum(axis=1)
        if s==6: F=A.any(axis=0)
    p5=np.linalg.matrix_power(r,4)
    p6=p5@r
    assert not A.any() and not ((p6@r)*r).any()
    if (p6*F[:,None]*F).any(): return []
    out=[]
    ar=np.arange(n)
    for b in [-1,*map(int,np.flatnonzero(ways))]:
        Y=ways>0 if b<0 else (ar<b) | ((ar>b)&(ways>0))
        if (p6*Y[:,None]*Y).any(): continue
        score=int(np.count_nonzero(p5*F[:,None]*Y))
        wc=int(ways[~Y].sum())
        assert wc==(0 if b<0 else int(ways[b]))
        g=np.zeros((39,39),dtype=bool)
        g[1:38,1:38],g[0,1:38],g[1:38,38],g[0,38]=r,F,Y,True
        out.append((score,wc,b,g))
    return out

first=options(ck)
assert first and min(z[0] for z in first)==13
print("starting compatible middle: (red conflict pairs, blue copies after switching xy, b in [37])",
      [(s,w,b+1) for s,w,b,_ in first],flush=True)

def encode(free):
    top=1
    C=[[1]]
    memo={}
    def new():
        nonlocal top
        top+=1
        return top
    def gate(is_or,*args):
        stop,skip=(1,-1) if is_or else (-1,1)
        if stop in args: return stop
        vals=tuple(sorted(set(args)-{skip}))
        if not vals: return skip
        if len(vals)==1: return vals[0]
        if any(-v in vals for v in vals): return stop
        tag=(is_or,vals)
        if tag in memo: return memo[tag]
        v=memo[tag]=new()
        if is_or: C.extend([[-w,v] for w in vals])
        else: C.append([*[-w for w in vals],v])
        return v
    def OR(*args): return gate(True,*args)
    def AND(*args): return gate(False,*args)
    # A saturated count is represented by (at least one, at least two).
    def plus(u,v):
        return OR(u[0],v[0]),OR(u[1],v[1],AND(u[0],v[0]))
    e={ij:(new() if ij in free else 1 if ck[t] else -1) for t,ij in enumerate(E)}
    Y=[new() for _ in range(n)]
    A={ij:(-v,-1) for ij,v in e.items()}
    for s in range(3,8):
        Q={}
        for t in range(n):
            seq=([(i,t) for i in range(t-1,-1,-1)] if s%2 else
                 [(t,j) for j in range(t+1,n)])
            a=(-1,-1)
            for ij in seq:
                one=AND(-e[ij],a[0])
                if s==7:
                    if one!=-1: C.append([-one])
                else:
                    Q[ij]=(one,AND(-e[ij],a[1]) if s<=5 else -1)
                a=plus(a,A[ij]) if s<=5 else (OR(a[0],A[ij][0]),-1)
        A=Q
        if s==5:
            D=[]
            for i in range(n):
                t=(-1,-1)
                for j in range(i+1,n): t=plus(t,A[i,j])
                D.append(t)
        if s==6: F=[OR(*(A[i,j][0] for i in range(j))) for j in range(n)]
    seen=-1
    for i in range(n):
        C.append([-seen,-D[i][0],Y[i]])
        seen=OR(seen,-Y[i])
    W=[OR(*(AND(D[i][t],-Y[i]) for i in range(n))) for t in range(2)]

    def compose(p,q):
        return {(i,j):OR(*(AND(p.get((i,h),-1),q.get((h,j),-1))
                            for h in range(i+1,j))) for i,j in E}
    two=compose(e,e)
    three=compose(two,e)
    four=compose(two,two)
    five=compose(two,three)
    # Split the six-edge middle path at its unique fourth vertex.
    soft=[]
    for i,j in E:
        if e[i,j]!=-1:
            for h in range(i+3,j-2):
                v=AND(e[i,j],three[i,h],three[h,j])
                if v!=-1: C.append([-v])
        for X in (F,Y):
            v=AND(five[i,j],X[i],X[j])
            if v!=-1: C.append([-v])
        v=AND(four[i,j],F[i],Y[j])
        if v!=-1:
            z=new()
            C.append([-v,z])
            soft.append(z)
    with ITotalizer(lits=soft,ubound=13,top_id=top) as ct:
        C.extend(ct.cnf.clauses)
        cap=ct.rhs[:]
    return e,Y,W,cap,C

redkey=lambda z:(z[0],z[1])
bluekey=lambda z:(z[1],z[0])
bestred=min(first,key=redkey)
bestblue=min(first,key=bluekey)
def success(): return bestred[0]==0 or bestblue[1]==0

for (label,free),seconds in zip(families,(48,77,105)):
    if success(): break
    end=min(start+241,monotonic()+seconds)
    e,Y,W,cap,C=encode(free)
    print(label,"free middle edges",len(free),"clauses",len(C),flush=True)
    with Solver(name="g4",bootstrap_with=C) as sl:
        def phase(z):
            g=z[3]
            sl.set_phases([v if g[i+1,j+1] else -v for (i,j),v in e.items() if v>1]+
                          [v if g[i+1,38] else -v for i,v in enumerate(Y)])
        phase(first[0])
        def solve(rmax,wmax,sec):
            global bestred,bestblue
            left=end-monotonic()
            if left<=0: return None,[]
            ass=([-cap[rmax]] if rmax is not None else [])+([-W[wmax]] if wmax is not None else [])
            timer=Timer(min(sec,left),sl.interrupt)
            timer.start()
            try: ok=sl.solve_limited(assumptions=ass,expect_interrupt=True)
            finally:
                timer.cancel()
                timer.join()
                sl.clear_interrupt()
            if ok is not True:
                print("  caps (red pairs, blue copies)",rmax,wmax,ok,flush=True)
                return ok,[]
            mod=sl.get_model()
            k=tuple(v==1 if abs(v)==1 else mod[v-1]>0 for v in (e[ij] for ij in E))
            opts=options(k)
            eligible=[z for z in opts if (rmax is None or z[0]<=rmax) and
                      (wmax is None or z[1]<=wmax)]
            assert eligible
            zr=min(opts,key=redkey)
            zb=min(opts,key=bluekey)
            if redkey(zr)<redkey(bestred): bestred=zr
            if bluekey(zb)<bluekey(bestblue): bestblue=zb
            z=min(eligible,key=redkey)
            phase(z)
            print("  caps",rmax,wmax,"SAT; achieved (red pairs, blue copies, b)",
                  (z[0],z[1],z[2]+1),flush=True)
            return True,eligible

        # Exact marginal feasibility for each colour of xy, then minimise
        # the red conflict count both with and without a single-blue-copy cap.
        for r,w,sec in [(None,1,13),(0,None,9),(None,0,9)]:
            if success(): break
            solve(r,w,sec)
        for wmax in (None,1):
            if success() or monotonic()>=end: break
            initial=[z for z in first if wmax is None or z[1]<=wmax]
            ub=min((z[0] for z in initial),default=14)
            lo=0
            while lo<ub and not success() and monotonic()<end:
                q=(lo+ub-1)//2
                ok,eligible=solve(q,wmax,10)
                if ok is None: break
                if ok is False: lo=q+1
                else: ub=min(z[0] for z in eligible)
            print("  red minimum with blue cap",wmax,": lower",lo,
                  "upper",ub if ub<14 else "not established",flush=True)

def direct(label,z):
    score,w,b,g=z
    print(label,"red-xy toggles from red iff j-i>=6:",
          {i+1:l for i in range(39) if (l:=[j+1 for j in range(i+1,39)
                                             if g[i,j]!=(j-i>=6)])},flush=True)
    rr=bb=total=0
    rex=[];bex=[]
    for span in range(6,39):
        inn=np.array(list(combinations(range(1,span),5)),dtype=np.int16)
        for a in range(39-span):
            h=a+span
            p,q,d,s,t=(inn[:,i]+a for i in range(5))
            red=g[a,p]&g[p,q]&g[q,d]&g[d,s]&g[s,t]&g[t,h]
            blue=~(g[p,h]|g[p,t]|g[q,t]|g[q,s]|g[d,s])
            total+=len(inn)
            if (a,h)==(0,38):
                rr=int(red.sum());bb=int(blue.sum())
                for arr,out in ((red,rex),(blue,bex)):
                    for j in np.flatnonzero(arr)[:5]:
                        out.append((1,*map(int,inn[j]+1),39))
            else:
                assert not (red & g[a,h]).any() and not (blue & ~g[a,h]).any()
    print("  red-xy red edges",int(g.sum()),"septuples per colouring",total,
          "red xy: (MC7,AP7)",(rr,0),"blue xy: (MC7,AP7)",(0,bb),
          "red endpoint-pair score",score,"b in [37]",b+1,
          "first red and blue sets",rex,bex,flush=True)
    assert total==15380937 and bb==w and (rr==0)==(score==0)
direct("best red completion",bestred)
if not np.array_equal(bestred[3],bestblue[3]):
    direct("best blue completion (switch edge 1:39 only)",bestblue)
```
