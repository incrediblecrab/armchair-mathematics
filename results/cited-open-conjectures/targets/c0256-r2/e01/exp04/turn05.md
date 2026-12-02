```python
from fractions import Fraction
from itertools import product, combinations_with_replacement
from multiprocessing import Process
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

# Test all remaining N >= 16384 simultaneously by transferring a first
# counterexample's even section B in Z_H (H=N/2) to a fixed grid Z_M.
# H=s*M; s is a power of two. Put delta=(0,3,6,-3), c=s+3.
# g(i)=s*i+delta[i%4] is congruent to c*i mod 12, c is a unit mod 12,
# and c*M=H mod 12. For any sum j of <=3 grid generators reduced mod M,
# the corresponding lifted sum, subtracting the same multiple of H, is
# s*j + D, where D is the sum of their deltas and D=3*j mod 12.
delta=(0,3,6,-3)
Ds=[set() for _ in range(4)]
for t in (1,2,3):
    for I in product(range(4),repeat=t):
        Ds[sum(I)%4].add(sum(delta[i] for i in I))
lo=[min(v) for v in Ds]
hi=[max(v) for v in Ds]
width=[(h-l)//12 for l,h in zip(lo,hi)]
print("lift envelopes",list(zip(lo,hi)),"row losses",width,flush=True)

# Define C on the grid by requiring BOTH s*j+lo[j%4] and s*j+hi[j%4]
# in the canonical B row (no wrapping allowed). Convexity lifts every cube
# in C to B. Conversely, if a B row has k points, the possible lower
# endpoints of the envelope form k-width consecutive row positions,
# of which at least floor((k-width)/s) are sampled. No eligible grid
# index lies outside [0,M), since lo<=0<=hi. Therefore
# |B_row| <= s*(|C_row|+1) + width-1, also for empty rows.
# The same inequality can be summed only on rows divisible by 2 or 4.
def run(M,smin,seedwidth,engine):
    P=IDPool(start_from=M+1)
    S=Solver(name=engine)
    S.add_clause([-1])
    lbs=[]
    for d,alpha in ((1,Fraction(7,12)),(2,Fraction(1,4)),(4,Fraction(1,12))):
        rs=list(range(0,12,d))
        extra=sum(width[r%4]-1 for r in rs)
        assert extra>=0
        # The preceding turns gave STRICT lower bounds alpha*H for these
        # three sections of B. Multiplication by c permutes the same rows.
        threshold=alpha*M-len(rs)-Fraction(extra,smin)
        lb=threshold.numerator//threshold.denominator+1
        vs=list(range(1,M+1,d))
        if engine=="minicard":
            S.add_atmost([-v for v in vs],len(vs)-lb)
        else:
            S.append_formula(CardEnc.atleast(vs,bound=lb,vpool=P,
                                    encoding=EncType.kmtotalizer).clauses)
        lbs.append(lb)
    for r in range(12):
        row=list(range(r+1,M+1,12))
        p=row[0]
        for j in range(1,len(row)-1):
            t=P.id()
            S.append_formula([[-p,row[j],-row[j+1]],[-p,t],
                              [-row[j],t],[-t,p,row[j]]])
            p=t

    # Transfer the previous odd-layer translation cuts. For coarse shift
    # 2ta = D mod 2M with D a signed multiple of 24, its lifted shift has
    # representative s*D+2*t*delta[a%4] mod N. This is a multiple of 24
    # whenever 4 divides t*a. The normalized absolute value is bounded
    # for every s>=smin by testing 1/s=0 and 1/s=1/smin.
    K=M//4
    inv=pow(3,-1,K)
    def signed24(a,t):
        if t*a%4:
            return None
        h=(t*a//4*inv)%K
        return 24*(h if 2*h<=K else h-K)
    unary=set()
    pairs=set()
    for a in range(1,M):
        D=signed24(a,1)
        if D is not None and 4*abs(D)<=M:
            assert delta[a%4]==0
            unary.add(a)
            S.add_clause([-a-1])
        for t in (2,4,5,7,8,10,13,16):
            D=signed24(a,t)
            if D is None:
                continue
            U=max(smin*abs(D),abs(smin*D+2*t*delta[a%4]))
            if 8*U <= smin*(5*t-8*(2*t//3))*M:
                pairs.add(a)
                S.add_clause([-a-1,-((2*a)%M)-1])
                break
    edges=set()
    mask=M-1
    def cut(x,y,z):
        g=(x,y,z,(x+y)&mask,(x+z)&mask,(y+z)&mask,(x+y+z)&mask)
        if 0 in g or any(a in unary for a in g):
            return
        if any(a in pairs and ((2*a)&mask) in g for a in g):
            return
        by={}
        for a in g:
            r=a%12
            if r in by:
                l,h=by[r]
                by[r]=min(l,a),max(h,a)
            else:
                by[r]=a,a
        f=tuple(sorted({a for lh in by.values() for a in lh}))
        if f not in edges:
            edges.add(f)
            S.add_clause([-a-1 for a in f])
    grid=sorted({a for j in range(32) for a in
                 range(max(1,j*M//32-seedwidth),min(M,j*M//32+seedwidth+1))})
    for x in range(1,M):
        if x not in unary and x not in pairs:
            for y in grid:
                cut(x,x,y)
    print("uniform problem",M,"all s >=",smin,"min counts",lbs,
          "unary/pairs/edges",len(unary),len(pairs),len(edges),flush=True)
    full=(1<<M)-1
    it=0
    while S.solve():
        A={i-1 for i in S.get_model() if 1<=i<=M}
        b=sum(1<<a for a in A)
        sh=[((b>>i)|(b<<(M-i)))&full for i in range(M)]
        old=len(edges)
        for x,y in combinations_with_replacement(sorted(A),2):
            v=(x+y)&mask
            if v not in A:
                continue
            w=b&sh[x]&sh[y]&sh[v]&(-(1<<y))
            if w:
                cut(x,y,(w&-w).bit_length()-1)
                cut(x,y,w.bit_length()-1)
            if len(edges)-old>=700:
                break
        if old==len(edges):
            assert not any(b&sh[x]&sh[y]&sh[(x+y)&mask]
                           for x,y in combinations_with_replacement(A,2)
                           if (x+y)&mask in A)
            ends=[]
            for r in range(12):
                vs=[t for t,a in enumerate(range(r,M,12)) if a in A]
                assert not vs or vs==list(range(vs[0],vs[-1]+1))
                ends.append((vs[0],vs[-1]+1) if vs else (0,0))
            print("RELAXATION SAT, not a parent witness",M,
                  [sum(a%d==0 for a in A) for d in (1,2,4)],ends,flush=True)
            return
        it+=1
    print("UNIFORM EXCLUSION: grid",M,"all powers N >=",2*M*smin,
          "edges",len(edges),"refinements",it,flush=True)
    raise SystemExit(10)

end=monotonic()+274
for M,seconds,sw,engine in ((256,19,3,"cadical195"),(512,51,3,"cadical195"),
                            (1024,91,3,"cadical195"),(2048,97,2,"cadical195"),
                            (512,30,4,"minicard")):
    seconds=min(seconds,end-monotonic())
    if seconds<2:
        break
    p=Process(target=run,args=(M,8192//M,sw,engine))
    p.start()
    p.join(seconds)
    if p.is_alive():
        p.terminate()
        p.join()
        print("UNKNOWN grid",M,engine,flush=True)
    elif p.exitcode==10:
        break
    elif p.exitcode!=0:
        print("worker error",p.exitcode,flush=True)
```
