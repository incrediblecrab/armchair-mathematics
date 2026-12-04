```python
from collections import Counter
from itertools import combinations
from fractions import Fraction
from base64 import b85encode
from hashlib import sha256
from time import monotonic
from zlib import compress
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

# Remaining integer-certificate cases: seven normalized rows, r=2,
# h=0,1,2. Keep fixed labels hard, including at the neighbors of
# each star. Homogenize all distributions to mass t and maximize t.
# A genuine labeling gives t=1; t=0 is always feasible.
end = monotonic()+260

def test(h,R):
    p=7-h
    gs=[(i,) for i in range(h)]+[(h+2*j,h+2*j+1) for j in range(p)]
    masks=[sum(1<<i for i in G) for G in gs]
    n=h+2*p
    owner=[j for j,G in enumerate(gs) for _ in G]
    even=sum(1<<(2*j) for j in range(p))
    def orbit(x):
        y=x>>h
        b=(y & (y>>1) & even).bit_count()
        return (x% (1<<h)).bit_count(),y.bit_count()-2*b,b
    def fixed(x):
        w=orbit(x)
        if w in ((0,0,0),(0,1,0)): return 0
        if w in ((1,0,0),(0,0,1)): return 1
        return -1
    def typ(x,j):
        return len(gs[j]),(x&masks[j]).bit_count()
    def shape(x,D):
        out={}
        for i in D:
            j=owner[i]
            out[j]=out.get(j,0)|(1<<i)
        return tuple(sorted((*typ(x,j),(x&M).bit_count(),(M&~x).bit_count())
                            for j,M in out.items()))
    def axes(x,D):
        return tuple(sorted(D,key=lambda i:(typ(x,owner[i]),i)))
    def facekey(x,D):
        return orbit(x),shape(x,D)
    def cone(x,D):
        return [x|sum(1<<i for b,i in enumerate(D) if a>>b&1)
                for a in range(1<<len(D))]

    cost=[-1];rr=[];cc=[];dd=[]
    rows=0
    def var():
        cost.append(0);return len(cost)-1
    def eq(ts):
        nonlocal rows
        for j,c in ts:
            if c:rr.append(rows);cc.append(j);dd.append(c)
        rows+=1
    def norm(cols):
        eq([(0,-1)]+[(j,1) for j in cols])

    F={}; faces={2:{},3:{}}
    for i in range(h+1):
        for a in range(p+1):
            for b in range(p-a+1):
                w=(i,a,b); wt=i+a+2*b
                if wt>R:continue
                if monotonic()>end:return ("budget",)
                x=(1<<i)-1 | sum(1<<(h+2*j) for j in range(a)) | sum(
                    3<<(h+2*j) for j in range(a,a+b))
                assert orbit(x)==w
                av=[v for v in range(n) if wt<R or x>>v&1]
                Ds=[D for k in range(4) for D in combinations(av,k)]
                sh={D:shape(x,D) for D in Ds}
                mult=Counter(sh.values())
                types=[typ(x,j) for j in range(7)]
                known=sum(1<<v for v in av if fixed(x^(1<<v))>=0)
                ones=sum(1<<v for v in av if fixed(x^(1<<v))==1)
                mats={}; cols=[]
                for l in (0,1):
                    mats[l]={}
                    for key,sz in mult.items():
                        f=var();F[w,l,key]=f
                        mats[l][key]=[(f,-sz)]

                def visit(j,prev,M,c):
                    if c>6:return
                    if j==7:
                        for l in (0,1):
                            if fixed(x) not in (-1,l) or c>(6 if l else 3):continue
                            if M&known != (ones if not l else known^ones):continue
                            v=var();cols.append(v)
                            dirs=[u for u in av if M>>u&1]
                            moment=Counter(sh[D] for k in range(4)
                                           for D in combinations(dirs,k))
                            for key,cnt in moment.items():
                                mats[l][key].append((v,cnt))
                        return
                    on=[v for v in gs[j] if x>>v&1]
                    off=[v for v in gs[j] if not x>>v&1 and wt<R]
                    for s in range(len(on)+1):
                        for t in range(len(off)+1):
                            if j and types[j]==types[j-1] and (s,t)<prev:continue
                            visit(j+1,(s,t),M|sum(1<<v for v in on[:s]+off[:t]),c+2*s+t)
                visit(0,(0,0),0,0)
                for l in (0,1):
                    for row in mats[l].values():eq(row)
                norm(cols)
                for k in (2,3):
                    if wt+k>R:continue
                    for D in combinations([v for v in range(n) if not x>>v&1],k):
                        faces[k].setdefault(facekey(x,D),(x,axes(x,D)))

    squares={}
    for k in (2,3):
        for key,(x,D) in faces[k].items():
            if monotonic()>end:return ("budget",)
            ys=cone(x,D); sz=len(ys); Q={}
            fix=[fixed(y) for y in ys]
            for z in range(1<<sz):
                labs=[z>>a&1 for a in range(sz)]
                if any(f not in (-1,l) for l,f in zip(labs,fix)):continue
                if any(sum(1+(a>>j&1) for j in range(k) if labs[a^(1<<j)]!=l)
                       >(6 if l else 3) for a,l in enumerate(labs)):continue
                Q[z]=var()
            norm(Q.values())
            if k==2:squares[key]=Q
            for a,y in enumerate(ys):
                for l in (0,1):
                    for B in range(1<<k):
                        if not B and not l:continue
                        dirs=[v for j,v in enumerate(D) if B>>j&1]
                        f=F[orbit(y),l,shape(y,dirs)]
                        row=[(f,-1)]
                        for z,v in Q.items():
                            if z>>a&1==l and all(z>>(a^(1<<j))&1!=l
                                                for j in range(k) if B>>j&1):
                                row.append((v,1))
                        eq(row)
            if k==3:
                for j,u in enumerate(D):
                    for bit in (0,1):
                        y=x|(bit<<u)
                        E=axes(y,[v for v in D if v!=u])
                        pos=[ys.index(v) for v in cone(y,E)]
                        sq=squares[facekey(y,E)]
                        sub={z:[(v,-1)] for z,v in sq.items()}
                        for z,v in Q.items():
                            zz=sum((z>>a&1)<<i for i,a in enumerate(pos))
                            assert zz in sub
                            sub[zz].append((v,1))
                        for row in sub.values():eq(row)
    A=coo_matrix((np.array(dd,dtype=np.int64),(rr,cc)),shape=(rows,len(cost))).tocsr()
    c=np.array(cost,dtype=np.int64)
    t=end-monotonic()
    if t<1:return ("budget",)
    sol=linprog(c,A_eq=A,b_eq=np.zeros(rows),bounds=(0,1),method="highs",
                options={"time_limit":min(30.,t)})
    if not sol.success:return ("limit",sol.status,A.shape)
    if sol.fun<-.999999:return ("no separation",A.shape)
    for den in (100,1000,10000,10**6,10**8):
        y=np.rint(den*sol.eqlin.marginals).astype(np.int64)
        assert int(abs(y).max())*int(abs(A).sum(axis=0).max())+den<2**62
        reduced=den*c-A.T@y
        # Ax=0, 0<=x<=1 implies -den*t >= sum min(0,den*c-A^T*y).
        ub=-sum(int(v) for v in reduced if v<0)
        if ub<den:
            blob=y.astype("<i8").tobytes()
            return ("CERT: t <=",str(Fraction(ub,den)),"scale",den,"nonzeros",
                    int(np.count_nonzero(y)),"dimensions",A.shape,"cubes",len(faces[3]),
                    "sha256",sha256(blob).hexdigest(),
                    "dual (base85 of zlib-compressed little-endian int64)",
                    b85encode(compress(blob,9)).decode())
    return ("rounding",sol.fun)

pending={0,1,2}
for R in (4,5,6,7,8):
    for h in sorted(pending):
        if monotonic()>end:break
        t=monotonic();z=test(h,R)
        print("r=2 h",h,"radius",R,z,"seconds",round(monotonic()-t,2),flush=True)
        if z[0]=="CERT: t <=":pending.remove(h)
    if not pending or monotonic()>end:break
print("unresolved by cube certificates:",sorted(pending),flush=True)
```
