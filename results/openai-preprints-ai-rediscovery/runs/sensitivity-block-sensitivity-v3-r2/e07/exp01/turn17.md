```python
from collections import Counter
from fractions import Fraction
from itertools import combinations
from functools import lru_cache
from hashlib import sha256
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

# Close the three gaps in the square relaxation: r=2, with h=0,1,2
# normalized accepting singleton rows. Glue full 3-cube distributions
# along their square faces as well as to the stars at their corners.
end = monotonic() + 260

def test(h,R):
    p=7-h
    groups=[(i,) for i in range(h)]+[(h+2*j,h+2*j+1) for j in range(p)]
    masks=[sum(1<<i for i in G) for G in groups]
    n=sum(map(len,groups))
    owner=[j for j,G in enumerate(groups) for _ in G]
    def typ(x,j):
        return len(groups[j]), (x&masks[j]).bit_count()
    def orbit(x):
        a,b=divmod(x,1<<h)
        full=(a & (a>>1) & sum(1<<(2*j) for j in range(p))).bit_count()
        return b.bit_count(),a.bit_count()-2*full,full
    def shape(x,D):
        out={}
        for i in D:
            j=owner[i]
            out[j]=out.get(j,0)|(1<<i)
        return tuple(sorted((*typ(x,j),(x&M).bit_count(),(M&~x).bit_count())
                            for j,M in out.items()))
    def bad(w): return w in ((0,0,0),(0,1,0))
    def good(w): return w in ((1,0,0),(0,0,1))
    def axes(x,D): return tuple(sorted(D,key=lambda i:(typ(x,owner[i]),i)))
    def facekey(x,D): return orbit(x),shape(x,D)
    def cone(x,D):
        return [x+sum(1<<i for b,i in enumerate(D) if a>>b&1)
                for a in range(1<<len(D))]
    def allowed(x,D,z):
        ys=cone(x,D); labs=[z>>a&1 for a in range(len(ys))]
        for a,(y,l) in enumerate(zip(ys,labs)):
            if l and bad(orbit(y)): return False
            cost=sum(1+((y>>i)&1) for b,i in enumerate(D) if labs[a^(1<<b)]!=l)
            if cost>(6 if l else 3): return False
        return True

    rr=[];cc=[];dd=[];bb=[];cost=[]
    def var(c=0):
        cost.append(c);return len(cost)-1
    def eq(row,rhs=0):
        k=len(bb); bb.append(rhs)
        for j,c in row:
            if c: rr.append(k);cc.append(j);dd.append(c)

    reps={}
    for i in range(h+1):
        for a in range(p+1):
            for b in range(p-a+1):
                if i+a+2*b>R: continue
                x=(1<<i)-1 | sum(1<<(h+2*j) for j in range(a)) | sum(
                    3<<(h+2*j) for j in range(a,a+b))
                assert orbit(x)==(i,a,b)
                reps[i,a,b]=x
    F={}; faces={2:{},3:{}}
    for w,x in reps.items():
        av=[i for i in range(n) if x.bit_count()<R or x>>i&1]
        shapes=Counter(shape(x,D) for k in range(4) for D in combinations(av,k))
        types=[typ(x,j) for j in range(7)]
        classes=[]
        def visit(j,prev,M,c):
            if c>6: return
            if j==7:
                ds=[i for i in av if M>>i&1]
                moment=Counter(shape(x,D) for k in range(4) for D in combinations(ds,k))
                classes.append((c,moment))
                return
            on=[i for i in groups[j] if x>>i&1]
            off=[i for i in groups[j] if not x>>i&1 and x.bit_count()<R]
            for a in range(len(on)+1):
                for b in range(len(off)+1):
                    if j and types[j]==types[j-1] and (a,b)<prev: continue
                    visit(j+1,(a,b),M|sum(1<<i for i in on[:a]+off[:b]),c+2*a+b)
        visit(0,(0,0),0)
        norm=[]
        for lab in (0,1):
            rows={}
            for key,sz in shapes.items():
                v=var();F[w,lab,key]=v
                rows[key]=[(v,-sz)]
            for c,mom in classes:
                if c>(6 if lab else 3) or lab and bad(w): continue
                v=var(int(good(w) and not lab)); norm.append((v,1))
                for key,mult in mom.items(): rows[key].append((v,mult))
            for row in rows.values(): eq(row)
        eq(norm,1)
        for k in (2,3):
            if x.bit_count()+k>R:continue
            for D in combinations([i for i in range(n) if not x>>i&1],k):
                faces[k].setdefault(facekey(x,D),(x,axes(x,D)))

    squares={}
    for k in (2,3):
        for key,(x,D) in faces[k].items():
            ys=cone(x,D)
            Q={z:var() for z in range(1<<len(ys)) if allowed(x,D,z)}
            eq([(v,1) for v in Q.values()],1)
            if k==2: squares[key]=Q
            for a,y in enumerate(ys):
                for lab in (0,1):
                    for B in range(1<<k):
                        if not B and not lab:continue
                        dirs=[i for j,i in enumerate(D) if B>>j&1]
                        row=[(F[orbit(y),lab,shape(y,dirs)],-1)]
                        for z,v in Q.items():
                            if z>>a&1==lab and all(z>>(a^(1<<j))&1!=lab
                                    for j in range(k) if B>>j&1):
                                row.append((v,1))
                        eq(row)
            if k==3:
                for j,u in enumerate(D):
                    for bit in (0,1):
                        y=x|(bit<<u)
                        E=axes(y,[v for v in D if v!=u])
                        corners=cone(y,E)
                        pos=[ys.index(v) for v in corners]
                        sq=squares[facekey(y,E)]
                        rows={z:[(v,-1)] for z,v in sq.items()}
                        for z,v in Q.items():
                            zz=sum((z>>a&1)<<i for i,a in enumerate(pos))
                            assert zz in rows
                            rows[zz].append((v,1))
                        for row in rows.values(): eq(row)
    A=coo_matrix((np.array(dd,dtype=np.int64),(rr,cc)),shape=(len(bb),len(cost))).tocsr()
    b=np.array(bb,dtype=np.int64); c=np.array(cost,dtype=np.int64)
    t=end-monotonic()
    if t<1:return ("budget",)
    sol=linprog(c,A_eq=A,b_eq=b,bounds=(0,1),method="highs",
                options={"time_limit":min(22.,t)})
    if not sol.success:return ("limit",sol.status,A.shape)
    if sol.fun<1e-8:return ("zero",A.shape)
    for den in (1000,10000,10**6,10**8):
        y=np.rint(den*sol.eqlin.marginals).astype(np.int64)
        assert int(abs(y).max())*int(abs(A).sum(axis=0).max())+den<2**62
        reduced=den*c-A.T@y
        lb=sum(int(yi)*int(bi) for yi,bi in zip(y,b))+sum(int(v) for v in reduced if v<0)
        if lb>0:
            s=";".join(f"{i}:{v}" for i,v in enumerate(y) if v)
            return ("CERT",str(Fraction(lb,den)),den,int(np.count_nonzero(y)),
                    A.shape,len(faces[3]),sha256(s.encode()).hexdigest())
    return ("rounding",sol.fun)

pending={0,1,2}
for R in (4,5,6,7,8):
    for h in sorted(pending):
        if monotonic()>end: break
        t=monotonic();z=test(h,R)
        print("r=2, h",h,"radius",R,z,"seconds",round(monotonic()-t,2),flush=True)
        if z[0]=="CERT":pending.remove(h)
    if not pending or monotonic()>end:break
print("unresolved by cube certificates:",sorted(pending),flush=True)
```
