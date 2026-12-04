```python
import itertools as it
from collections import Counter
import numpy as np
import sympy as sp

pts=lambda m:[i for i in range(8) if m>>i&1]
E=[m for m in range(256) if m.bit_count()==2]
H=[m for m in range(256) if m.bit_count()==4 and np.bitwise_xor.reduce(pts(m))==0]
fl=[0]+[1<<p for p in range(8)]+E+H+[255]

# A two-skew-line bound valid without the first-obstruction assumption.
# For every other plane, produce a single interval packing proving
# c_H <= a-x-y + x*[e in H]+y*[f in H].
# When H contains neither mark, use a line U in H coplanar with both
# marks, or the empty packing of disjoint H,e,f. In the first case
# each plane <U,mark> dominates b_U+b_mark by star/opposite cuts.
def cop(a,b):
    return next((h for h in H if a&h==a and b&h==b),None)
def witness(e,f,h):
    if e&h==e or f&h==f:
        m=f if e&h==e else e
        assert m&h!=m
        return ("point" if m&h else "empty",m&h)
    if not ((e|f)&h):return ("disjoint",0)
    for u in E:
        if u&h!=u:continue
        i,j=cop(u,e),cop(u,f)
        if i is not None and j is not None and len({i,j,h})==3:
            assert i&j==u and i&h==u and j&h==u
            return ("line",u)
    raise AssertionError((e,f,h))
print("two-skew plane upper certificates:",dict(Counter(
    witness(e,f,h)[0] for e,f in it.combinations(E,2) if cop(e,f) is None for h in H)))

# Orbit 7: 25 other line heights and nine marked-plane residuals
# are <=k by the checked LP bounds. The five other planes are each
# <=min(x,y,z)+k by applying the two-skew bound three times.
xx=sp.symbols("x y z",integer=True); m=sp.symbols("m",integer=True,positive=True)
def C2(t):return t*(t-1)/2
def C3(t):return t*(t-1)*(t-2)/6
for k in (0,1):
    a=sum(xx)+k
    p=sp.expand(C3(a-1)+sum(-C3(x)+(1-(a-x))*C2(x) for x in xx))
    print("orbit 7 k",k,"base P",sp.factor(p),
          "lower bound after x,y,z >= m=2+t:",
          sp.Poly(sp.expand((p.subs(dict.fromkeys(xx,m))-5*C3(m+k)).subs(m,m+2)),m).all_coeffs())

# Orbit 4 k=2, with no first-obstruction cuts. Enumerate the threshold
# sets of residuals at height two. Unselected residuals are in [0,1].
# In computing P the unselected heights never matter: raising a marked
# plane by one above the mark cancels, all other small binomials vanish.
e,f=40,192
M=E+H; flat={v:i for i,v in enumerate(fl)}; mi={v:i for i,v in enumerate(M)}
rising=np.array([[int(t&m==t) for t in (e,f)] for m in fl],dtype=np.int16)
cuts=set()
def save(terms):
    v=[0]*len(fl)
    for m,c in terms:v[flat[m]]+=c
    cuts.add(tuple(v))
for u in fl:
    for v in fl:
        if u==v or u&v!=u:continue
        mid=[m for m in E+H if m not in (u,v) and u&m==u and v&m==m]
        def extend(cand,used,ss):
            for j,m in enumerate(cand):
                if (m^u)&used:continue
                t=ss+(m,)
                save([(v,1),(u,len(t)-1)]+[(s,-1) for s in t])
                extend(cand[j+1:],used|(m^u),t)
        extend(mid,0,())
for l in E:
    save([(255,1),(l,2)]+[(h,-1) for h in H if h&l==l])
for h in H:
    for p in pts(h):save([(h,1)]+[(t,-1) for t in E if t&h==t and t>>p&1])
full=np.array(list(cuts),dtype=np.int16)
direc=full@rising
assert direc.min()>=0
# Gap cuts only help; include a-c_H>=3, with residual total two.
r=np.column_stack([2*full[:,-1],full[:,9:51],direc])
for h in H:
    rr=np.zeros(45,dtype=np.int16);rr[0]=-1;rr[1+mi[h]]=-1
    rr[-2:]=1-rising[flat[h]]
    r=np.vstack([r,rr])
r[:,1+mi[e]]=0;r[:,1+mi[f]]=0
r=np.unique(r,axis=0)
# Compress to cuts potentially nontrivial at x,y>=2, residuals in [0,2].
r=r[r[:,0]+2*r[:,-2:].sum(axis=1)+2*np.minimum(r[:,1:43],0).sum(axis=1)<0]
dirs,di=np.unique(r[:,-2:],axis=0,return_inverse=True)
rp=np.maximum(r[:,1:43],0); rn=np.minimum(r[:,1:43],0)
neutral=(di==np.flatnonzero((dirs==0).all(axis=1))[0])
un=[m for m in E if m not in (e,f)]
inc=np.array([[int(t&h==t) for h in H] for t in un],dtype=np.int16)
skew=np.array([[int(cop(t,m) is None) for m in (e,f)] for t in un],dtype=np.int16)
through=np.array([[int(h&m==m) for m in (e,f)] for h in H],dtype=np.int16)
stab=[]
for x,y,z in it.permutations(range(1,8),3):
    if x^y==z:continue
    for t in range(8):
        g=[t^(x if p&1 else 0)^(y if p&2 else 0)^(z if p&4 else 0) for p in range(8)]
        im=lambda m:sum(1<<g[p] for p in pts(m))
        if im(e)==e and im(f)==f:stab.append([H.index(im(h)) for h in H])
print("threshold cuts, neutral, directions, ordered stabilizer:",len(r),sum(neutral),dirs.tolist(),len(stab),flush=True)
count=Counter(); hist=Counter(); bad=[]; kept=[]
for bits in range(1<<14):
    b=np.array([(bits>>j)&1 for j in range(14)],dtype=np.int16)
    if any(tuple(b[p])>tuple(b) for p in stab):continue
    eligible=np.flatnonzero(inc@b==3)
    lower=np.zeros(42,dtype=np.int16);upper=np.ones(42,dtype=np.int16)
    lower[28:]=2*b;upper[28:]=1+b
    ids=np.array([mi[un[j]] for j in eligible],dtype=int)
    upper[ids]=2
    const=r[:,0]+rp@upper+rn@lower
    if const[neutral].min()<0:continue
    hist[len(ids)]+=1
    kept.append((bits,eligible,ids,const))
print("plane patterns after neutral cuts vs optional height-two lines:",sorted(hist.items()),
      "raw binary leaves",sum(v*2**j for j,v in hist.items()),flush=True)
for bits,eligible,ids,const in kept:
    ph=np.array([(bits>>j)&1 for j in range(14)],dtype=np.int16)@through
    def branch(j,c,ab,num,mask):
        if c[neutral].min()<0:return
        if j<len(ids):
            t=ids[j]
            branch(j+1,c-rp[:,t],ab,num,mask)
            branch(j+1,c+2*rn[:,t],ab+skew[eligible[j]],num+1,mask|(1<<int(eligible[j])))
            return
        count["neutral leaves"]+=1
        # Exact threshold polynomial P=xy-Ax-By+num. On a marked
        # plane residual 2 the extra loss is the height of its mark.
        # A height-two unmarked line requires all three plane residuals
        # to equal 2, so its contribution is 1 minus the skew marks.
        A,B=map(int,ab)
        if A+B<=2 and num>=0:return
        grouped=np.full(len(dirs),30000,dtype=np.int32)
        np.minimum.at(grouped,di,c)
        # WLOG x<=y, since the FULL labelled search permits swapping
        # the two marks. If x>=A+B then P>=0 for all y>=x.
        for x in range(2,A+B):
            l=x
            for (dx,dy),cc in zip(dirs,grouped):
                v=int(cc)+int(dx)*x
                if dy:l=max(l,-(v//int(dy)))
                elif v<0:break
            else:
                slope=x-B; constp=num-A*x
                if slope<0:l=max(l,constp//(-slope)+1)
                if slope*l+constp<0:
                    count["threshold leaves allowing P<0"]+=1
                    if len(bad)<16:bad.append((bits,mask,x,l,A,B,num,slope*l+constp))
                    return
    branch(0,const,ph,0,0)
print("orbit 4 k=2",dict(count),"sample unresolved (plane mask, unmarked-line mask, x,y,A,B,N,P)",bad)
```
