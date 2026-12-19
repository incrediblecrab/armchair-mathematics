```python
import itertools, math, time
from collections import defaultdict
from fractions import Fraction as Q
import numpy as np
from scipy import sparse
from scipy.optimize import linprog

# Feasibility rather than ratio optimization. For a proposed rational a,
# certify min_H (D-a*b)>=0. Use a minimum-l1 dual, pricing missing six-fiber
# columns exactly at the end. Every probability in this LP has mass <=1.
start=time.monotonic()
pc=int.bit_count
C=math.comb
def mask(it):return sum(1<<int(i) for i in it)
V=range(64);full=(1<<64)-1
inc=[mask(y for y in V if x&y not in (x,y)) for x in V]
lut=np.empty((8,256,720),np.uint64)
for j,p in enumerate(itertools.permutations(range(6))):
    f=[sum(1<<p[i] for i in range(6) if x>>i&1) for x in V]
    for k in range(8):
        v=[0]
        for x in f[8*k:8*k+8]:v += [a | (1<<x) for a in v]
        lut[k,:,j]=v
G=[];level={0}
while level:
    G.extend(sorted(level))
    nxt=set()
    for g in level:
        P=full;a=g
        while a:
            z=a&-a;a-=z;P&=inc[z.bit_length()-1]
        while P:
            z=P&-P;P-=z;nxt.add(g|z)
    Z=np.fromiter(nxt,dtype=np.uint64);level=set()
    for j in range(0,len(Z),256):
        a=Z[j:j+256];u=lut[0,(a&255).astype(int)].copy()
        for k in range(1,8):u|=lut[k,((a>>(8*k))&255).astype(int)]
        level.update(map(int,u.min(axis=1)))
assert len(G)==16353
G=np.array(G,np.uint64)
def pop(A):
    return np.unpackbits(A.copy().view(np.uint8).reshape(-1,8),axis=1).sum(axis=1).astype(np.int32)
size=pop(G)
# Features of five-faces: size distribution, rank support, full layers and
# almost-full layers. All features have identical marginals at equal outside
# popcount, regardless of which of the four outside coordinates was last.
face=[]
for bit in (0,1):
    ft=defaultdict(lambda:np.zeros(len(G),np.int8))
    for i in range(6):
        cnt=np.stack([pop(G&np.uint64(mask(y for y in V if (y>>i)&1==bit and pc(y)-bit==r)))
                      for r in range(6)])
        feature=[cnt.sum(axis=0),sum((cnt[r]>0)*(1<<r) for r in range(6))]
        feature+=list(cnt)
        for t,arr in enumerate(feature):
            for j in np.unique(arr):ft[t,int(j)]+=(arr==j)
    face.append(dict(ft))
fkeys=sorted(set(face[0])|set(face[1]))
for ft in face:
    for key in fkeys:ft.setdefault(key,np.zeros(len(G),np.int8))

# Root state (some member is contained in X, some member contains X,
# some member is disjoint from X, some member contains its complement,
# every NONEXTREME trace on X occurs). The last bit can force a union
# to shatter even if neither of its fibers shatters.
st={};hist={};pairs={}
for s in range(5):
    ct=defaultdict(lambda:np.zeros(len(G),np.int8))
    for x in V:
        if pc(x)!=s:continue
        z=63^x
        pred=[lambda a:a&x==a,lambda a:a&x==x,lambda a:not a&x,lambda a:a&z==z]
        flags=[(G&np.uint64(mask(a for a in V if f(a))))!=0 for f in pred]
        interior=np.ones(len(G),bool)
        for y in V:
            if y&~x==0 and y not in (0,x):
                interior &= (G&np.uint64(mask(a for a in V if a&x==y)))!=0
        sig=sum((1<<j)*v.astype(np.int8) for j,v in enumerate(flags+[interior]))
        for u in np.unique(sig):ct[int(u)]+=(sig==u)
    st[6,s]=sorted(ct)
    for u,a in ct.items():hist[s,u]=a
def enc(x,h,e,z,p):return x+2*h+4*e+8*z+16*p
def dec(q):return tuple((q>>i)&1 for i in range(5))
def term(q,s):
    x,h,e,z,p=dec(q);sh=h&e&p
    return sh+2*int(s==4 and sh and not (x or z))
for m in range(6,9):
    for s in range(5):st[m+1,s]=set()
    for s in range(5):
        ps=[]
        for a,b in itertools.product(st[m,s],repeat=2):
            x,h,e,z,p=dec(a);X,H,E,Z,P=dec(b)
            if x*H or e*Z:continue
            # Outside X: take the union of both trace families on X.
            poss=[1] if p or P else [0,1]
            O=[enc(x,h|H,e|E,Z,t) for t in poss]
            # Inside X: full trace needs the high fiber, empty the low.
            I=enc(x|X,H,e,z|Z,(p&h&P&E) if s else 1)
            if m==8:
                O=list(dict.fromkeys(term(q,s) for q in O));I=term(I,s+1)
            st[m+1,s].update(O)
            if s<4:st[m+1,s+1].add(I)
            ps.append((a,b,O,I))
        pairs[m,s]=ps
    for s in range(5):st[m+1,s]=sorted(st[m+1,s])

n=0;roots={};rr=[];cc=[];dd=[];rhs=[]
def new():
    global n
    n+=1;return n-1
def root(m,k,s,q):
    key=m,k,s,q
    if key not in roots:roots[key]=new()
    return roots[key]
def eq(items,b=0):
    i=len(rhs);rhs.append(b)
    for j,w in items:
        if w:rr.append(i);cc.append(j);dd.append(w)
for m in range(6,9):
    for k in range(9-m):
        for s in range(5):
            out=[defaultdict(list) for _ in range(4)]
            for a,b,O,I in pairs[m,s]:
                j=new();out[0][a].append(j);out[1][b].append(j)
                if len(O)==1:out[2][O[0]].append(j)
                else:
                    ys=[new() for q in O]
                    eq([(y,1) for y in ys]+[(j,-1)])
                    for y,q in zip(ys,O):out[2][q].append(y)
                if s<4:out[3][I].append(j)
            for i,(mm,kk,ss) in enumerate(((m,k,s),(m,k+1,s),(m+1,k,s),(m+1,k,s+1))):
                if ss>4:continue
                for q in st[mm,ss]:eq([(d,1) for d in out[i][q]]+[(root(mm,kk,ss,q),-1)])

hk=sorted(hist)
A=np.column_stack([size]+[hist[h] for h in hk]+[ft[key] for ft in face for key in fkeys])
A=np.unique(A,axis=0)
N=len(A);base=[]
for k in range(4):
    ids=np.arange(n,n+N);n+=N;base.append(ids)
    eq([(j,1) for j in ids],1)
    for i,(s,q) in enumerate(hk):
        a=A[:,1+i]
        eq([(ids[j],int(a[j])) for j in np.flatnonzero(a)]+[(root(6,k,s,q),-C(6,s))])
for k in range(3):
    for i in range(len(fkeys)):
        u=A[:,1+len(hk)+len(fkeys)+i];v=A[:,1+len(hk)+i]
        eq([(base[k][j],int(u[j])) for j in np.flatnonzero(u)]+
           [(base[k+1][j],-int(v[j])) for j in np.flatnonzero(v)])
M=sparse.coo_matrix((np.array(dd,np.int32),(rr,cc)),shape=(len(rhs),n)).tocsc()
rhs=np.array(rhs,np.int32)
c0=np.zeros(n,np.int64);marks=np.zeros(n,np.int64)
for s,w in enumerate((252,224,189,144,84)):
    for q in st[9,s]:
        c0[root(9,0,s,q)]=C(9,s)*w*(q&1)
        if q&2:marks[root(9,0,s,q)]=126
for k,ids in enumerate(base):c0[ids]=-252*C(3,k)*A[:,0]
print("orbit classes",N,"root and face LP",M.shape,M.nnz,"setup",round(time.monotonic()-start,1),flush=True)

keep=np.ones(n,bool)
for ids in base:keep[ids]=(A[:,0]<=1)|(A[:,0]>=19)
# Include complete layers and rank-pure fibers near full.
for k,ids in enumerate(base):
    for r in range(7):
        a=np.uint64(mask(x for x in V if pc(x)==r))
        j=np.flatnonzero(G==a)[0]
        row=np.array([size[j]]+[hist[h][j] for h in hk]+[ft[key][j] for ft in face for key in fkeys])
        keep[ids[np.flatnonzero(np.all(A==row,axis=1))]]=True
rng=np.random.default_rng(413)
def certify(target,deadline):
    a=Q(target);c=c0*a.denominator-marks*a.numerator
    # In y^+-y^- form: minimize l1 subject to objective >=0 and every
    # generated reduced-cost inequality. Scale units by 252 for conditioning.
    for it in range(60):
        rem=deadline-time.monotonic()
        if rem<2:return False
        mat=sparse.vstack((M[:,keep].T,sparse.csr_matrix(-rhs[None,:])),format="csr")
        lp=sparse.hstack((mat,-mat),format="csr")
        res=linprog(np.ones(lp.shape[1]),A_ub=lp,b_ub=np.r_[c[keep]/252.,0.],
                    bounds=(0,None),method="highs-ds",options={"time_limit":rem})
        if not res.success:print("target",str(a),res.message,flush=True);return False
        y=(res.x[:len(rhs)]-res.x[len(rhs):])*252
        gap=M.T@y-c
        print("a",str(a),"iteration",it,"columns",int(keep.sum()),"max pricing gap",round(gap.max(),7),
              "seconds",round(time.monotonic()-start,1),flush=True)
        if gap.max()<1e-5:
            den=10**7
            Y=np.rint(y*den).astype(np.int64)
            assert max(map(abs,map(int,Y)))*max(1000,int(abs(M).sum(axis=0).max()))<2**62
            v=M.T@Y-den*c
            # Within each base block masses sum to 1; other event
            # probabilities are individually <=1 for a genuine family.
            loss=sum(map(int,np.maximum(v[:base[0][0]],0)))
            loss+=sum(max(0,int(v[ids].max())) for ids in base)
            low=Q(int(rhs.astype(np.int64)@Y)-loss,den)
            print("exact lower bound on integer",a.denominator,"D -",a.numerator,"b:",low,
                  "CERTIFIED" if low>-1 else "insufficient",flush=True)
            return low>-1
        for ids in base:
            bad=ids[(gap[ids]>1e-6)&~keep[ids]]
            if len(bad):
                add=np.r_[bad[np.argsort(gap[bad])[-70:]],rng.choice(bad,min(30,len(bad)),replace=False)]
                keep[add]=True
    return False
for a,deadline in [(Q(42,5),start+90),(16,start+185),(18,start+280)]:
    if not certify(a,deadline):break
```
