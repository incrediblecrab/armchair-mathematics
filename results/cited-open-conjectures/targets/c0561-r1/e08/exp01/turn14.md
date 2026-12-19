```python
import itertools, math, time
from collections import defaultdict
from fractions import Fraction as Q
import numpy as np
from scipy import sparse
from scipy.optimize import linprog

# Universal t test: track exactly how many facets of the root complement
# are uncovered. The outside-coordinate update is exact; the inside update
# couples two sets of holes by the possible sizes of their intersection.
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
face=[]
for bit in (0,1):
    ft=defaultdict(lambda:np.zeros(len(G),np.int8))
    for i in range(6):
        cnt=np.stack([pop(G&np.uint64(mask(y for y in V if ((y>>i)&1)==bit and pc(y)-bit==r)))
                      for r in range(6)])
        feature=[cnt.sum(axis=0),sum((cnt[r]>0)*(1<<r) for r in range(6))]+list(cnt)
        for t,arr in enumerate(feature):
            for j in np.unique(arr):ft[t,int(j)]+=(arr==j)
    face.append(dict(ft))
fk=sorted(set(face[0])|set(face[1]))
for ft in face:
    for key in fk:ft.setdefault(key,np.zeros(len(G),np.int8))

def state(m,s,l,h,e,z,p,d):
    if m==9:
        sh=int(h and e and p)
        return sh+2*int(s==4 and sh and d>0)
    return int(l)+2*int(h)+4*int(e)+8*int(z)+16*int(p)+32*(int(d) if s>=m-5 else 0)
def dec(q):return tuple((q>>i)&1 for i in range(5))+(q//32,)
down=G.copy();up=G.copy()
for i in range(6):
    hi=np.uint64(mask(x for x in V if x>>i&1))
    down|=(down&hi)>>(1<<i);up|=(up&~hi)<<(1<<i)
st={};hist={};pairs={}
for s in range(5):
    ct=defaultdict(lambda:np.zeros(len(G),np.int8))
    for x in V:
        if pc(x)!=s:continue
        z=63^x
        p=np.ones(len(G),bool)
        for y in V:
            if y&~x==0 and y not in (0,x):
                p &= (G&np.uint64(mask(a for a in V if a&x==y)))!=0
        sig=((up>>x)&1)+2*((down>>x)&1)+4*((up>>z)&1)+8*((down>>z)&1)+16*p.astype(np.uint64)
        if s:
            d=sum((((down>>(z^(1<<i)))&1)==0).astype(np.uint64) for i in range(6) if z>>i&1)
            sig+=32*d
        for u in np.unique(sig):ct[int(u)]+=(sig==u)
    st[6,s]=sorted(ct)
    for u,a in ct.items():hist[s,u]=a
for m in range(6,9):
    for s in range(5):st[m+1,s]=set()
    for s in range(5):
        ps=[];c=m-s;tracked=s>=m-5
        for a,b in itertools.product(st[m,s],repeat=2):
            l,h,e,z,p,d=dec(a);L,H,E,Z,P,D=dec(b)
            if l*H or e*Z:continue
            # A proper low member inside the complement is forbidden from
            # every high member, hence some high complement facet is uncovered.
            if tracked and e and not z and D==0:continue
            O=sorted({state(m+1,s,l,h|H,e|E,Z,v,D+int(not(z or Z)))
                      for v in ([1] if p or P else [0,1])})
            I=[]
            if s<4:
                ds=range(max(0,d+D-c),min(d,D)+1) if tracked else [0]
                I=sorted({state(m+1,s+1,l|L,H,e,z|Z,(p&h&P&E) if s else 1,j) for j in ds})
            ps.append((a,b,O,I));st[m+1,s].update(O)
            if s<4:st[m+1,s+1].update(I)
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
                for pos,opts in ((2,O),(3,I)):
                    if len(opts)==1:out[pos][opts[0]].append(j)
                    elif opts:
                        ys=[new() for q in opts]
                        eq([(y,1) for y in ys]+[(j,-1)])
                        for y,q in zip(ys,opts):out[pos][q].append(y)
            for i,(mm,kk,ss) in enumerate(((m,k,s),(m,k+1,s),(m+1,k,s),(m+1,k,s+1))):
                if ss>4:continue
                for q in st[mm,ss]:eq([(d,1) for d in out[i][q]]+[(root(mm,kk,ss,q),-1)])
hk=sorted(hist)
AA=np.column_stack([size]+[hist[h] for h in hk]+[ft[key] for ft in face for key in fk])
A,ix=np.unique(AA,axis=0,return_inverse=True)
N=len(A);base=[]
for k in range(4):
    ids=np.arange(n,n+N);n+=N;base.append(ids)
    eq([(j,1) for j in ids],1)
    for i,(s,q) in enumerate(hk):
        a=A[:,1+i]
        eq([(ids[j],int(a[j])) for j in np.flatnonzero(a)]+[(root(6,k,s,q),-C(6,s))])
for k in range(3):
    for i in range(len(fk)):
        u=A[:,1+len(hk)+len(fk)+i];v=A[:,1+len(hk)+i]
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
print("state counts",[[len(st[m,s]) for s in range(5)] for m in range(6,10)],
      "LP",M.shape,M.nnz,"setup",round(time.monotonic()-start,1),flush=True)

keep=np.ones(n,bool)
for ids in base:
    keep[ids]=(A[:,0]<=1)|(A[:,0]>=19)
    for r in range(7):
        g=np.uint64(mask(x for x in V if pc(x)==r))
        j=np.flatnonzero(G==g)[0]
        keep[ids[ix[j]]]=True
rng=np.random.default_rng(413)
def certify(a,deadline):
    a=Q(a);c=c0*a.denominator-marks*a.numerator
    for it in range(60):
        rem=deadline-time.monotonic()
        if rem<2:return "timeout"
        mat=sparse.vstack((M[:,keep].T,sparse.csr_matrix(-rhs[None,:])),format="csr")
        lp=sparse.hstack((mat,-mat),format="csr")
        res=linprog(np.ones(lp.shape[1]),A_ub=lp,b_ub=np.r_[c[keep]/252.,0.],
                    bounds=(0,None),method="highs-ds",options={"time_limit":rem})
        if not res.success:print("target",str(a),res.message,flush=True);return "infeasible" if res.status==2 else "timeout"
        y=(res.x[:len(rhs)]-res.x[len(rhs):])*252
        gap=M.T@y-c
        print("t coefficient",str(a),"iteration",it,"columns",int(keep.sum()),"max pricing gap",round(gap.max(),7),
              "seconds",round(time.monotonic()-start,1),flush=True)
        if gap.max()<1e-5:
            den=10**7
            Y=np.rint(y*den).astype(np.int64)
            assert max(map(abs,map(int,Y)))*max(1000,int(abs(M).sum(axis=0).max()))<2**62
            v=M.T@Y-den*c
            loss=sum(map(int,np.maximum(v[:base[0][0]],0)))+sum(max(0,int(v[ids].max())) for ids in base)
            low=Q(int(rhs.astype(np.int64)@Y)-loss,den)
            print("exact lower bound on integer",a.denominator,"D -",a.numerator,"t:",low,
                  "CERTIFIED" if low>-1 else "insufficient",flush=True)
            return "yes" if low>-1 else "rounding"
        for ids in base:
            bad=ids[(gap[ids]>1e-6)&~keep[ids]]
            if len(bad):
                add=np.r_[bad[np.argsort(gap[bad])[-70:]],rng.choice(bad,min(30,len(bad)),replace=False)]
                keep[add]=True
    return "timeout"
for a in (24,18,14,10,6):
    ans=certify(a,start+278)
    if ans!="infeasible":break
```
