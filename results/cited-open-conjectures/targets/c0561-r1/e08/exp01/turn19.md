```python
import itertools, math, time
from collections import defaultdict
from fractions import Fraction
import numpy as np
from scipy import sparse
try:
    from highspy import Highs
except ImportError:
    from scipy.optimize._highspy._core import _Highs as Highs

# Strengthen the universal t certificate using a distinguished point of the
# root complement. Conditional on the parent state, this point is uniform
# over the complement: if a facet is missing, it hits one with probability
# at least 1/(m-s). This is a joint-state constraint, not just t <= 5u.
start=time.monotonic()
pc=int.bit_count
C=math.comb
def mask(it):return sum(1<<int(i) for i in it)
def canonicalizer(n):
    w=(1<<n)//8;perms=list(itertools.permutations(range(n)))
    lut=np.empty((w,256,len(perms)),np.uint64)
    for j,p in enumerate(perms):
        f=[sum(1<<p[i] for i in range(n) if x>>i&1) for x in range(1<<n)]
        for k in range(w):
            a=[0]
            for x in f[8*k:8*k+8]:a += [v|(1<<x) for v in a]
            lut[k,:,j]=a
    def canon(xs):
        a=np.array(xs,np.uint64);ans=np.empty(len(a),np.uint64)
        for j in range(0,len(a),256):
            b=a[j:j+256];u=lut[0,(b&255).astype(int)].copy()
            for k in range(1,w):u|=lut[k,((b>>(8*k))&255).astype(int)]
            ans[j:j+256]=u.min(axis=1)
        return ans
    return canon
can=canonicalizer(6);can5=canonicalizer(5)
V=range(64);full=(1<<64)-1
inc=[mask(y for y in V if x&y not in (x,y)) for x in V]
gs=[];level={0}
while level:
    gs.extend(sorted(level))
    nxt=set()
    for g in level:
        P=full;a=g
        while a:
            z=a&-a;a-=z;P&=inc[z.bit_length()-1]
        while P:
            z=P&-P;P-=z;nxt.add(g|z)
    level=set(map(int,can(list(nxt))))
assert len(gs)==16353
G=np.array(gs,np.uint64);N=len(G)
size=np.array(list(map(pc,gs)),np.int32)
face=[]
for bit in (0,1):
    arr=[]
    for i in range(6):
        g=np.zeros(N,np.uint64)
        for x in range(32):
            low=x&((1<<i)-1)
            y=low|((x^low)<<1)|(bit<<i)
            g|=((G>>y)&1)<<x
        arr.append(can5(g))
    face.append(np.array(arr))
V5=sorted(set(map(int,np.concatenate(face,axis=None))));assert len(V5)==210
face=[np.array([(a==z).sum(axis=0) for z in V5],np.int8).T for a in face]
down=G.copy();up=G.copy()
for i in range(6):
    hi=np.uint64(mask(x for x in V if x>>i&1))
    down|=(down&hi)>>(1<<i);up|=(up&~hi)<<(1<<i)

# The six bits are: member below X, above X, below complement, above
# complement, all proper nonempty traces, at least one uncovered facet.
def enc(m,s,l,h,e,z,p,d):
    return int(l)+2*int(h)+4*int(e)+8*int(z)+16*int(p)+32*int(d and s>=m-5)
def dec(q):return tuple((q>>i)&1 for i in range(6))
st={};hist={};pairs={}
for s in range(5):
    ct=defaultdict(lambda:np.zeros(N,np.int8))
    for x in V:
        if pc(x)!=s:continue
        z=63^x;p=np.ones(N,bool)
        for y in V:
            if not y&~x and y not in (0,x):
                p&=(G&np.uint64(mask(a for a in V if a&x==y)))!=0
        sig=((up>>x)&1)+2*((down>>x)&1)+4*((up>>z)&1)+8*((down>>z)&1)+16*p.astype(np.uint64)
        if s:
            d=np.logical_or.reduce([((down>>(z^(1<<i)))&1)==0 for i in range(6) if z>>i&1])
            sig+=32*d.astype(np.uint64)
        for u in np.unique(sig):ct[int(u)]+=(sig==u)
    st[6,s]=sorted(ct)
    for u,a in ct.items():hist[s,u]=a
for m in range(6,9):
    for s in range(5):st[m+1,s]=set()
    for s in range(5):
        ps=[];tracked=s>=m-5
        for a,b in itertools.product(st[m,s],repeat=2):
            l,h,e,z,p,d=dec(a);L,H,E,Z,P,D=dec(b)
            if l*H or e*Z or (tracked and e and not z and not D):continue
            add=int(not(z or Z))
            O={enc(m+1,s,l,h|H,e|E,Z,v,D or add) for v in ([1] if p or P else [0,1])}
            I={enc(m+1,s+1,l|L,H,e,z|Z,(p&h&P&E) if s else 1,j)
               for j in ([0,1] if d and D else [0])} if s<4 else {-1}
            ps.extend((a,b,o,i) for o,i in itertools.product(sorted(O),sorted(I)))
            st[m+1,s].update(O)
            if s<4:st[m+1,s+1].update(I)
        pairs[m,s]=ps
    for s in range(5):st[m+1,s]=sorted(st[m+1,s])

nv=0
def new(n=1):
    global nv
    i=nv;nv+=n;return i
rootterms=defaultdict(list);nonpositive=[]
groups=[];r=[];cc=[];dd=[];b0=[];bt=[];fixed=[]
def row(terms,c=0,t=0):
    i=len(b0);b0.append(c);bt.append(t)
    for j,w in terms:
        if w:r.append(i);cc.append(j);dd.append(w)
for m in range(6,9):
    for k in range(9-m):
        for s in range(5):
            tabs=[]
            for mm,kk,ss in ((m,k,s),(m,k+1,s),(m+1,k,s),(m+1,k,s+1)):
                tab={}
                if ss<=4:
                    for q in st[mm,ss]:
                        tab[q]=new();rootterms[mm,kk,ss,q].append((tab[q],-1))
                tabs.append(tab)
            price={}
            if s>=m+1-5:
                for q in st[m+1,s]:
                    if q&32:
                        # E[1_parent=q*(1-c*hit)] <= 0. A nonpositive
                        # multiplier gives a valid lower-bound dual term.
                        price[q]=new();nonpositive.append(price[q])
            j0=len(b0)
            for vals in pairs[m,s]:
                a,b,o,i=vals
                extra=[]
                if o in price:
                    hit=int(not((a|b)&8))
                    extra=[(price[o],1-(m+1-s)*hit)]
                row([(tab[q],1) for tab,q in zip(tabs,vals) if q>=0]+extra)
            groups.append((j0,len(b0),"lift"))

# X and its complement see the same four containment indicators, with the
# halves exchanged. Impose their whole joint law whenever both ranks exist.
for m in range(6,10):
    for k in range(10-m):
        for s in range(5):
            t=m-s
            if t>4 or s>t:continue
            def swap(q):return (q&3)*4+((q>>2)&3)
            for v in range(16):
                w=swap(v)
                if s==t and v>=w:continue
                j=new()
                for q in st[m,s]:
                    if q%16==v:rootterms[m,k,s,q].append((j,1))
                for q in st[m,t]:
                    if q%16==w:rootterms[m,k,t,q].append((j,-1))
hk=sorted(hist);norm=[new() for k in range(4)]
fp=[new(len(V5)) for k in range(3)]
seeds=[]
for k in range(4):
    hp=new(len(hk))
    for j,(s,q) in enumerate(hk):rootterms[6,k,s,q].append((hp+j,-C(6,s)))
    blocks=[np.ones((N,1),np.int8),np.column_stack([hist[h] for h in hk])]
    colids=[norm[k]]+list(range(hp,hp+len(hk)))
    if k:
        blocks.append(-face[0]);colids+=list(range(fp[k-1],fp[k-1]+len(V5)))
    if k<3:
        blocks.append(face[1]);colids+=list(range(fp[k],fp[k]+len(V5)))
    mm=sparse.coo_matrix(np.column_stack(blocks))
    j0=len(b0);r.extend(mm.row+j0);cc.extend(np.array(colids)[mm.col]);dd.extend(mm.data)
    b0.extend(-252*C(3,k)*size);bt.extend([0]*N)
    groups.append((j0,len(b0),"base"))
    seed=(size<=1)|(size>=19)
    for rank in range(7):
        lay=np.uint64(mask(x for x in V if pc(x)==rank))
        seed|=((G&~lay)==0)&(size>=pc(int(lay))-3)
    seeds.extend(j0+np.flatnonzero(seed))
for m in range(6,10):
    for k in range(10-m):
        for s in range(5):
            j0=len(b0)
            for q in st[m,s]:
                sh=int((q&22)==22)
                c=C(9,s)*(252,224,189,144,84)[s]*sh if m==9 else 0
                t=126 if m==9 and s==4 and sh and q&32 else 0
                row(rootterms[m,k,s,q],c,t)
            fixed.extend(range(j0,len(b0)));groups.append((j0,len(b0),"root"))
obj=len(b0);row([(j,-1) for j in norm]);fixed.append(obj)
M=sparse.coo_matrix((np.array(dd,np.int32),(r,cc)),shape=(len(b0),nv)).tocsr()
b0=np.array(b0,np.int64);bt=np.array(bt,np.int64)
print("complement-conditioned LP",M.shape,"nonpositive facet prices",len(nonpositive),flush=True)

H=Highs()
for key,val in [("output_flag",False),("presolve","off"),("solver","simplex"),("simplex_strategy",1)]:
    H.setOptionValue(key,val)
inf=1e30
ub=np.full(2*nv,inf);ub[nonpositive]=0
H.addCols(2*nv,np.ones(2*nv),np.zeros(2*nv),ub,0,
          np.zeros(2*nv+1,np.int32),np.zeros(0,np.int32),np.zeros(0))
rng=np.random.default_rng(550)
rownum=np.full(len(b0),-1,int)
def add(ids,target):
    ids=np.unique(np.array(ids,int));ids=ids[rownum[ids]<0]
    if not len(ids):return
    mat=M[ids];mat=sparse.hstack((mat,-mat),format="csr",dtype=float)
    u=(b0[ids]-target*bt[ids]+0.25*(ids==obj))/252.
    j=H.getNumRow()
    H.addRows(len(ids),np.full(len(ids),-inf),u,mat.nnz,mat.indptr,mat.indices,mat.data)
    rownum[ids]=np.arange(j,j+len(ids))
seed=list(fixed)+seeds
for a,e,tag in groups:
    if tag=="lift":seed.extend(rng.choice(np.arange(a,e),min(55,e-a),replace=False))
add(seed,14)
for target in (14,16,18,20,22,24):
    for i in np.flatnonzero(bt):H.changeRowBounds(int(rownum[i]),-inf,(b0[i]-target*bt[i])/252.)
    ok=False
    for it in range(120):
        rem=278+start-time.monotonic()
        if rem<2:break
        H.setOptionValue("time_limit",float(rem))
        H.run()
        status=H.modelStatusToString(H.getModelStatus())
        if status!="Optimal":
            print(target,status,"not certified",flush=True);break
        a=np.array(H.getSolution().col_value);y=252*(a[:nv]-a[nv:])
        gap=M@y-b0+target*bt;gap[obj]-=0.25
        if it%6==0 or gap.max()<1e-5:
            print("coefficient",target,"iteration",it,"active",H.getNumRow(),"max gap",round(gap.max(),7),
                  "seconds",round(time.monotonic()-start,1),flush=True)
        if gap.max()<1e-5:
            den=10**7;Y=np.rint(y*den).astype(np.int64)
            Y[nonpositive]=np.minimum(Y[nonpositive],0)
            assert max(map(abs,map(int,Y)))*max(1000,int(abs(M).sum(axis=1).max()))<2**62
            v=M@Y-(b0-target*bt)*den
            loss=sum(max(0,int(v[a:e].max())) for a,e,_ in groups)
            low=Fraction(sum(int(Y[j]) for j in norm)-loss,den)
            ok=low>-1
            print("integer-verified D -",target,"t >=",low,"CERTIFIED" if ok else "insufficient",flush=True)
            break
        ids=[]
        for a,e,tag in groups:
            bad=a+np.flatnonzero((gap[a:e]>1e-7)&(rownum[a:e]<0))
            if len(bad):
                n=24 if tag=="lift" else 60
                ids.extend(bad[np.argsort(gap[bad])[-n:]])
                ids.extend(rng.choice(bad,min(n//2,len(bad)),replace=False))
        if not ids:break
        add(ids,target)
    if not ok:break
```
