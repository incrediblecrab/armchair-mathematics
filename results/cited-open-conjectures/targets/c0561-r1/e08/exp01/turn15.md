```python
import itertools, math, time
from collections import defaultdict
from fractions import Fraction as Q
import numpy as np
from scipy import sparse
from scipy.optimize import linprog

# Eliminate joint-distribution variables. Four potentials for each one-point
# lift are constrained directly on every possible child/parent state tuple.
start=time.monotonic()
pc=int.bit_count
C=math.comb
def mask(it):return sum(1<<int(i) for i in it)
V=range(64);full=(1<<64)-1
inc=[mask(y for y in V if x&y not in (x,y)) for x in V]
def canon_tool(n):
    w=(1<<n)//8;perms=list(itertools.permutations(range(n)))
    lut=np.empty((w,256,len(perms)),np.uint64)
    for j,p in enumerate(perms):
        f=[sum(1<<p[i] for i in range(n) if x>>i&1) for x in range(1<<n)]
        for k in range(w):
            a=[0]
            for x in f[8*k:8*k+8]:a += [v | (1<<x) for v in a]
            lut[k,:,j]=a
    def canon(xs):
        a=np.array(xs,np.uint64);ans=np.empty(len(a),np.uint64)
        for j in range(0,len(a),256):
            b=a[j:j+256];u=lut[0,(b&255).astype(int)].copy()
            for k in range(1,w):u |= lut[k,((b>>(8*k))&255).astype(int)]
            ans[j:j+256]=u.min(axis=1)
        return ans
    return canon
can=canon_tool(6);can5=canon_tool(5)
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
    level=set(map(int,can(list(nxt))))
assert len(G)==16353
G=np.array(G,np.uint64);N=len(G)
size=np.array([pc(int(g)) for g in G],int)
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
def enc(m,s,l,h,e,z,p,d):
    if m==9:
        sh=int(h and e and p)
        return sh+2*int(s==4 and sh and d>0)
    return int(l)+2*int(h)+4*int(e)+8*int(z)+16*int(p)+32*(int(d) if s>=m-5 else 0)
def dec(q):return tuple((q>>i)&1 for i in range(5))+(q//32,)
st={};hist={};pairs={}
for s in range(5):
    ct=defaultdict(lambda:np.zeros(N,np.int8))
    for x in V:
        if pc(x)!=s:continue
        z=63^x;p=np.ones(N,bool)
        for y in V:
            if y&~x==0 and y not in (0,x):
                p &= (G&np.uint64(mask(a for a in V if a&x==y)))!=0
        sig=((up>>x)&1)+2*((down>>x)&1)+4*((up>>z)&1)+8*((down>>z)&1)+16*p.astype(np.uint64)
        if s:
            d=sum((((down>>(z^(1<<i)))&1)==0).astype(np.int32) for i in range(6) if z>>i&1)
            sig+=32*((d>0).astype(np.uint64)+(d==6-s))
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
            do=2 if D==2 and add else int(bool(D or add))
            os=sorted({enc(m+1,s,l,h|H,e|E,Z,v,do) for v in ([1] if p or P else [0,1])})
            if not d or not D:ds=[0]
            elif d==2 or D==2:ds=[min(d,D)]
            else:ds=[0,1]
            ins=sorted({enc(m+1,s+1,l|L,H,e,z|Z,(p&h&P&E) if s else 1,j) for j in ds}) if s<4 else [-1]
            for o,i in itertools.product(os,ins):ps.append((a,b,o,i))
            st[m+1,s].update(os)
            if s<4:st[m+1,s+1].update(ins)
        pairs[m,s]=ps
    for s in range(5):st[m+1,s]=sorted(st[m+1,s])

nv=0
def new(n=1):
    global nv
    i=nv;nv+=n;return i
rootterms=defaultdict(list)
groups=[];r=[];cc=[];dd=[];b0=[];bt=[];fixed=[]
def row(terms,c=0,t=0):
    i=len(b0);b0.append(c);bt.append(t)
    for j,w in terms:r.append(i);cc.append(j);dd.append(w)
for m in range(6,9):
    for k in range(9-m):
        for s in range(5):
            tabs=[]
            for mm,kk,ss in ((m,k,s),(m,k+1,s),(m+1,k,s),(m+1,k,s+1)):
                tab={}
                if ss<=4:
                    for q in st[mm,ss]:
                        tab[q]=new()
                        rootterms[mm,kk,ss,q].append((tab[q],-1))
                tabs.append(tab)
            j0=len(b0)
            for vals in pairs[m,s]:
                row([(tab[q],1) for tab,q in zip(tabs,vals) if q>=0])
            groups.append((j0,len(b0),"lift"))
hk=sorted(hist);norm=[new() for k in range(4)]
fp=[new(len(V5)) for k in range(3)]
seeds=[]
for k in range(4):
    hp=new(len(hk))
    for j,(s,q) in enumerate(hk):
        rootterms[6,k,s,q].append((hp+j,-C(6,s)))
    blocks=[np.ones((N,1),np.int8),np.column_stack([hist[h] for h in hk])]
    colids=[norm[k]]+list(range(hp,hp+len(hk)))
    if k:
        blocks.append(-face[0]);colids+=list(range(fp[k-1],fp[k-1]+len(V5)))
    if k<3:
        blocks.append(face[1]);colids+=list(range(fp[k],fp[k]+len(V5)))
    mm=sparse.coo_matrix(np.column_stack(blocks))
    j0=len(b0)
    r.extend(mm.row+j0);cc.extend(np.array(colids)[mm.col]);dd.extend(mm.data)
    b0.extend(-252*C(3,k)*size);bt.extend([0]*N)
    groups.append((j0,len(b0),"base"))
    seed=(size<=1)|(size>=19)
    for rank in range(7):
        lay=np.uint64(mask(x for x in V if pc(x)==rank))
        seed|=((G&~lay)==0)&(size>=pc(int(lay))-2)
    seeds.extend(j0+np.flatnonzero(seed))
for m in range(6,10):
    for k in range(10-m):
        for s in range(5):
            i0=len(b0)
            for q in st[m,s]:
                c=C(9,s)*(252,224,189,144,84)[s]*(q&1) if m==9 else 0
                t=126 if m==9 and q&2 else 0
                row(rootterms[m,k,s,q],c,t)
            fixed.extend(range(i0,len(b0)))
            groups.append((i0,len(b0),"root"))
objrow=len(b0);row([(j,-1) for j in norm]);fixed.append(objrow)
M=sparse.coo_matrix((np.array(dd,np.int32),(r,cc)),shape=(len(b0),nv)).tocsr()
b0=np.array(b0,np.int64);bt=np.array(bt,np.int64)
print("compressed potential system",M.shape,M.nnz,"setup",round(time.monotonic()-start,1),flush=True)
rng=np.random.default_rng(550)
keep=np.zeros(len(b0),bool);keep[fixed]=True;keep[seeds]=True
for a,b,tag in groups:
    if tag=="lift":keep[rng.choice(np.arange(a,b),min(35,b-a),replace=False)]=True
def certify(target,deadline):
    target=Q(target);b=b0*target.denominator-bt*target.numerator
    for it in range(100):
        rem=deadline-time.monotonic()
        if rem<2:return "timeout"
        mat=M[keep]
        res=linprog(np.ones(2*nv),A_ub=sparse.hstack((mat,-mat),format="csr"),b_ub=b[keep]/252.,
                    bounds=(0,None),method="highs-ds",options={"time_limit":rem})
        if not res.success:
            print("coefficient",target,res.message,flush=True)
            return "infeasible" if res.status==2 else "timeout"
        y=(res.x[:nv]-res.x[nv:])*252
        gap=M@y-b
        print("coefficient",str(target),"iteration",it,"rows",int(keep.sum()),"max gap",round(gap.max(),7),
              "seconds",round(time.monotonic()-start,1),flush=True)
        if gap.max()<1e-5:
            den=10**7;Y=np.rint(y*den).astype(np.int64)
            assert max(map(abs,map(int,Y)))*max(1000,int(abs(M).sum(axis=1).max()))<2**62
            v=M@Y-b*den
            loss=sum(max(0,int(v[a:e].max())) for a,e,_ in groups)
            low=Q(sum(int(Y[j]) for j in norm)-loss,den)
            print("exact lower bound on",target.denominator,"D -",target.numerator,"t",low,
                  "CERTIFIED" if low>-1 else "insufficient",flush=True)
            return "yes" if low>-1 else "rounding"
        for a,e,tag in groups:
            bad=a+np.flatnonzero((gap[a:e]>1e-7)&~keep[a:e])
            if len(bad):
                n=35 if tag=="lift" else 80
                keep[bad[np.argsort(gap[bad])[-n:]]]=True
                keep[rng.choice(bad,min(n//2,len(bad)),replace=False)]=True
    return "timeout"
for a in (24,20,16,12,8):
    ans=certify(a,start+278)
    if ans!="infeasible":break
```
