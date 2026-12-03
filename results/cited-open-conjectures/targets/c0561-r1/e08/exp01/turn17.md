```python
import itertools, math, time
from collections import defaultdict
from fractions import Fraction as Q
import numpy as np
from scipy import sparse
try:
    from highspy import Highs
except ImportError:
    from scipy.optimize._highspy._core import _Highs as Highs

# Condition on the occupied ranks before making the six-plus-three split.
# The possible six-fiber orbits and all subsequent state spaces then depend
# on the outside popcount. Test the two middle ranks together, not just
# uniform families. Optimize each charge, pricing omitted rows after each LP.
start=time.monotonic()
pc=int.bit_count
C=math.comb
def mask(it):return sum(1<<int(i) for i in it)
def canon_tool(n):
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
can=canon_tool(6);can5=canon_tool(5)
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
six={}
for x in V:
    s=pc(x)
    if s>4:continue
    z=63^x;p=np.ones(N,bool)
    for y in V:
        if not y&~x and y not in (0,x):
            p&=(G&np.uint64(mask(a for a in V if a&x==y)))!=0
    sig=((up>>x)&1)+2*((down>>x)&1)+4*((up>>z)&1)+8*((down>>z)&1)+16*p.astype(np.uint64)
    d=sum((((down>>(z^(1<<i)))&1)==0).astype(np.int32) for i in range(6) if z>>i&1)
    six[x]=sig.astype(np.int16)+32*d

def system(mode,ranks):
    def enc(m,s,l,h,e,z,p,d):
        if m==9:
            sh=int(h and e and p)
            return sh+2*int(s==4 and sh and ((not l and not z) if mode=="b" else d>0))
        return int(l)+2*int(h)+4*int(e)+8*int(z)+16*int(p)+32*(int(d) if mode=="t" and s>=m-5 else 0)
    def dec(q):return tuple((q>>i)&1 for i in range(5))+(q//32,)
    st={};hist={};pairs={};allowed=[]
    for k in range(4):
        lay=np.uint64(mask(y for y in V if k+pc(y) in ranks))
        ids=np.flatnonzero((G&~lay)==0);allowed.append(ids)
        for s in range(5):
            arr=np.column_stack([six[x][ids] for x in six if pc(x)==s])
            if mode=="b" or s<1:arr%=32
            st[6,k,s]=sorted(map(int,np.unique(arr)))
            for q in st[6,k,s]:hist[k,s,q]=(arr==q).sum(axis=1)
    for m in range(6,9):
        for k in range(9-m):
            for s in range(5):st[m+1,k,s]=set()
            for s in range(5):
                ps=[];tracked=mode=="t" and s>=m-5
                for a,b in itertools.product(st[m,k,s],st[m,k+1,s]):
                    l,h,e,z,p,d=dec(a);L,H,E,Z,P,D=dec(b)
                    if l*H or e*Z or (tracked and e and not z and not D):continue
                    O={enc(m+1,s,l,h|H,e|E,Z,v,D+int(not(z or Z)))
                       for v in ([1] if p or P else [0,1])}
                    ds=range(max(0,d+D-(m-s)),min(d,D)+1) if tracked else [0]
                    I={enc(m+1,s+1,l|L,H,e,z|Z,(p&h&P&E) if s else 1,j) for j in ds} if s<4 else {-1}
                    ps.extend((a,b,o,i) for o,i in itertools.product(sorted(O),sorted(I)))
                    st[m+1,k,s].update(O)
                    if s<4:st[m+1,k,s+1].update(I)
                pairs[m,k,s]=ps
            for s in range(5):st[m+1,k,s]=sorted(st[m+1,k,s])
    nv=0
    def new(n=1):
        nonlocal nv
        i=nv;nv+=n;return i
    rootterms=defaultdict(list)
    groups=[];r=[];cc=[];dd=[];b0=[];fixed=[]
    charge=new()
    def row(terms,c=0):
        i=len(b0);b0.append(c)
        for j,w in terms:r.append(i);cc.append(j);dd.append(w)
    for m in range(6,9):
        for k in range(9-m):
            for s in range(5):
                tabs=[]
                for mm,kk,ss in ((m,k,s),(m,k+1,s),(m+1,k,s),(m+1,k,s+1)):
                    tab={}
                    if ss<=4:
                        for q in st[mm,kk,ss]:
                            tab[q]=new();rootterms[mm,kk,ss,q].append((tab[q],-1))
                    tabs.append(tab)
                j0=len(b0)
                for vals in pairs[m,k,s]:row([(tab[q],1) for tab,q in zip(tabs,vals) if q>=0])
                groups.append((j0,len(b0),"lift"))
    norm=[new() for k in range(4)]
    fp=[new(len(V5)) for k in range(3)]
    seeds=[]
    for k,ids in enumerate(allowed):
        hk=sorted((s,q) for kk,s,q in hist if kk==k)
        hp=new(len(hk))
        for j,(s,q) in enumerate(hk):rootterms[6,k,s,q].append((hp+j,-C(6,s)))
        blocks=[np.ones((len(ids),1),np.int8),np.column_stack([hist[k,s,q] for s,q in hk])]
        colids=[norm[k]]+list(range(hp,hp+len(hk)))
        if k:
            blocks.append(-face[0][ids]);colids+=list(range(fp[k-1],fp[k-1]+len(V5)))
        if k<3:
            blocks.append(face[1][ids]);colids+=list(range(fp[k],fp[k]+len(V5)))
        mm=sparse.coo_matrix(np.column_stack(blocks))
        j0=len(b0);r.extend(mm.row+j0);cc.extend(np.array(colids)[mm.col]);dd.extend(mm.data)
        b0.extend(-252*C(3,k)*size[ids])
        groups.append((j0,len(b0),"base"))
        seed=(size[ids]<=1)|(size[ids]>=19)
        for rank in range(7):
            lay=np.uint64(mask(x for x in V if pc(x)==rank))
            seed|=((G[ids]&~lay)==0)&(size[ids]>=pc(int(lay))-3)
        seeds.extend(j0+np.flatnonzero(seed))
    for (m,k,s),qs in sorted(st.items()):
        j0=len(b0)
        for q in qs:
            c=C(9,s)*(252,224,189,144,84)[s]*(q&1) if m==9 else 0
            row(rootterms[m,k,s,q]+([(charge,126)] if m==9 and q&2 else []),c)
        fixed.extend(range(j0,len(b0)));groups.append((j0,len(b0),"root"))
    objrow=len(b0);row([(j,-1) for j in norm]);fixed.append(objrow)
    M=sparse.coo_matrix((np.array(dd,np.int32),(r,cc)),shape=(len(b0),nv)).tocsr()
    print(mode,sorted(ranks),"base orbit counts",list(map(len,allowed)),"matrix",M.shape,flush=True)
    return M,np.array(b0,np.int64),np.array(norm),charge,objrow,groups,fixed+seeds

def test(mode,ranks,targets,deadline):
    M,b,norm,ch,obj,groups,seed=system(mode,ranks)
    nv=M.shape[1];rng=np.random.default_rng(550)
    H=Highs()
    for k,v in [("output_flag",False),("presolve","off"),("solver","simplex"),("simplex_strategy",1)]:
        H.setOptionValue(k,v)
    inf=1e30
    # Free potentials, with a large explicit bound to avoid unbounded
    # intermediate row-generation problems. Bounds are not used in verification.
    H.addCols(nv,np.zeros(nv),np.full(nv,-300.),np.full(nv,300.),0,
              np.zeros(nv+1,np.int32),np.zeros(0,np.int32),np.zeros(0))
    active=np.zeros(len(b),bool)
    def add(ids):
        ids=np.unique(np.array(ids,int));ids=ids[~active[ids]]
        if not len(ids):return
        active[ids]=True
        mat=M[ids].astype(float)
        H.addRows(len(ids),np.full(len(ids),-inf),(b[ids]+0.125*(ids==obj))/252.,
                  mat.nnz,mat.indptr,mat.indices,mat.data)
    for a,e,tag in groups:
        if tag=="lift":seed.extend(rng.choice(np.arange(a,e),min(35,e-a),replace=False))
    add(seed)
    for target in targets:
        H.changeColBounds(ch,target/252.,target/252.)
        for it in range(180):
            rem=deadline-time.monotonic()
            if rem<=1:return
            H.setOptionValue("time_limit",float(rem))
            H.run()
            status=H.modelStatusToString(H.getModelStatus())
            if status!="Optimal":
                print(mode,target,status,"not certified",flush=True);return
            y=np.array(H.getSolution().col_value)*252
            gap=M@y-b
            gap[obj]-=0.125
            if it%10==0 or gap.max()<1e-5:
                print(mode,target,it,int(active.sum()),round(gap.max(),5),round(time.monotonic()-start,1),flush=True)
            if gap.max()<1e-5:
                den=10**7;Y=np.rint(y*den).astype(np.int64);Y[ch]=target*den
                assert max(map(abs,map(int,Y)))*int(abs(M).sum(axis=1).max())+den*max(abs(b))<2**62
                v=M@Y-b*den
                loss=sum(max(0,int(v[a:e].max())) for a,e,_ in groups)
                low=Q(sum(int(Y[j]) for j in norm)-loss,den)
                print("exact lower bound D -",target,mode,low,
                      "CERTIFIED" if low>-1 else "insufficient",flush=True)
                break
            idx=[]
            for a,e,tag in groups:
                bad=a+np.flatnonzero((gap[a:e]>1e-7)&~active[a:e])
                if len(bad):
                    n=24 if tag=="lift" else 60
                    idx.extend(bad[np.argsort(gap[bad])[-n:]])
                    idx.extend(rng.choice(bad,min(n//2,len(bad)),replace=False))
            if not idx:return
            add(idx)
test("b",{4,5},[24,30,36,42],start+90)
test("t",{4,5},[18,21,24,28,32],start+279)
```
