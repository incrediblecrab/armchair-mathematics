```python
# Condition on a genuinely missing two-point trace. Keep the two marked
# coordinates in the outside block of a 6+3 split; randomize only the
# third outside coordinate. Check the resulting certificates with integers.
import numpy as np
from itertools import permutations, product
from math import comb, lcm
from fractions import Fraction
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, csr_matrix, vstack

def cells(n,x):
    return [sum(1<<a for a in range(1<<n) if (a&x)==t)
            for t in range(1<<n) if (t&x)==t]
def pairs():
    dn=[sum(1<<a for a in range(32) if a&b==a) for b in range(32)]
    up=[sum(1<<a for a in range(32) if a&b==b) for b in range(32)]
    fs=[]
    def visit(rem,f,d,u):
        fs.append((f,d,u))
        while rem:
            b=rem&-rem;rem-=b;i=b.bit_length()-1
            visit(rem&~(dn[i]|up[i]),f|b,d|dn[i],u|up[i])
    visit(2**32-1,0,0,0)
    mp=[[sum(1<<p[j] for j in range(5) if a>>j&1) for a in range(32)]
        for p in permutations(range(5))]
    seen=set();rows=[]
    for f,d,u in fs:
        if f in seen:continue
        aa=[a for a in range(32) if f>>a&1]
        seen.update(sum(1<<m[a] for a in aa) for m in mp)
        rows.extend((f|(z<<32), d|dz|(dz<<32),u|((u|uz)<<32))
                    for z,dz,uz in fs if not z&u)
    return np.array(rows,dtype=np.uint64).T
H,D,U=pairs()
# Complementation lets us compute the six-point profile tables only at
# outside ranks 0 and 1, even though the final coefficients are not symmetric.
profiles={}
for k in (0,1):
    keys=[('v',j) for j in range(7)]
    keys += [(s,l,r,b) for s in range(4) for l in range(k+1) for r in range(4-k)
             for b in range(1+int((s+k==4 and not r) or (s+3-k==4 and not l)))]
    M=np.zeros((len(H),len(keys)),np.int8)
    for x in range(64):
        s=x.bit_count();mem=((H>>np.uint64(x))&np.uint64(1)).astype(np.int8)
        M[:,s]+=mem
        if s>3:continue
        sh=np.ones(len(H),bool);L=sh.copy();R=np.full(len(H),3,np.int8)
        for c in cells(6,x):
            m=np.uint64(c); sh&=(H&m)!=0; L&=(~D&m)!=0
            v=~U&m;v1=v&(v-np.uint64(1));v2=v1&(v1-np.uint64(1))
            R=np.minimum(R,(v!=0).astype(np.int8)+(v1!=0)+(v2!=0))
        f=mem if s+k==4 else (((H>>np.uint64(63^x))&np.uint64(1)).astype(np.int8)
                                if s+3-k==4 else np.zeros(len(H),np.int8))
        for j,key in enumerate(keys[7:],7):
            a,l,r,b=key
            if a==s:M[:,j]-=(sh&(k*L==l)&(np.minimum(3-k,R)==r)&(f==b))
    _,ix=np.unique(M.view(np.dtype((np.void,len(keys)))).ravel(),return_index=True)
    profiles[k]=keys,csr_matrix(M[ix].astype(np.int64))
print("six-point profile rows",[m.shape for _,m in profiles.values()],flush=True)

def test(missing):
    # The other extreme trace is obtained by complement, the other mixed
    # trace by swapping the two marked coordinates.
    us=[u for u in range(8) if u&3!=missing]
    ids={}
    def var(key):
        if key not in ids:ids[key]=len(ids)
        return ids[key]
    def a(u,s,l,r,b):return var(('a',u,s,l,r,b))
    def v(u,j):return var(('v',u,j))
    def g(s,y):return var(('g',s,y))
    def q(s,y):return var(('q',s,y))
    lam=var(('lambda',))
    O=[];eq=[]; rhs=[]
    def terms(*pairs):
        d={}
        for i,k in pairs:d[i]=d.get(i,0)+k
        return d
    blocks=[]
    for u in us:
        k=u.bit_count();rev=k>=2
        keys,local=profiles[min(k,3-k)]
        cols=[]
        for key in keys:
            if key[0]=='v':
                j=key[1];cols.append(v(u,6-j if rev else j));continue
            s,l,r,b=key
            if rev:l,r=r,l
            i=a(u,s,l,r,b);cols.append(i)
            for ll,rr in ((l-1,r),(l,r-1)):
                if min(ll,rr)>=0:O.append(terms((i,1),(a(u,s,ll,rr,b),-1)))
        blocks.append((local,cols))
    C=[cells(3,y) for y in range(8)]
    for sel in range(1<<len(us)):
        P=[u for j,u in enumerate(us) if sel>>j&1]
        p=sum(1<<u for u in P)
        sh=[y for y in range(8) if all(p&m for m in C[y])]
        l={};r={}
        for u in sorted(P):l[u]=max((l[z]+1 for z in P if z!=u and z&u==z),default=0)
        for u in sorted(P,reverse=True):r[u]=max((r[z]+1 for z in P if z!=u and z&u==u),default=0)
        for s in range(4):
            flags=[]
            z=[(g(s,y),-1) for y in sh if s+y.bit_count()<=4]
            for u in P:
                k=u.bit_count();i=a(u,s,l[u],r[u],0);z.append((i,1))
                if (s+k==4 and not r[u]) or (s+3-k==4 and not l[u]):
                    y=u if s+k==4 else 7^u
                    flags.append((i,a(u,s,l[u],r[u],1),y))
            for bs in product((0,1),repeat=len(flags)):
                e=list(z);owned=set()
                for b,(i,j,y) in zip(bs,flags):
                    if b:
                        e.extend([(i,-1),(j,1)])
                        if y in sh:owned.add(y)
                O.append(terms(*e,*[(q(s,y),-1) for y in owned]))
    # Rank-dependent member rewards have mean one over the seven choices
    # of the unmarked outside coordinate, for every allowed member.
    for y in range(4):
        if y==missing:continue
        for r in range(8):
            z=[]
            if r<7:z.append((v(y,r),7-r))
            if r:z.append((v(y|4,r-1),r))
            eq.append(terms(*z));rhs.append(7)
    weights=(252,224,189,144,84)
    shapes=[(y,r) for y in range(3) for r in range(5-y.bit_count())]
    # Normalized shattered counts h_{y,r}/C(7,r) decrease on this poset.
    # A nonnegative multiple of child-parent can be added to an upper
    # envelope, and its sum against these normalized counts is <=0.
    flow={z:[] for z in shapes}
    for y,r in shapes:
        parents=([(y,r-1)] if r else [])+[(0,r)]*int(y!=0)
        for parent in parents:
            i=var(('flow',parent,(y,r)))
            flow[y,r].append((i,-1));flow[parent].append((i,1))
    ub=[0]*len(O)
    for y,r in shapes:
        rank=r+y.bit_count();weight=comb(7,r)
        for counted in range(1+int(rank==4)):
            z=list(flow[y,r])
            # Scale g,q,v,a in units of 1, but lambda in units of 1/252.
            for s,Y,mult in ((r,y,7-r),(r-1,y|4,r)):
                if mult and 0<=s<=3:
                    z.append((g(s,Y),36*mult*weight))
                    if rank==4 and not counted:z.append((q(s,Y),36*mult*weight))
            if counted:z.append((lam,weight))
            O.append(terms(*z));ub.append(weight*weights[rank])
    n=len(ids)
    def matrix(rows):
        rr=[];cc=[];dd=[]
        for j,d in enumerate(rows):
            for i,w in d.items():
                if w:rr.append(j);cc.append(i);dd.append(w)
        return coo_matrix((dd,(rr,cc)),shape=(len(rows),n),dtype=np.int64).tocsr()
    I=[]
    for local,cols in blocks:
        sp=local.tocoo()
        I.append(coo_matrix((sp.data,(sp.row,np.array(cols)[sp.col])),
                            shape=(sp.shape[0],n),dtype=np.int64).tocsr())
    I=vstack(I,format='csr');O=matrix(O);E=matrix(eq)
    obj=np.zeros(n);obj[lam]=-1
    bd=[None]*n
    for key,i in ids.items():
        bd[i]=((-8,8) if key[0] in ('a','v') else
               (0,50000) if key[0]=='flow' else (0,252) if key[0]=='lambda' else (0,8))
    active=np.empty(0,np.int64)
    for step in range(80):
        sol=linprog(obj,A_ub=vstack([O,I[active]]),b_ub=np.r_[ub,np.zeros(len(active))],
                    A_eq=E,b_eq=rhs,bounds=bd,method='highs',options={'time_limit':15})
        if not sol.success:
            print("missing",missing,"no primal certificate",sol.message,flush=True);return
        resid=I@sol.x;bad=np.flatnonzero(resid>1e-7)
        if not len(bad):break
        active=np.union1d(active,bad[np.argsort(resid[bad])[-150:]])
    else:print("cut limit",missing);return
    f=[Fraction(float(x)).limit_denominator(100000) for x in sol.x]
    den=lcm(*(x.denominator for x in f));iv=[int(x*den) for x in f]
    def err(M,b):
        return [sum(int(v)*iv[i] for v,i in zip(M.data[p:t],M.indices[p:t]))-int(z)*den
                for p,t,z in zip(M.indptr,M.indptr[1:],b)]
    exact=(max(err(I,np.zeros(I.shape[0],int))),max(err(O,ub)),
           max(map(abs,err(E,rhs))),all(a<=x<=b for x,(a,b) in zip(f,bd)))
    print("missing",missing,"outside, inside, active",O.shape[0],I.shape[0],len(active),
          "lambda / target 42",f[lam],"denominator",den,"exact residuals",exact,flush=True)
for missing in (0,1):test(missing)
```
