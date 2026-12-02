```python
# Seek an exact local certificate covering all witness branches at once.
# LP only proposes coefficients; the final checks use integers.
import numpy as np
from itertools import permutations, product
from math import comb, lcm
from fractions import Fraction
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, vstack

def cells(n,x):
    return [sum(1<<a for a in range(1<<n) if a&x==t)
            for t in range(1<<n) if t&x==t]

def pairs():
    dn=[sum(1<<a for a in range(32) if a&b==a) for b in range(32)]
    up=[sum(1<<a for a in range(32) if a&b==b) for b in range(32)]
    fs=[]
    def visit(rem,f,d,u):
        fs.append((f,d,u))
        while rem:
            bit=rem&-rem; rem-=bit; a=bit.bit_length()-1
            visit(rem&~(dn[a]|up[a]),f|bit,d|dn[a],u|up[a])
    visit(2**32-1,0,0,0)
    maps=[[sum(1<<p[i] for i in range(5) if a>>i&1) for a in range(32)]
          for p in permutations(range(5))]
    seen=set(); chunks=[]
    for f,d,u in fs:
        if f in seen: continue
        members=[a for a in range(32) if f>>a&1]
        seen.update(sum(1<<m[a] for a in members) for m in maps)
        chunks.append(np.array([(f|(z<<32), d|dz|(dz<<32), u|((u|uz)<<32),
                                 len(members)+z.bit_count()) for z,dz,uz in fs if not z&u],
                               dtype=np.uint64))
    return np.concatenate(chunks)

keys=[]
def var(*key):
    keys.append(key); return len(keys)-1
ai={}
for s in range(4):
    for k in (0,1):
        for L in range(k+1):
            for R in range(4-k):
                for flag in range(1+int((s+k==4 and R==0) or (s+3-k==4 and L==0))+0):
                    ai[s,k,L,R,flag]=var('a',s,k,L,R,flag)
g={(s,t):var('g',s,t) for s in range(4) for t in range(4) if s+t<=4}
q={s:var('q',s) for s in (1,2,3)}
nv=len(keys)
def unit():
    return np.zeros(nv,dtype=np.int16)
def av(s,k,l,r,f):
    if k>=2: k,l,r=3-k,r,l
    return ai[s,k,l,r,f]

# For each six-point H record the LOCAL inequality |H| <= sum a(s,k,L,R,flag).
arr=pairs(); H,D,U=arr[:,0],arr[:,1],arr[:,2]
M=np.zeros((2,len(H),len(ai)),np.int8)
idx=np.arange(len(H))
for x in range(64):
    s=x.bit_count()
    if s>3: continue
    sh=np.ones(len(H),bool)
    L=sh.copy()
    R=np.full(len(H),3,np.int8)
    for mc in cells(6,x):
        m=np.uint64(mc); sh &= (H&m)!=0
        L &= (~D&m)!=0
        v=~U&m
        v1=v & (v-np.uint64(1))
        v2=v1 & (v1-np.uint64(1))
        R=np.minimum(R,(v!=0).astype(np.int8)+(v1!=0)+(v2!=0))
    for k in (0,1):
        l=L.astype(np.int8)*k; r=np.minimum(R,3-k)
        f=((H>>np.uint64(x if s+k==4 else 63^x)) & np.uint64(1)).astype(np.int8)
        if s+k!=4 and s+3-k!=4: f[:]=0
        table=np.full((2,4,2),-1)
        for (z,j,v,w,b),i in ai.items():
            if (z,j)==(s,k): table[v,w,b]=i
        sel=table[l[sh],r[sh],f[sh]]
        assert (sel>=0).all()
        M[k,idx[sh],sel]+=1
N=np.tile(arr[:,3].astype(np.int8),2)
M=M.reshape(-1,len(ai))
# Rows and size stay together in the exact compression.
Z=np.unique(np.column_stack((M,N)),axis=0)
M=csr_matrix(Z[:,:-1].astype(np.float64)); N=Z[:,-1].astype(int)
print("distinct inside tests",len(N),flush=True)

# Every flag on a maximal/minimal pattern is tried independently, even if not realizable.
out=set()
cs=[cells(3,x) for x in range(8)]
for p in range(256):
    us=[u for u in range(8) if p>>u&1]
    sh=[y for y in range(8) if all(p&m for m in cs[y])]
    l={}; r={}
    for u in us: l[u]=max((l[v]+1 for v in us if v!=u and v&u==v),default=0)
    for u in us[::-1]: r[u]=max((r[v]+1 for v in us if v!=u and v&u==u),default=0)
    for s in range(4):
        base=unit()
        for y in sh:
            if (s,y.bit_count()) in g: base[g[s,y.bit_count()]]-=1
        flags=[]
        for u in us:
            k=u.bit_count()
            i=av(s,k,l[u],r[u],0); base[i]+=1
            if (s+k==4 and r[u]==0) or (s+3-k==4 and l[u]==0):
                flags.append((i,av(s,k,l[u],r[u],1),u if s+k==4 else 7^u))
        for bs in product(range(2),repeat=len(flags)):
            row=base.copy(); owned=set()
            for b,(i,j,y) in zip(bs,flags):
                if b:
                    row[i]-=1; row[j]+=1
                    if y in sh: owned.add(y)
            if owned: row[q[s]]-=len(owned)
            out.add(tuple(row))
# a must not increase when a chain length increases.
for (s,k,l,r,f),i in ai.items():
    for ll,rr in ((l-1,r),(l,r-1)):
        j=ai.get((s,k,ll,rr,f))
        if j is not None:
            row=unit();row[i]=1;row[j]=-1;out.add(tuple(row))
O=csr_matrix(np.array(sorted(out),dtype=float))
eq=[]; rhs=[1,8,27,48,42]
for rank in range(5):
    row=unit()
    for (s,t),i in g.items():
        if s+t==rank:
            w=comb(6,s)*comb(3,t)
            row[i]=w
            if rank==4: row[q[s]]=w
    eq.append(row)
E=np.array(eq)
obj=unit()
for s,i in q.items(): obj[i]=-comb(6,s)*comb(3,4-s)
I=csr_matrix((M.data,M.indices,M.indptr),shape=(len(N),nv))
active=np.unique([0,len(N)-1,int(np.argmax(N))])
print("outside and monotonicity tests",O.shape[0],"unknowns",nv,flush=True)
for it in range(200):
    fit=linprog(obj,A_ub=vstack([O,-I[active]]),b_ub=np.r_[np.zeros(O.shape[0]),-N[active]],
                A_eq=E,b_eq=rhs,bounds=[(-2,2)]*len(ai)+[(0,2)]*(nv-len(ai)),method="highs")
    assert fit.success,fit.message
    v=fit.x; viol=N-I@v; bad=np.flatnonzero(viol>1e-7)
    if not len(bad): break
    ids=bad[np.argsort(viol[bad])[-70:]]
    active=np.union1d(active,ids)
else: raise RuntimeError("cut limit")
print("best certified-form saving, target 21:",-fit.fun,"iterations",it+1,flush=True)
fr=[Fraction(float(x)).limit_denominator(100000) for x in v]
den=lcm(*(x.denominator for x in fr))
ip=[int(x*den) for x in fr]
def sparse_max(mat,coef,b):
    mx=None
    for j in range(mat.shape[0]):
        a,z=mat.indptr[j:j+2]
        val=sum(int(w)*coef[i] for w,i in zip(mat.data[a:z],mat.indices[a:z]))-int(b[j])*den
        mx=val if mx is None else max(mx,val)
    return mx
om=sparse_max(O,ip,[0]*O.shape[0])
im=sparse_max(-I,ip,-N)
eqok=all(sum(int(w)*v for w,v in zip(row,ip))==t*den for row,t in zip(E,rhs))
print("exact denominator",den,"outside/inside max residuals",om,im,"rank equalities",eqok)
print("attained saving",sum(-int(w)*a for w,a in zip(obj,fr)))
for kind in ('g','q','a'):
    print(kind,[(key[1:],str(a)) for key,a in zip(keys,fr) if key[0]==kind])
```
