```python
# Allow a member's charge in a 6+3 split to depend on its two ranks.
# The average charge of every individual nine-point mask is exactly one.
# Check the resulting LP certificate in integer arithmetic.
import numpy as np
from itertools import permutations, product
from math import comb, lcm
from fractions import Fraction
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, vstack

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
        chunks.append(np.array([(f|(z<<32), d|dz|(dz<<32), u|((u|uz)<<32))
                                 for z,dz,uz in fs if not z&u],dtype=np.uint64))
    return np.concatenate(chunks)

keys=[]
def var(*key):
    keys.append(key); return len(keys)-1
ai={}
for s in range(5):
    for k in (0,1):
        for l in range(k+1):
            for r in range(4-k):
                for f in range(1+int((s+k==4 and r==0) or (s+3-k==4 and l==0))):
                    ai[s,k,l,r,f]=var('a',s,k,l,r,f)
reward={(k,i):var('v',k,i) for k in (0,1) for i in range(7)}
nin=len(keys)
g={(s,t):var('g',s,t) for s in range(5) for t in range(4) if s+t<=4}
q={s:var('q',s) for s in range(1,5)}
nv=len(keys)
def av(s,k,l,r,f):
    if k>=2: k,l,r=3-k,r,l
    return ai[s,k,l,r,f]
def rw(k,i):
    return reward[(3-k,6-i) if k>=2 else (k,i)]

H,D,U=pairs().T
M=np.zeros((2,len(H),nin),np.int8)
idx=np.arange(len(H))
for x in range(64):
    s=x.bit_count()
    mem=((H>>np.uint64(x))&np.uint64(1)).astype(np.int8)
    for k in (0,1):
        M[k,:,rw(k,s)]+=mem
    if s>4: continue
    sh=np.ones(len(H),bool); L=sh.copy()
    R=np.full(len(H),3,np.int8)
    for mc in cells(6,x):
        m=np.uint64(mc); sh &= (H&m)!=0
        L &= (~D&m)!=0
        v=~U&m; v1=v & (v-np.uint64(1)); v2=v1 & (v1-np.uint64(1))
        R=np.minimum(R,(v!=0).astype(np.int8)+(v1!=0)+(v2!=0))
    for k in (0,1):
        l=L.astype(np.int8)*k; r=np.minimum(R,3-k)
        f=mem if s+k==4 else (((H>>np.uint64(63^x))&np.uint64(1)).astype(np.int8)
                                 if s+3-k==4 else np.zeros(len(H),np.int8))
        table=np.full((2,4,2),-1)
        for (z,j,v,w,b),i in ai.items():
            if (z,j)==(s,k): table[v,w,b]=i
        sel=table[l[sh],r[sh],f[sh]]
        assert (sel>=0).all()
        M[k,idx[sh],sel]-=1
# Hash exact rows as fixed-width byte strings instead of sorting by all columns.
raw=np.ascontiguousarray(M.reshape(-1,nin))
_,ix=np.unique(raw.view(np.dtype((np.void,nin))).ravel(),return_index=True)
I=csr_matrix(raw[ix].astype(float))
I=csr_matrix((I.data,I.indices,I.indptr),shape=(len(ix),nv))
del raw,M
print("distinct inside inequalities",I.shape[0],flush=True)

out=set()
cs=[cells(3,x) for x in range(8)]
for p in range(256):
    us=[u for u in range(8) if p>>u&1]
    sh=[y for y in range(8) if all(p&m for m in cs[y])]
    l={}; r={}
    for u in us: l[u]=max((l[v]+1 for v in us if v!=u and v&u==v),default=0)
    for u in us[::-1]: r[u]=max((r[v]+1 for v in us if v!=u and v&u==u),default=0)
    for s in range(5):
        row=np.zeros(nv,np.int16); flags=[]
        for y in sh:
            if (s,y.bit_count()) in g: row[g[s,y.bit_count()]]-=1
        for u in us:
            k=u.bit_count(); i=av(s,k,l[u],r[u],0); row[i]+=1
            if (s+k==4 and r[u]==0) or (s+3-k==4 and l[u]==0):
                flags.append((i,av(s,k,l[u],r[u],1),u if s+k==4 else 7^u))
        for bs in product(range(2),repeat=len(flags)):
            z=row.copy(); owned=set()
            for b,(i,j,y) in zip(bs,flags):
                if b:
                    z[i]-=1; z[j]+=1
                    if y in sh: owned.add(y)
            if owned: z[q[s]]-=len(owned)
            out.add(z.tobytes())
for (s,k,l,r,f),i in ai.items():
    for ll,rr in ((l-1,r),(l,r-1)):
        j=ai.get((s,k,ll,rr,f))
        if j is not None:
            row=np.zeros(nv,np.int16);row[i]=1;row[j]=-1;out.add(row.tobytes())
O=csr_matrix(np.frombuffer(b''.join(sorted(out)),np.int16).reshape(-1,nv).astype(float))
E=np.zeros((10,nv),int)
rhs=np.array([1,8,27,48,42]+[comb(9,r) for r in range(5)])
obj=np.zeros(nv,int)
for (s,t),i in g.items():
    w=comb(6,s)*comb(3,t); E[s+t,i]=w
    if s+t==4: E[4,q[s]]=w; obj[q[s]]=-w
for r in range(5):
    for k in range(min(r,3)+1):
        E[5+r,rw(k,r-k)]+=comb(3,k)*comb(6,r-k)
active=np.empty(0,int)
for it in range(150):
    fit=linprog(obj,A_ub=vstack([O,I[active]]),b_ub=np.zeros(O.shape[0]+len(active)),
                A_eq=E,b_eq=rhs,bounds=[(-20,20)]*nin+[(0,20)]*(nv-nin),method="highs")
    assert fit.success,fit.message
    residual=I@fit.x; bad=np.flatnonzero(residual>1e-7)
    if not len(bad): break
    active=np.union1d(active,bad[np.argsort(residual[bad])[-150:]])
else: raise RuntimeError("cut limit")
v=[Fraction(float(x)).limit_denominator(100000) for x in fit.x]
den=lcm(*(x.denominator for x in v)); iv=[int(x*den) for x in v]
def exactmax(mat):
    return max(sum(int(w)*iv[i] for w,i in zip(mat.data[a:z],mat.indices[a:z]))
               for a,z in zip(mat.indptr,mat.indptr[1:]))
print("iterations",it+1,"active",len(active),"outside",O.shape[0],"den",den)
print("exact residuals",exactmax(I),exactmax(O),
      max(abs(sum(int(w)*a for w,a in zip(row,iv))-int(t)*den) for row,t in zip(E,rhs)))
print("saving / target 21:",sum(-int(w)*a for w,a in zip(obj,v)))
print("scale-252 coefficient of b:",2*sum(-int(w)*a for w,a in zip(obj,v)))
for kind in ('g','q','v','a'):
    print(kind,[(key[1:],str(a)) for key,a in zip(keys,v) if key[0]==kind])
```
