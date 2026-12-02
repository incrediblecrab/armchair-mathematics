```python
# Exact finite-certificate search using a 5+4 split. A four-set owned by
# both possible fibers earns its ownership credit only once.
import itertools as it
import numpy as np
from math import comb,lcm
from fractions import Fraction
from scipy.optimize import linprog
from scipy.sparse import coo_matrix,vstack

keys={}
def var(k):
    if k not in keys: keys[k]=len(keys)
    return keys[k]
def add(row,i,w=1):
    row[i]=row.get(i,0)+w
def canon(s,k,l,r,typ):
    a=(k,l,r,typ)
    b=(4-k,r,l,{'a':'a','f':'e','e':'f'}[typ])
    return var((s,)+min(a,b))
def aa(s,k,l,r,f,e):
    z=[canon(s,k,l,r,'a')]
    if f: z.append(canon(s,k,l,r,'f'))
    if e: z.append(canon(s,k,l,r,'e'))
    return z
def cells(n,x):
    return [sum(1<<a for a in range(1<<n) if a&x==t)
            for t in range(1<<n) if t&x==t]
def flags(s,k,l,r):
    return (s+k==4 and not r, s+4-k==4 and not l)
def smat(rows,nv):
    rr=[];cc=[];dd=[]
    for j,row in enumerate(rows):
        for i,v in row.items():
            if v: rr.append(j);cc.append(i);dd.append(v)
    return coo_matrix((dd,(rr,cc)),shape=(len(rows),nv),dtype=np.int32).tocsr()
O=[]
for s,k in it.product(range(4),range(5)):
    for l,r in it.product(range(k+1),range(5-k)):
        F,E=flags(s,k,l,r)
        for f,e in it.product(range(int(F)+1),range(int(E)+1)):
            for ll,rr in ((l-1,r),(l,r-1)):
                if min(ll,rr)<0: continue
                z={}
                for i in aa(s,k,l,r,f,e): add(z,i)
                for i in aa(s,k,ll,rr,f,e): add(z,i,-1)
                O.append(z)
g={(s,t):var(('g',s,t)) for s,t in it.product(range(4),range(5)) if s+t<=4}
q={s:var(('q',s)) for s in range(4)}
dn=[sum(1<<a for a in range(32) if a&b==a) for b in range(32)]
up=[sum(1<<a for a in range(32) if a&b==b) for b in range(32)]
fs=[]
def enum(rem,h,d,u):
    fs.append((h,d,u))
    while rem:
        bit=rem&-rem; rem-=bit; i=bit.bit_length()-1
        enum(rem&~(dn[i]|up[i]),h|bit,d|dn[i],u|up[i])
enum(2**32-1,0,0,0)
def maps(n):
    return [[sum(1<<p[j] for j in range(n) if x>>j&1) for x in range(1<<n)]
            for p in it.permutations(range(n))]
def orbit(f,mp):
    m=[i for i in range(len(mp[0])) if f>>i&1]
    return {sum(1<<p[i] for i in m) for p in mp}
I=[];rhsI=[];seen=set();mp=maps(5);cx=[cells(5,x) for x in range(32)]
for h,d,u in fs:
    if h in seen: continue
    seen.update(orbit(h,mp))
    for k in range(3):
        row={}
        for x,C in enumerate(cx):
            s=x.bit_count()
            if s>3 or not all(h&m for m in C): continue
            l=min(k,min((m&~d).bit_count() for m in C))
            r=min(4-k,min((m&~u).bit_count() for m in C))
            f=(s+k==4 and bool(h>>x&1))
            e=(s+4-k==4 and bool(h>>(31^x)&1))
            assert (not f or r==0) and (not e or l==0)
            for i in aa(s,k,l,r,f,e): add(row,i,-1)
        I.append(row); rhsI.append(-h.bit_count())
print("inside",len(fs),len(I),flush=True)

# For fixed P, choices of membership flags can be grouped by the outside
# four-set part y they own. Potential gains for distinct y add independently.
seen=set();mp=maps(4);cx=[cells(4,x) for x in range(16)]
Qaux={}
numP=0
for p in range(65536):
    if p in seen:continue
    seen.update(orbit(p,mp));numP+=1
    us=[u for u in range(16) if p>>u&1]
    sh={y for y,C in enumerate(cx) if all(p&m for m in C)}
    l={};r={}
    for u in us: l[u]=max((1+l[v] for v in us if v!=u and v&u==v),default=0)
    for u in us[::-1]: r[u]=max((1+r[v] for v in us if v!=u and v&u==u),default=0)
    for s in range(4):
        row={};opts={}
        for y in sh:
            if (s,y.bit_count()) in g:add(row,g[s,y.bit_count()],-1)
        for u in us:
            k=u.bit_count()
            add(row,canon(s,k,l[u],r[u],'a'))
            f,e=flags(s,k,l[u],r[u])
            if f: opts.setdefault(u,[]).append(canon(s,k,l[u],r[u],'f'))
            if e: opts.setdefault(15^u,[]).append(canon(s,k,l[u],r[u],'e'))
        for y,ops in opts.items():
            qi=q[s] if y in sh else -1
            key=(tuple(sorted(ops)),qi)
            if key not in Qaux:
                j=Qaux[key]=var(('max',key))
                for bits in it.product((0,1),repeat=len(ops)):
                    z={j:-1}
                    for i,b in zip(ops,bits):
                        if b:add(z,i)
                    if any(bits) and qi>=0:add(z,qi,-1)
                    O.append(z)
            add(row,Qaux[key])
        O.append(row)
nv=len(keys);I=smat(I,nv);O=smat(O,nv)
# Collapse identical exact outside inequalities.
O.eliminate_zeros(); O.sort_indices()
uniq={}
for j,(a,b) in enumerate(zip(O.indptr,O.indptr[1:])):
    uniq[(O.indices[a:b].tobytes(),O.data[a:b].tobytes())]=j
O=O[list(uniq.values())]
E=np.zeros((5,nv),np.int32);obj=np.zeros(nv,np.int32)
for (s,t),i in g.items():
    w=comb(5,s)*comb(4,t)
    E[s+t,i]=w
    if s+t==4: E[4,q[s]]=w;obj[q[s]]=-w
rhsE=[1,8,27,48,42]
bd=[(-10,10)]*nv
for i in list(g.values())+list(q.values())+list(Qaux.values()):bd[i]=(0,10)
print("outside orbits/rows/unknowns",numP,O.shape[0],nv,flush=True)
A=vstack((I,O),format='csr');rhs=np.r_[rhsI,np.zeros(O.shape[0],int)]
active=np.arange(I.shape[0])
for step in range(80):
    fit=linprog(obj,A_ub=A[active],b_ub=rhs[active],A_eq=E,b_eq=rhsE,bounds=bd,method="highs")
    if not fit.success:
        print("certificate template infeasible",fit.message);break
    residual=A@fit.x-rhs;bad=np.flatnonzero(residual>1e-7)
    if not len(bad):
        v=[Fraction(float(x)).limit_denominator(100000) for x in fit.x]
        den=lcm(*(x.denominator for x in v)); coeff=[int(a*den) for a in v]
        def evalrow(mat):
            return [sum(int(w)*coeff[i] for w,i in zip(mat.data[a:b],mat.indices[a:b]))
                    for a,b in zip(mat.indptr,mat.indptr[1:])]
        err=max(vv-int(b)*den for vv,b in zip(evalrow(A),rhs))
        ee=max(abs(sum(int(w)*a for w,a in zip(row,coeff))-int(b)*den) for row,b in zip(E,rhsE))
        print("exact max residual / eq error",err,ee,"denominator",den)
        print("scale 252 coefficient versus target 42:", -2*sum(int(w)*a for w,a in zip(obj,v)))
        print("q:",[str(v[i]) for i in q.values()],"active",len(active),"iterations",step+1)
        if err==ee==0 and -2*sum(int(w)*a for w,a in zip(obj,v))>=42:
            print("coefficients",[(k,str(v[i])) for k,i in keys.items() if k[0]!='max'])
        break
    active=np.union1d(active,bad[np.argsort(residual[bad])[-200:]])
else:print("cut limit")
```
