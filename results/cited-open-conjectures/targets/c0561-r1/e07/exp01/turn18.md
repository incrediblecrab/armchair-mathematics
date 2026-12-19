```python
# Use SAT to discard outside rows whose eight shattering indicators and
# ownership flags cannot occur simultaneously in ANY labeled antichain.
# Also test the two middle layers separately, without symmetry assumptions on H.
from itertools import permutations, product
from math import comb,lcm
from fractions import Fraction
from collections import Counter
import time
import numpy as np
from pysat.solvers import Solver
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, coo_matrix, vstack

def sub(m):
    t=m
    while True:
        yield t
        if not t:break
        t=(t-1)&m
def cell(n,x):
    return [sum(1<<a for a in range(1<<n) if (a&x)==t) for t in sub(x)]
maps=lambda n:[[sum(1<<p[j] for j in range(n) if x>>j&1) for x in range(1<<n)]
               for p in permutations(range(n))]
def first_pairs():
    up=[sum(1<<b for b in range(32) if a&b==a) for a in range(32)]
    dn=[sum(1<<b for b in sub(a)) for a in range(32)]
    fs=[]
    def visit(rem,h,d,u):
        fs.append((h,d,u))
        while rem:
            b=rem&-rem;rem-=b;j=b.bit_length()-1
            visit(rem&~(up[j]|dn[j]),h|b,d|dn[j],u|up[j])
    visit(2**32-1,0,0,0)
    seen=set();rows=[];mp=maps(5)
    for f,d,u in fs:
        if f in seen:continue
        aa=[a for a in range(32) if f>>a&1]
        seen.update(sum(1<<p[a] for a in aa) for p in mp)
        rows.extend((f|(z<<32),d|dz|(dz<<32),u|((u|uz)<<32)) for z,dz,uz in fs if not z&u)
    return np.array(rows,dtype=np.uint64).T
H,D,U=first_pairs()
mp3=maps(3)
def mapfamily(p,m):return sum(1<<m[u] for u in range(8) if p>>u&1)
def matrix(rows,n):
    rr=[];cc=[];dd=[]
    for j,row in enumerate(rows):
        for i,k in Counter(row).items():
            if k: rr.append(j);cc.append(i);dd.append(k)
    return coo_matrix((dd,(rr,cc)),shape=(len(rows),n),dtype=np.int64).tocsr()
def row(terms):
    z=Counter()
    for i,k in terms:z[i]+=k
    return z

def run(low,budget):
    tm=time.monotonic()
    keys={}
    def var(key):
        if key not in keys:keys[key]=len(keys)
        return keys[key]
    def a(s,k,l,r,f):
        if k>=2:k,l,r=3-k,r,l
        return var(('a',s,k,l,r,f))
    def reward(k,j):
        if k>=2:k,j=3-k,6-j
        return var(('v',k,j))
    g={(s,t):var(('g',s,t)) for s,t in product(range(4),range(4)) if s+t<=4}
    q={s:var(('q',s)) for s in (1,2,3)}
    I=[];O=[]; OR=[];E=[];ER=[]
    for k in (0,1):
        banned=sum(1<<x for x in range(64) if not low<=x.bit_count()+k<=9-low)
        ok=(H&np.uint64(banned))==0
        h,d,u=(v[ok] for v in (H,D,U))
        cols=[];vectors=[]
        def col(key,z):cols.append(key);vectors.append(z.astype(np.int8))
        for j in range(7):
            if low<=k+j<=9-low:
                num=np.zeros(len(h),np.int8)
                for x in range(64):
                    if x.bit_count()==j:num+=((h>>np.uint64(x))&np.uint64(1)).astype(np.int8)
                col(reward(k,j),num)
        for s in range(4):
            dic={}
            for x in range(64):
                if x.bit_count()!=s:continue
                sh=np.ones(len(h),bool);L=sh.copy();R=np.full(len(h),3,np.int8)
                for m0 in cell(6,x):
                    m=np.uint64(m0);sh&=(h&m)!=0;L&=(~d&m)!=0
                    v=~u&m;v1=v&(v-np.uint64(1));v2=v1&(v1-np.uint64(1))
                    R=np.minimum(R,(v!=0).astype(np.int8)+(v1!=0)+(v2!=0))
                f=np.zeros(len(h),np.int8)
                if s+k==4 or s+3-k==4:
                    xx=x if s+k==4 else 63^x
                    f=((h>>np.uint64(xx))&np.uint64(1)).astype(np.int8)
                for l,r,b in product(range(k+1),range(4-k),range(2)):
                    z=sh&(k*L==l)&(np.minimum(R,3-k)==r)&(f==b)
                    if not np.any(z):continue
                    idx=a(s,k,l,r,b)
                    if idx not in dic:dic[idx]=np.zeros(len(h),np.int8)
                    dic[idx]-=z
            for idx,z in dic.items():col(idx,z)
        raw=np.ascontiguousarray(np.array(vectors).T)
        _,ix=np.unique(raw.view(np.dtype((np.void,len(cols)))).ravel(),return_index=True)
        I.append((cols,csr_matrix(raw[ix].astype(np.int64))))
    for s,k in product(range(4),range(2)):
        for l,r in product(range(k+1),range(4-k)):
            fs=int((s+k==4 and not r) or (s+3-k==4 and not l))
            for f in range(fs+1):
                for ll,rr in ((l-1,r),(l,r-1)):
                    if min(ll,rr)>=0:
                        O.append(row([(a(s,k,l,r,f),1),(a(s,k,ll,rr,f),-1)]));OR.append(0)
    feasible=Counter();impossible=Counter();unknown=Counter()
    allowed=[v for v in range(512) if low<=v.bit_count()<=9-low]
    anti=[[-(v+1),-(z+1)] for v in allowed for z in sub(v) if z!=v and z in set()] if False else []
    aset=set(allowed)
    for v in allowed:
        anti.extend([-(v+1),-(z+1)] for z in sub(v) if z!=v and z in aset)
    seen=set();reps=[]
    for p in range(256):
        if p in seen:continue
        reps.append(p)
        seen.update(mapfamily(p,m) for m in mp3)
        seen.update(mapfamily(p,[7^x for x in m]) for m in mp3)
    for s in range(4):
        x=(1<<s)-1
        cnf=anti.copy();nv=512;sv={}
        for u in range(8):
            cells=[]
            for t in sub(x):
                lits=[v+1 for v in allowed if v>>6==u and v&x==t]
                nv+=1;cells.append(nv)
                cnf.append([-nv]+lits)
                cnf.extend([nv,-v] for v in lits)
            nv+=1;sv[u]=nv
            cnf.extend([-nv,v] for v in cells);cnf.append([nv]+[-v for v in cells])
        with Solver(name='g4',bootstrap_with=cnf) as sat:
            for p in reps:
                us=[u for u in range(8) if p>>u&1]
                sh=[y for y in range(8) if all(p&m for m in cell(3,y))]
                l={};r={}
                for u in us:l[u]=max((l[z]+1 for z in us if z!=u and z&u==z),default=0)
                for u in us[::-1]:r[u]=max((r[z]+1 for z in us if z!=u and z&u==u),default=0)
                flags=[];base=[]
                for u in us:
                    k=u.bit_count();id0=a(s,k,l[u],r[u],0);base.append((id0,1))
                    if (s+k==4 and not r[u]) or (s+3-k==4 and not l[u]):
                        y=u if s+k==4 else 7^u
                        v=((u<<6)|(x if s+k==4 else 63^x))
                        if v in aset:flags.append((id0,a(s,k,l[u],r[u],1),y,v+1))
                base.extend((g[s,y.bit_count()],-1) for y in sh if (s,y.bit_count()) in g)
                for bs in product((0,1),repeat=len(flags)):
                    ass=[sv[u] if u in us else -sv[u] for u in range(8)]
                    ass.extend(v if b else -v for b,(_,_,_,v) in zip(bs,flags))
                    sat.conf_budget(300)
                    res=sat.solve_limited(assumptions=ass)
                    if res is False:impossible[s]+=1;continue
                    if res is None:unknown[s]+=1
                    feasible[s]+=1
                    z=list(base);owners=set()
                    for b,(i,j,y,v) in zip(bs,flags):
                        if b:
                            z.extend([(i,-1),(j,1)])
                            if y in sh:owners.add(y)
                    if owners:z.append((q[s],-len(owners)))
                    O.append(row(z));OR.append(0)
    # Downward closure of globally shattered sets: redistribute charges
    # between normalized ranks, provided all cumulative budgets hold.
    totals=[1,8,27,48,42]
    for j in range(5):
        O.append(row([(g[s,t],comb(6,s)*comb(3,t)) for s,t in g if s+t<=j]+
                     [(q[s],comb(6,s)*comb(3,4-s)) for s in q if j==4]))
        OR.append(sum(totals[:j+1]))
    for j in range(low,5):
        E.append(row([(reward(k,j-k),comb(3,k)*comb(6,j-k)) for k in range(min(j,3)+1)]))
        ER.append(comb(9,j))
    n=len(keys);blocks=[]
    for cols,M in I:
        sp=M.tocoo()
        blocks.append(coo_matrix((sp.data,(sp.row,np.array(cols)[sp.col])),
                                 shape=(M.shape[0],n),dtype=np.int64).tocsr())
    I=vstack(blocks,format='csr'); O=matrix(O,n);E=matrix(E,n)
    obj=np.zeros(n,np.int64)
    for s,i in q.items():obj[i]=-comb(6,s)*comb(3,4-s)
    bd=[(-12,12)]*n
    for i in list(g.values())+list(q.values()):bd[i]=(0,12)
    active=np.empty(0,np.int64)
    print("ranks",low,9-low,"SAT-row exclusions",dict(impossible),
          "unknown retained",dict(unknown),"profiles",I.shape[0],flush=True)
    for it in range(80):
        if time.monotonic()-tm>budget:print("certificate budget exhausted",flush=True);return
        fit=linprog(obj,A_ub=vstack([O,I[active]]),b_ub=np.r_[OR,np.zeros(len(active))],
                    A_eq=E,b_eq=ER,bounds=bd,method='highs')
        if not fit.success:print("template",fit.message,flush=True);return
        resid=I@fit.x;bad=np.flatnonzero(resid>1e-7)
        if not len(bad):break
        active=np.union1d(active,bad[np.argsort(resid[bad])[-120:]])
    else:print("cut limit");return
    f=[Fraction(float(x)).limit_denominator(100000) for x in fit.x]
    den=lcm(*(x.denominator for x in f));v=[int(x*den) for x in f]
    def err(M,b):
        return [sum(int(w)*v[i] for i,w in zip(M.indices[p:t],M.data[p:t]))-int(z)*den
                for p,t,z in zip(M.indptr,M.indptr[1:],b)]
    residual=(max(err(I,np.zeros(I.shape[0],int))),max(err(O,OR)),max(map(abs,err(E,ER))))
    B=-2*sum(int(w)*x for w,x in zip(obj,f))
    print("ranks",low,9-low,"exact coefficient of b / target 42:",B,
          "residuals",residual,"denominator",den,"iterations",it+1,flush=True)
    assert residual==(0,0,0) and all(lo<=x<=hi for x,(lo,hi) in zip(f,bd))
    if B>=42:print("numerators",[(key,v[i]) for key,i in keys.items() if v[i]],flush=True)
for low in (4,3,0):run(low,72)
```
