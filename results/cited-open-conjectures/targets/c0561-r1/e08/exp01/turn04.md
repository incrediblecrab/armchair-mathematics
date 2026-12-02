```python
import itertools, math, time
from fractions import Fraction
import numpy as np
from scipy import sparse
from scipy.optimize import linprog

start=time.monotonic()
pc=int.bit_count
C=math.comb
def mask(it): return sum(1<<i for i in it)
V=range(64)
ALL=(1<<64)-1
inc=[mask(y for y in V if x&y not in (x,y)) for x in V]
lut=np.empty((8,256,720),dtype=np.uint64)
for j,p in enumerate(itertools.permutations(range(6))):
    f=[sum(1<<p[i] for i in range(6) if x>>i&1) for x in V]
    for k in range(8):
        v=[0]
        for x in f[8*k:8*k+8]: v += [a | (1<<x) for a in v]
        lut[k,:,j]=v
G=[]
lev={0}
while lev:
    G.extend(sorted(lev))
    nxt=set()
    for A in lev:
        P=ALL
        a=A
        while a:
            b=a&-a; a-=b; P &= inc[b.bit_length()-1]
        while P:
            b=P&-P; P-=b; nxt.add(A|b)
    lev=set()
    Z=np.fromiter(nxt,dtype=np.uint64)
    for i in range(0,len(Z),256):
        B=Z[i:i+256]
        Q=lut[0,(B&255).astype(int)].copy()
        for k in range(1,8): Q |= lut[k,((B>>(8*k))&255).astype(int)]
        lev.update(map(int,Q.min(axis=1)))
assert len(G)==16353
G=np.array(G,dtype=np.uint64)
down=G.copy(); up=G.copy()
for i in range(6):
    hi=np.uint64(mask(x for x in V if x>>i&1))
    down|=(down&hi)>>(1<<i)
    up|=(up&~hi)<<(1<<i)
def pop(A):
    return np.unpackbits(A.view(np.uint8).reshape(-1,8),axis=1).sum(axis=1).astype(np.int8)
size=pop(G)
X=[x for x in V if pc(x)<=3]
data=[]
for x in X:
    z=63^x
    B=(((up>>x)&1)==0).astype(np.int8)
    T=(((down>>z)&1)==0).astype(np.int8)
    for i in range(6):
        if z>>i&1: T=np.maximum(T,2*(((down>>(z^(1<<i)))&1)==0))
    sh=np.ones(len(G),dtype=bool)
    L=np.full(len(G),3,dtype=np.int8); R=L.copy()
    for tr in V:
        if tr&~x: continue
        m=np.uint64(mask(a for a in V if a&x==tr))
        sh &= (G&m)!=0
        L=np.minimum(L,pop(~down&m)); R=np.minimum(R,pop(~up&m))
    h=np.flatnonzero(sh)
    data.append((pc(x),h,L[h],R[h],B[h],T[h]))
print("six-point representatives",len(G),"setup seconds",round(time.monotonic()-start,1),flush=True)

def problem(mode):
    keys=[]; ids={}
    def var(key):
        ids[key]=len(keys); keys.append(key); return ids[key]
    Bs=range(2 if mode=="b" else 1); Ts=range(2 if mode=="b" else 3)
    q={}
    for s,k in itertools.product(range(4),repeat=2):
        for l,r,B,T in itertools.product(range(k+1),range(4-k),Bs,Ts):
            i=(s,k,l,r,B,T); q[i]=var(("q",)+i)
    v={(s,j):var(("v",s,j)) for s in range(4) for j in range(min(3,4-s)+1)}
    kinds=("b",) if mode=="b" else ("I","O")
    d={(s,h):var(("d",s,h)) for s in (1,2,3) for h in kinds if s>1 or h!="O"}
    n=len(keys)
    def rows():
        rr=[];cc=[];dd=[];rhs=[]
        def add(items,b=0):
            for i,a in items:
                if a: rr.append(len(rhs));cc.append(i);dd.append(a)
            rhs.append(b)
        def pack():
            M=sparse.coo_matrix((dd,(rr,cc)),shape=(len(rhs),n),dtype=np.int32).tocsr()
            M.eliminate_zeros()
            return M,np.array(rhs)
        return add,pack
    add,pack=rows()
    for i,ii in q.items():
        for j in (2,3,4,5):
            a=list(i);a[j]+=1;a=tuple(a)
            if a in q: add([(q[a],1),(ii,-1)])
    for rank,W in enumerate([1,8,27,48,42]):
        add([(iv,C(6,s)*C(3,j)) for (s,j),iv in v.items() if s+j==rank],W)
    for (s,h),i in d.items(): add([(i,1),(v[s,4-s],-1)])
    F,f=pack()
    inside=[]
    for k in range(4):
        rr=[];cc=[]
        for s,sel,L,R,B,T in data:
            tab=np.array([[[[q[s,k,a,b,c,e] for e in Ts] for c in Bs]
                           for b in range(4-k)] for a in range(k+1)])
            rr.append(sel);cc.append(tab[np.minimum(k,L),np.minimum(3-k,R),
                                         np.minimum(len(Bs)-1,B),np.minimum(len(Ts)-1,T)])
        rr=np.concatenate(rr);cc=np.concatenate(cc)
        inside.append(sparse.coo_matrix((-np.ones(len(rr),np.int32),(rr,cc)),shape=(len(G),n)).tocsr())
    I=sparse.vstack(inside,format="csr"); ib=-np.tile(size,4)
    add,pack=rows()
    seen=set()
    for pat in range(1,256):
        P=[u for u in range(8) if pat>>u&1]
        l={};r={}
        for u in P: l[u]=max([0]+[l[a]+1 for a in P if a!=u and a&u==a])
        for u in reversed(P): r[u]=max([0]+[r[a]+1 for a in P if a!=u and a&u==u])
        Sh=[y for y in range(8) if len({u&y for u in P})==1<<pc(y)]
        for s in range(4):
            Y=[y for y in Sh if s+pc(y)==4]
            opts=[]
            for y in Y:
                opts.append([None,"b"] if mode=="b" else [None,"I"]+[e for e in (1,2,4) if not e&y])
            for marks in itertools.product(*opts):
                terms=[(v[s,pc(y)],-1) for y in Sh if (s,pc(y)) in v]
                B={u:int(mode=="b" and r[u]>0) for u in P}
                T={u:min(l[u],len(Ts)-1) for u in P}
                for y,h in zip(Y,marks):
                    if h is None: continue
                    co=7^y; terms.append((d[s,h if isinstance(h,str) else "O"],1))
                    for u in P:
                        if h=="b":
                            if u&y==u:B[u]=1
                            if u&co==co:T[u]=1
                        elif h=="I":
                            if u&co==co:T[u]=2
                        else:
                            g=co^h
                            if u&g==g:T[u]=max(T[u],1)
                terms.extend((q[s,pc(u),l[u],r[u],B[u],T[u]],1) for u in P)
                row=tuple(sorted(terms))
                if row not in seen: seen.add(row);add(row)
    O,ob=pack()
    F=sparse.vstack((F,O),format="csr"); f=np.r_[f,ob]
    c=np.zeros(n)
    for (s,h),i in d.items():
        c[i]=-2*C(6,s)*C(3,4-s)*({"I":(6-s)/5,"O":(s-1)/5}.get(h,1))
    bounds=[((-4,4) if key[0]=="q" else (0,None)) for key in keys]
    return keys,F,f,I,ib,c,bounds

def solve(mode,deadline):
    keys,F,f,I,b,c,bounds=problem(mode)
    rng=np.random.default_rng(8149)
    active=np.zeros(len(b),dtype=bool)
    for k in range(4):
        for s in range(7):
            g=mask(x for x in V if pc(x)==s)
            active[k*len(G)+np.flatnonzero(G==np.uint64(g))[0]]=True
    for it in range(100):
        rem=deadline-time.monotonic()
        if rem<1: print(mode,"timeout",flush=True);return
        idx=np.flatnonzero(active)
        res=linprog(c,A_ub=sparse.vstack((F,I[idx]),format="csr"),b_ub=np.r_[f,b[idx]],
                    bounds=bounds,method="highs-ds",options={"time_limit":rem})
        if not res.success: print(mode,res.message,flush=True);return
        viol=I@res.x-b
        worst=float(viol.max())
        print(mode,it,"rows",len(f)+len(idx),"LP ceiling",round(-res.fun,10),
              "largest missing-row violation",round(worst,9),flush=True)
        if worst<1e-7:
            # Turn discovery into an exact, exhaustively checked rational lower bound.
            A=sparse.vstack((F,I),format="csr"); rhs=np.r_[f,b]
            for den in (1000,10000,1000000,100000000):
                rx=[Fraction(float(x)).limit_denominator(den) for x in res.x]
                lcm=math.lcm(*(x.denominator for x in rx))
                numer=[int(x*lcm) for x in rx]
                if max(map(abs,numer))*150<2**62 and lcm*300<2**62:
                    residual=(A@np.array(numer,dtype=np.int64))-rhs.astype(np.int64)*lcm
                    mx=int(residual.max())
                else:
                    mx=max(sum(numer[j]*int(v) for j,v in zip(A.indices[a:e],A.data[a:e]))-int(u)*lcm
                           for a,e,u in zip(A.indptr,A.indptr[1:],rhs))
                if mx<=0 and all(rx[i]>=0 for i,key in enumerate(keys) if key[0]!="q"):
                    val=-sum(Fraction(float(ci)).limit_denominator(5)*xi for ci,xi in zip(c,rx))
                    print(mode,"EXACT certified coefficient",val,"common denominator",lcm,
                          "rows checked",len(rhs),"max integer residual",mx,flush=True)
                    print("deductions",[(key,str(rx[i])) for i,key in enumerate(keys) if key[0]=="d"],flush=True)
                    return
            print(mode,"rational reconstruction not certified",flush=True);return
        for k in range(4):
            i0=k*len(G); vv=viol[i0:i0+len(G)]
            bad=np.flatnonzero(vv>1e-8)
            if len(bad):
                sample=np.r_[bad[np.argsort(vv[bad])[-30:]],rng.choice(bad,min(30,len(bad)),replace=False)]
                active[i0+sample]=True
solve("b",start+145)
solve("t",start+285)
```
