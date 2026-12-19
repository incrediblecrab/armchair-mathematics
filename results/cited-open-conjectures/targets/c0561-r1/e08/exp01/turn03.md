```python
from pathlib import Path
p = Path("/tmp/nine_charge_7g2vckdc")
src = r'''
import itertools, math, time
from pathlib import Path
import numpy as np
from scipy import sparse
from scipy.optimize import linprog
p = Path("/tmp/nine_charge_7g2vckdc")
z = np.load(p/"six.npz")
C = math.comb
pc = int.bit_count

def problem(mode):
    # q upper-bounds a fiber's contribution per shattered inside set.
    # Increasing any of its four information parameters can only reduce q.
    keys=[]; ids={}
    def var(key):
        ids[key]=len(keys); keys.append(key); return ids[key]
    Bs=range(2 if mode=="b" else 1)
    Ts=range(2 if mode=="b" else 3)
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
            M=sparse.coo_matrix((dd,(rr,cc)),shape=(len(rhs),n)).tocsr()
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
    fixed,fr=pack()
    inside=[];ir=[]
    for k in range(4):
        rr=[];cc=[]
        for j,x in enumerate(zX):
            sel=np.flatnonzero(data["sh"][:,j])
            s=pc(int(x))
            l=np.minimum(k,data["L"][sel,j]);r=np.minimum(3-k,data["R"][sel,j])
            B=data["B"][sel,j] if mode=="b" else np.zeros_like(l)
            T=np.minimum(len(Ts)-1,data["T"][sel,j])
            tab=np.array([[[[q[s,k,a,b,c,e] for e in Ts] for c in Bs]
                           for b in range(4-k)] for a in range(k+1)])
            rr.append(sel);cc.append(tab[l,r,B,T])
        rr=np.concatenate(rr);cc=np.concatenate(cc)
        inside.append(sparse.coo_matrix((-np.ones(len(rr)),(rr,cc)),shape=(len(zG),n)).tocsr())
        ir.extend(-data["size"])
    inside=sparse.vstack(inside,format="csr");ir=np.asarray(ir,dtype=float)
    add,pack=rows()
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
                    co=7^y
                    terms.append((d[s,h if isinstance(h,str) else "O"],1))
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
                add(terms)
    outside,orr=pack()
    M=sparse.vstack((inside,outside),format="csr")
    rhs=np.r_[ir,orr]
    c=np.zeros(n)
    for (s,h),i in d.items():
        c[i]=-2*C(6,s)*C(3,4-s)*({"I":(6-s)/5,"O":(s-1)/5}.get(h,1))
    bounds=[((-4,4) if key[0]=="q" else (0,None)) for key in keys]
    return keys,fixed,fr,M,rhs,c,bounds,inside.shape[0]

data={k:z[k] for k in z.files};zG=data["G"];zX=data["X"]

def solve(mode,seconds=95):
    keys,F,f,M,b,c,bounds,cut=problem(mode)
    rng=np.random.default_rng(8149)
    active=np.zeros(len(b),dtype=bool)
    active[cut:]=True
    # Coordinate permutations of K give identical outside inequalities.
    # Remove duplicate rows in the initial active LP.
    def distinct(rows):
        out=[];seen=set()
        for i in rows:
            a,e=M.indptr[i:i+2]
            key=(M.indices[a:e].tobytes(),M.data[a:e].tobytes(),b[i])
            if key not in seen:out.append(i);seen.add(key)
        return np.array(out,dtype=int)
    outside=distinct(np.arange(cut,len(b)))
    active[cut:]=False;active[outside]=True
    for k in range(4):
        G=data["G"]
        for s in range(7):
            g=sum(1<<x for x in range(64) if pc(x)==s)
            # Complete layers are fixed by every permutation.
            active[k*len(G)+np.flatnonzero(G==np.uint64(g))[0]]=True
    start=time.monotonic()
    for it in range(180):
        tleft=seconds-(time.monotonic()-start)
        if tleft<1: print(mode,"timeout",flush=True);return
        idx=np.flatnonzero(active)
        res=linprog(c,A_ub=sparse.vstack((F,M[idx]),format="csr"),b_ub=np.r_[f,b[idx]],
                    bounds=bounds,method="highs-ds",options={"time_limit":tleft})
        if not res.success: print(mode,res.message,flush=True);return
        viol=M@res.x-b
        worst=float(viol.max())
        if it%5==0 or worst<1e-7:
            print(mode,it,"rows",len(idx),"LP ceiling",-res.fun,"largest violation",worst,flush=True)
        if worst<1e-7:
            np.savez(p/(mode+"_sol.npz"),x=res.x,c=c)
            print("deductions",[(key,round(res.x[i],9)) for i,key in enumerate(keys) if key[0]=="d"],flush=True)
            return
        for k in range(4):
            i0=k*len(zG)
            vv=viol[i0:i0+len(zG)]
            bad=np.flatnonzero(vv>1e-8)
            if len(bad):
                sample=np.r_[bad[np.argsort(vv[bad])[-30:]],rng.choice(bad,min(30,len(bad)),replace=False)]
                active[i0+sample]=True
'''
(p/"certlp.py").write_text(src)
exec(src)
solve("b")
solve("t")
```
