```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter
import ctypes as ct, ctypes.util, hashlib, re, time
import numpy as np

# The whole double-unit tie has a feasible six-row center, even when
# neither input ordering permits a bottom-1 tableau. Use a center
# tableau as a reference array, not necessarily a valid eight-row one.
start=time.monotonic()
@lru_cache(maxsize=24000)
def tabs(l,m,v,cap):
    if (sum(l)+sum(m)!=sum(v) or any(x>y for x,y in zip(l,v)) or
        any(min(p)<0 or any(a<b for a,b in zip(p,p[1:])) for p in (l,m,v))):
        return ()
    n=len(l); path=[]; out=[]
    def visit(i,used,prev):
        if i==n:
            out.append(tuple(path)); return
        w=v[i]-l[i]
        lim=[min(m[k]-used[k],used[k-1]-used[k] if k else w) for k in range(i+1)]
        tail=[0]*(i+2)
        for k in reversed(range(i+1)): tail[k]=tail[k+1]+lim[k]
        acc=[]
        def row(k,left):
            if k>i:
                if not left:
                    path.append(tuple(acc)+(0,)*(n-i-1))
                    visit(i+1,tuple(a+b for a,b in zip(used,path[-1])),tuple(np.cumsum(acc)))
                    path.pop()
                return
            hi=lim[k]
            if i: hi=min(hi,l[i-1]-l[i]+(prev[k-1] if k else 0)-(w-left))
            for z in range(max(0,left-tail[k+1]),min(hi,left)+1):
                acc.append(z); row(k+1,left-z); acc.pop()
                if len(out)==cap: break
        if w<=tail[0]: row(0,w)
    visit(0,(0,)*n,())
    return tuple(out)
def horns(n):
    rows=[]
    for r in range(1,n):
        S=list(combinations(range(n),r))
        sh={s:tuple(v-i for i,v in reversed(list(enumerate(s)))) for s in S}
        idx={s:tuple(int(i in s) for i in range(n)) for s in S}
        by={}
        for s in S: by.setdefault(sum(sh[s]),[]).append(s)
        for a,b in product(S,repeat=2):
            for c in by.get(sum(sh[a])+sum(sh[b]),()):
                if len(tabs(sh[a],sh[b],sh[c],2))==1:
                    rows.append(idx[a]+idx[b]+tuple(-i for i in idx[c]))
    return np.array(rows,dtype=np.int32)
H=horns(8); HS=set(map(tuple,H.tolist()))
assert len(H)==8499
for a,b,c in horns(6).reshape(-1,3,6):
    assert (1,*a,0,1,*b,0,-1,*c,0) in HS

edges=[(i,k) for i in range(6) for k in range(min(i+1,5))]
ix=tuple(zip(*edges)); q=len(edges)+5
Z=np.zeros(q,dtype=np.int32); E=np.eye(q,dtype=np.int32)
def center(y):
    a=np.r_[y[:5][::-1].cumsum()[::-1],0]
    x=np.zeros((6,6),dtype=np.int32); x[ix]=y[5:]
    return a,x
def lift(y,g):
    u,v,a,b=g
    al,x=center(y); be=x.sum(0); ga=al+x.sum(1)
    L=np.r_[al[0]+a+u,al+a,0]; M=np.r_[be[0]+b+v,be+b,0]
    V=np.r_[L[0]+M[0]-1,ga+a+b,1]
    R=np.zeros((8,8),dtype=np.int32)
    R[0,0]=M[0]-1; R[7,0]=1; R[1:7,1:7]=x+b*np.eye(6,dtype=np.int32)
    return np.array([L,M,V],dtype=np.int32),R
def sl(l,x):
    n=len(l); r=x.cumsum(1); c=x.cumsum(0)
    return np.array([x[i,j] for i in range(n) for j in range(i+1)]+
        [l[i]-l[i+1]+(r[i,j-1] if j else 0)-r[i+1,j]
         for i in range(n-1) for j in range(i+2)]+
        [c[i-1,j-1]-c[i,j] for j in range(1,n) for i in range(j,n)],dtype=np.int32)
def aff(fn):
    z=fn(Z)
    return np.stack([z]+[fn(e)-z for e in E],axis=-1)
C0=aff(lambda y:sl(*center(y)))
P=aff(lambda y:lift(y,(0,0,0,0))[0])
F=aff(lambda y:sl(lift(y,(0,0,0,0))[0][0],lift(y,(0,0,0,0))[1]))[:,1:]
def short(n):
    # Directions have zero row and column sums. For eight rows retain
    # only cycles whose negative exceptional entries can occur at root.
    if n==8:
        rows=range(1,8)
        allowed=set((1+i,1+k) for i in range(6) for k in range(i+1))|{(7,0)}
    else: rows=range(6); allowed=set(edges)
    out={}
    for sz in (2,3):
        for rs in combinations(rows,sz):
            for pm in permutations(rs[1:]):
                R=(rs[0],)+pm
                opts=[[k for i,k in allowed if i==R[t] and k<=R[(t+1)%sz]]
                      for t in range(sz)]
                for cols in product(*opts):
                    if len(set(cols))!=sz: continue
                    d=np.zeros((n,n),dtype=np.int8)
                    for t,k in enumerate(cols):
                        d[R[t],k]=-1; d[R[(t+1)%sz],k]=1
                    if n==6 and (np.any(d[:,5]) or tuple(d[ix])>=(0,)*len(edges)): continue
                    out[d.tobytes()]=(d,sz)
    return list(out.values())
dc=short(6); dr=[(np.zeros((8,8),dtype=np.int8),0)]+short(8)
rstep=np.array([sl(np.zeros(8,dtype=int),d) for d,_ in dr])
print("center canonical moves",len(dc),"eight-row local certificate pool",len(dr),flush=True)

z=ct.CDLL(ctypes.util.find_library("z3")); ptr=ct.c_void_p; cs=ct.c_char_p
def api(n,ret,*args):
    f=getattr(z,"Z3_"+n); f.restype=ret; f.argtypes=args; return f
cfg=api("mk_config",ptr)(); mkctx=api("mk_context",ptr,ptr)
delctx=api("del_context",None,ptr); ev=api("eval_smtlib2_string",cs,ptr,cs)
names=["x%d"%i for i in range(q)]
def lin(h):
    t=[str(h[0])] if h[0] else []
    for a,s in zip(h[1:],names):
        if a: t.append(s if a==1 else "(* %d %s)"%(a,s))
    return "0" if not t else t[0] if len(t)==1 else "(+ "+" ".join(t)+")"
def compact(ar):
    den=np.gcd.reduce(np.abs(ar[:,1:]),axis=1)
    if np.any((den==0)&(ar[:,0]<0)): return None
    h=ar[den>0]//den[den>0,None]
    by={}
    for row in h:
        a=tuple(map(int,row[1:])); c=int(row[0]); by[a]=min(by.get(a,c),c)
    return [(v,)+k for k,v in sorted(by.items())]
def solve(g,budget):
    u,v,a,b=g
    T=P.copy(); T[:,:,0]=lift(Z,g)[0]
    B0,R0=lift(Z,g); f=sl(B0[0],R0)
    ray=lift(Z,tuple(2*i for i in g))[0]-B0
    hr=H@ray.ravel(); assert min(hr)>=0
    h=H[hr==0]@T.reshape(24,q+1); h[:,0]-=1
    hs=compact(h)
    if hs is None: return "empty",0,{},None
    ha=np.array(hs,dtype=int)
    raw=[C0,np.c_[np.zeros(5,dtype=int),E[:5]]]
    cost=[]
    for side in range(3):
        cc=[]
        for i,j in combinations(range(8),2):
            vv=T[side,i]-T[side,j]
            if j==i+1: raw.append(vv[None,:])
            if ray[side,i]==ray[side,j]: cc.append("(ite (= %s 0) 1 0)"%lin(vv))
        cost.append(cc)
    for side in (0,1):
        if not ray[side,0]:
            h=T[side,0].copy(); h[0]-=5; raw.append(h[None,:])
    D=(T[0]+T[1]-T[2]).cumsum(0)
    h=D[1:6].copy(); h[:,0]-=2; raw.append(h)
    rows=compact(np.vstack(raw))
    if rows is None: return "empty",0,{},None
    ctx=mkctx(cfg)
    def smt(s): return ev(ctx,s.encode()).decode().strip()
    cmd=["(set-option :timeout 5000)"]+["(declare-const %s Int)"%s for s in names]
    cmd+=["(assert (>= %s 0))"%lin(h) for h in rows]
    cmd+=["(assert (<= (+ "+" ".join(cc)+") 9))" for cc in cost]
    cmd+=["(assert (<= (+ "+" ".join(sum(cost,[]))+") 13))",
          "(assert (or "+" ".join("(>= %s 4)"%lin(h) for h in D[1:6])+"))"]
    posted={i for i,h in enumerate(hs) if np.count_nonzero(h[1:])<=3}
    cmd+=["(assert (>= %s 0))"%lin(hs[i]) for i in sorted(posted)]
    # For simplifying a tableau's exact comparison list, use ONLY
    # bounds actually asserted, including the center-tableau bounds.
    bounds={}
    for h in rows+[hs[i] for i in posted]:
        k=tuple(h[1:]); bounds[k]=max(bounds.get(k,-10**9),-h[0])
    def test(c,A,step):
        v=c+step
        if np.any((~np.any(A,axis=1))&(v<0)): return "false"
        terms={}
        for i in np.flatnonzero(np.any(A,axis=1)):
            k=tuple(A[i]); w=-int(v[i])
            if w>bounds.get(k,-10**9): terms[k]=max(w,terms.get(k,-10**9))
        ls=["(>= %s %d)"%(lin((0,)+k),v) for k,v in terms.items()]
        return "true" if not ls else ls[0] if len(ls)==1 else "(and "+" ".join(ls)+")"
    for d,sz in dc:
        if sz==2:
            pr=test(C0[:,0],C0[:,1:],sl(np.zeros(6,dtype=int),d))
            if pr!="false": cmd.append("(assert (not %s))"%pr)
    assert smt("\n".join(cmd))==""
    catalog=set(); valid=[]; pending=[]; audit=hashlib.sha256()
    def reg(d,step):
        key=tuple(map(int,d.ravel()))
        if key in catalog: return False
        catalog.add(key); pr=test(f,F,step)
        if pr=="false": return False
        name="m%d"%len(catalog)
        valid.append(name); pending.append("(define-fun %s () Bool %s)"%(name,pr))
        audit.update(repr((key,pr)).encode()+b"\n")
        return True
    def flush():
        if pending:
            if len(valid)>3: pending.append("(assert ((_ at-most 3) "+" ".join(valid)+"))")
            assert smt("\n".join(pending))==""; pending.clear()
    for i,(d,sz) in enumerate(dr):
        if sz<=2: reg(d,rstep[i])
    flush(); ctr=Counter(); t0=time.monotonic(); status="budget"
    for it in range(4000):
        if time.monotonic()-t0>budget: break
        res=smt("(check-sat)")
        if res!="sat": status=res; break
        val=smt("(get-value ("+" ".join(names)+"))")
        y=np.array(list(map(int,re.findall(r"\(x\d+ (\d+)\)",val))),dtype=np.int32)
        assert len(y)==q
        B,R=lift(y,g); old=sl(B[0],R)
        ok=np.flatnonzero(np.min(old+rstep,axis=1)>=0)
        if len(ok)>=4:
            new=0
            for i in ok: new+=reg(dr[i][0],rstep[i])
            assert new; flush(); ctr["local"]+=1; continue
        bad=np.flatnonzero(ha[:,0]+ha[:,1:]@y<0)
        if len(bad):
            assert all(i not in posted for i in bad)
            posted.update(bad.tolist())
            assert smt("\n".join("(assert (>= %s 0))"%lin(hs[i]) for i in bad))==""
            ctr["Horn"]+=1; continue
        bb=tuple(tuple(map(int,p)) for p in B); ts=tabs(*bb,4)
        if len(ts)<4:
            # Compression is only a sufficient lower bound. If it fails,
            # distinguish this from a genuine low residual boundary.
            k=1
            while True:
                L=lift(y,tuple(k*t for t in g))[0]
                if (min((H@L.ravel()))>=1 and min(L[:2,0])>=5 and
                    all(np.sum([int(p[i]==p[j]) for i,j in combinations(range(8),2)])<=9 for p in L)
                    and sum(int(p[i]==p[j]) for p in L for i,j in combinations(range(8),2))<=13): break
                k*=2
                assert k<2**28
            full=tuple(tuple(map(int,p)) for p in L); ft=tabs(*full,4)
            print("LOW compressed",g,bb,len(ts),"lifted",full,"tableaux",ft,flush=True)
            status="low" if len(ft)<4 else "compression insufficient"; break
        new=0
        for tt in ts:
            d=np.array(tt)-R
            assert np.all(d.sum(0)==0) and np.all(d.sum(1)==0)
            step=sl(np.zeros(8,dtype=int),d)
            assert np.min(old+step)>=0
            new+=reg(d,step)
        assert new; flush(); ctr["four tableaux"]+=1
    delctx(ctx)
    return status,len(valid),dict(ctr),audit.hexdigest()

# Swapping the inputs and reversing/complementing all partitions
# generate this four-element action on the endpoint positivity masks.
def orbit(g):
    u,v,a,b=g
    return {(u,v,a,b),(v,u,b,a),(a,b,u,v),(b,a,v,u)}
reps=sorted({min(orbit(g)) for g in product((0,1),repeat=4)},
            key=lambda g:(sum(g),g))
stats=Counter(); weighted=Counter()
for ii,g in enumerate(reps):
    remain=254-(time.monotonic()-start)
    if remain<3: break
    st,n,ctr,sha=solve(g,max(3,min(60,remain/(len(reps)-ii))))
    stats[st]+=1; weighted[st]+=len(orbit(g))
    print("endpoint gaps (lambda top,mu top,lambda bottom,mu bottom)",g,
          st,n,ctr,"SHA256",sha,"seconds",round(time.monotonic()-start,2),flush=True)
    if st=="low": break
print("TOTAL orbit reps",dict(stats),"ordered masks",dict(weighted),flush=True)
```
