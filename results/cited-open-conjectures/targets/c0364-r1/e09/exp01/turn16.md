```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter
import ctypes as ct, ctypes.util, hashlib, re, time
import numpy as np

# Finish the common leading pair when one or both inputs do NOT break
# after row 2. Test the actual eight-row tableau inequalities, including
# overlap with row 2 and the ballot comparison with the delayed 2.
start=time.monotonic()
@lru_cache(maxsize=20000)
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
def horns():
    rows=[]
    for r in range(1,8):
        S=list(combinations(range(8),r))
        sh={s:tuple(v-i for i,v in reversed(list(enumerate(s)))) for s in S}
        idx={s:tuple(int(i in s) for i in range(8)) for s in S}
        by={}
        for s in S: by.setdefault(sum(sh[s]),[]).append(s)
        for a,b in product(S,repeat=2):
            for c in by.get(sum(sh[a])+sum(sh[b]),()):
                if len(tabs(sh[a],sh[b],sh[c],2))==1:
                    rows.append(idx[a]+idx[b]+tuple(-i for i in idx[c]))
    return np.array(rows,dtype=np.int32)
H=horns(); assert len(H)==8499
JS=list(combinations(range(6),2))
edges=[(i,k) for i in range(6) for k in range(min(i+1,5))]
ix=tuple(zip(*edges)); ne=len(edges); q=5+ne
Z=np.zeros(q,dtype=np.int32); E=np.eye(q,dtype=np.int32)
def data(y,J,u,v):
    a=np.r_[y[:5][::-1].cumsum()[::-1],0]
    x=np.zeros((8,8),dtype=np.int32)
    x[2+np.array(ix[0]),2+np.array(ix[1])]=y[5:]
    x[2+J[0],0]=x[2+J[1],1]=1
    x[0,0]=x[1,1]=x[:,2].sum()+v-1
    l=np.r_[a[0]+u,a[0]+u,a]
    return np.array([l,x.sum(0),l+x.sum(1)],dtype=np.int32),x
def sl(B,x):
    l=B[0]; r=x.cumsum(1); c=x.cumsum(0)
    return np.array([x[i,j] for i in range(8) for j in range(i+1)]+
        [l[i]-l[i+1]+(r[i,j-1] if j else 0)-r[i+1,j]
         for i in range(7) for j in range(i+2)]+
        [c[i-1,j-1]-c[i,j] for j in range(1,8) for i in range(j,8)],dtype=np.int32)
def pack(x):
    return ((int(np.flatnonzero(x[2:,0])[0]),int(np.flatnonzero(x[2:,1])[0])),
            tuple(map(int,x[2+np.array(ix[0]),2+np.array(ix[1])])))
def compact(ar):
    den=np.gcd.reduce(np.abs(ar[:,1:]),axis=1)
    if np.any((den==0)&(ar[:,0]<0)): return None
    h=ar[den>0]//den[den>0,None]
    by={}
    for row in h:
        a=tuple(map(int,row[1:])); c=int(row[0]); by[a]=min(by.get(a,c),c)
    return [(v,)+k for k,v in sorted(by.items())]
def cycles(J):
    out={}
    for n in (2,3):
        for rs in combinations(range(6),n):
            for pm in permutations(rs[1:]):
                R=(rs[0],)+pm
                opts=[range(-1,min(R[i],R[(i+1)%n],4)+1) for i in range(n)]
                for cols in product(*opts):
                    if len(set(cols))!=n: continue
                    d={}; JJ=set(J)
                    for i,k in enumerate(cols):
                        a,b=R[i],R[(i+1)%n]
                        if k==-1:
                            if a not in JJ or b in JJ: break
                            JJ.remove(a); JJ.add(b)
                        else: d[a,k]=-1; d[b,k]=1
                    else:
                        jp=tuple(sorted(JJ)); dv=tuple(d.get(e,0) for e in edges)
                        out[jp,dv]=n
    return [(jp,d,n) for (jp,d),n in out.items()]
mov={J:cycles(J) for J in JS}
lib=ct.CDLL(ctypes.util.find_library("z3")); ptr=ct.c_void_p; cs=ct.c_char_p
def api(n,ret,*args):
    v=getattr(lib,"Z3_"+n); v.restype=ret; v.argtypes=args; return v
cfg=api("mk_config",ptr)(); mkctx=api("mk_context",ptr,ptr)
delctx=api("del_context",None,ptr); ev=api("eval_smtlib2_string",cs,ptr,cs)
names=["x%d"%i for i in range(q)]
def lin(h):
    terms=[str(h[0])] if h[0] else []
    for a,s in zip(h[1:],names):
        if a: terms.append(s if a==1 else "(* %d %s)"%(a,s))
    return "0" if not terms else terms[0] if len(terms)==1 else "(+ "+" ".join(terms)+")"
def flag(u,v):
    # A positive second input gap is reduced to one. In the first two
    # rows every tableau is forced; shrinking positive gaps does not
    # invalidate a tableau. At the top/tail interface the only special
    # cells are a single 1 and a later single 2. In particular at gap
    # one the tail 3 count is already <= the initial count of 2s.
    J0=JS[0]
    B0,x0=data(Z,J0,u,v); ray=data(Z,J0,2*u,2*v)[0]-B0
    hr=H@ray.ravel(); assert min(hr)>=0
    f={J:sl(*data(Z,J,u,v)) for J in JS}
    F=np.array([sl(*data(e,J0,u,v))-f[J0] for e in E]).T
    Pdiff=np.stack([data(e,J0,u,v)[0]-B0 for e in E],axis=-1)
    cases=[J for J in JS if (u or J[0]>0) and (v or J[-1]<5)]
    # For an independent check of compression use full-tableau slacks:
    # if a slack grows on an outer ray, identify its precise inequality.
    R=data(Z,J0,2*u,2*v)
    growing=(sl(*R)-f[J0])>0
    print("second-gap flags",u,v,"candidate delayed-row pairs",len(cases),
          "full slack indices affected by compression",np.flatnonzero(growing).tolist(),flush=True)
    stats=Counter(); digest=hashlib.sha256()
    for J in reversed(cases):
        P=np.concatenate([data(Z,J,u,v)[0][:,:,None],Pdiff],axis=-1)
        h=H[hr==0]@P.reshape(24,q+1); h[:,0]-=1
        hs=compact(h)
        if hs is None: stats["empty"]+=1; continue
        ha=np.array(hs,dtype=int)
        ctx=mkctx(cfg)
        def smt(cmd): return ev(ctx,cmd.encode()).decode().strip()
        cmd=["(set-option :timeout 5500)"]+["(declare-const %s Int)"%s for s in names]
        cmd+=["(define-fun s%d () Int %s)"%(i,lin(np.r_[c,a])) for i,(c,a) in enumerate(zip(f[J],F))]
        cmd+=["(assert (>= s%d 0))"%i for i in range(len(F))]
        cmd+=["(assert (>= x%d 0))"%i for i in range(5)]
        cost=[]
        for side in range(3):
            cc=[]
            for i,j in combinations(range(8),2):
                g=P[side,i]-P[side,j]
                if j==i+1: cmd.append("(assert (>= %s 0))"%lin(g))
                if ray[side,i]==ray[side,j]: cc.append("(ite (= %s 0) 1 0)"%lin(g))
            cmd.append("(assert (<= (+ "+" ".join(cc)+") 9))"); cost+=cc
            if side<2 and ray[side,0]==0: cmd.append("(assert (>= %s 5))"%lin(P[side,0]))
        cmd.append("(assert (<= (+ "+" ".join(cost)+") 13))")
        D=(P[0]+P[1]-P[2]).cumsum(0)
        cmd+=["(assert (>= %s %d))"%(lin(D[i]),2 if i<6 else 1) for i in range(2,7)]
        posted={i for i,h in enumerate(hs) if np.count_nonzero(h[1:])<=3}
        cmd+=["(assert (>= %s 0))"%lin(hs[i]) for i in sorted(posted)]
        assert smt("\n".join(cmd))==""
        catalog=set(); pending=[]; plus=[]; hist=Counter()
        def req(jp,d): return np.maximum(0,f[J]-f[jp]-F[:,5:]@d)
        def reg(jp,d,r):
            key=jp,tuple(d)
            if key in catalog: return False
            catalog.add(key); name="m%d"%len(catalog)
            terms=[]
            for i in np.flatnonzero(r):
                if not np.any(F[i]):
                    if f[J][i]<r[i]: return False
                else: terms.append("(>= s%d %d)"%(i,r[i]))
            pred="true" if not terms else terms[0] if len(terms)==1 else "(and "+" ".join(terms)+")"
            pending.append("(define-fun %s () Bool %s)"%(name,pred))
            if key<(J,(0,)*ne): pending.append("(assert (not %s))"%name)
            else: plus.append(name)
            digest.update(repr((J,key,tuple(map(int,r)))).encode()+b"\n")
            return True
        def flush(n):
            if len(plus)>n: pending.append("(assert ((_ at-most 2) "+" ".join(plus)+"))")
            assert smt("\n".join(pending))==""; pending.clear()
        moves=[(jp,d,req(jp,d),n) for jp,d,n in mov[J] if jp in cases]
        need=np.array([m[2] for m in moves],dtype=int)
        for jp,d,r,n in moves:
            if n==2: reg(jp,d,r)
        flush(0); t0=time.monotonic(); status="budget"
        for it in range(3000):
            if time.monotonic()-t0>12 or time.monotonic()-start>264: break
            st=smt("(check-sat)")
            if st!="sat": status=st; break
            val=smt("(get-value ("+" ".join(names)+"))")
            y=np.array(list(map(int,re.findall(r"\(x\d+ (\d+)\)",val))),dtype=int)
            assert len(y)==q
            B,x=data(y,J,u,v); s=sl(B,x); assert min(s)>=0
            ok=np.flatnonzero(np.all(need<=s,axis=1)); n=len(plus); new=0
            if len(ok)>=3 or any((moves[i][0],moves[i][1])<(J,(0,)*ne) for i in ok):
                for i in ok:
                    jp,d,r,_=moves[i]; new+=reg(jp,d,r)
                assert new; flush(n); hist["cycle"]+=1; continue
            bad=np.flatnonzero(ha[:,0]+ha[:,1:]@y<0)
            if len(bad):
                assert not any(i in posted for i in bad)
                posted.update(bad.tolist())
                assert smt("\n".join("(assert (>= %s 0))"%lin(hs[i]) for i in bad))==""
                hist["Horn"]+=1; continue
            bb=tuple(tuple(map(int,p)) for p in B); ts=tabs(*bb,4)
            if len(ts)<4:
                scale=1
                while scale<2**16:
                    T,_=data(y,J,scale*u,scale*v)
                    if min(H@T.ravel())>=1 and min(T[:2,0])>=5: break
                    scale*=2
                assert scale<2**16
                TT=tuple(tuple(map(int,p)) for p in T)
                tt=tabs(*TT,4)
                print("low compressed",bb,len(ts),"expanded",TT,"full tableaux",tt,flush=True)
                if len(tt)==3:
                    for m in (2,3):
                        tm=tabs(*(tuple(m*a for a in b) for b in TT),30)
                        print("stretch",m,"count capped at 30",len(tm),flush=True)
                status="low" if len(tt)<4 else "compressed only"; break
            for tt in ts:
                jp,vec=pack(np.array(tt))
                assert jp in cases
                d=tuple(map(int,np.array(vec)-y[5:]))
                if jp==J and not any(d): continue
                B1,x1=data(np.r_[y[:5],vec],jp,u,v)
                assert np.array_equal(B1,B) and np.array_equal(x1,tt)
                r=req(jp,d); assert np.all(r<=s)
                new+=reg(jp,d,r)
            assert new; flush(n); hist["four tableaux"]+=1
        delctx(ctx); stats[status]+=1
        print("rows",tuple(i+3 for i in J),status,dict(hist),"moves",len(catalog),
              "seconds",round(time.monotonic()-start,2),flush=True)
        if status=="low" or time.monotonic()-start>264: break
    print("flag total",u,v,dict(stats),"of",len(cases),"SHA256",digest.hexdigest(),flush=True)
    return stats
for g in [(0,0),(0,1),(1,1)]:
    result=flag(*g)
    if result["low"] or time.monotonic()-start>264: break
```
