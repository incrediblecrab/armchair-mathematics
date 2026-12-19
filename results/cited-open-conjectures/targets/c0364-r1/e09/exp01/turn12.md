```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter
import ctypes as ct, ctypes.util, hashlib, re, time
import numpy as np

# Test the whole delta_1=delta_7=1 slice, not just selected supports.
# Use four-tableau pruning in tableau coordinates. The canonical tableau
# of a low fiber must have no decreasing move and at most two increasing
# moves. Both statements are necessary, regardless of move completeness.
start=time.monotonic()
@lru_cache(maxsize=24000)
def lr(l,m,n,cap):
    if (sum(l)+sum(m)!=sum(n) or any(x>y for x,y in zip(l,n)) or
        any(min(p)<0 or any(a<b for a,b in zip(p,p[1:])) for p in (l,m,n))):
        return ()
    N=len(n); out=[]; path=[]
    def visit(i,used,prev):
        if i==N:
            out.append(tuple(path)); return
        w=n[i]-l[i]
        lim=[min(m[k]-used[k],used[k-1]-used[k] if k else w) for k in range(i+1)]
        suf=[0]*(i+2)
        for k in reversed(range(i+1)): suf[k]=suf[k+1]+lim[k]
        acc=[]; off=l[i-1]-l[i] if i else w
        def row(k,left):
            if k>i:
                if left: return
                new=tuple(used[j]+(acc[j] if j<=i else 0) for j in range(N))
                path.append(tuple(acc)+(0,)*(N-len(acc)))
                visit(i+1,new,tuple(np.cumsum(acc).tolist()))
                path.pop(); return
            hi=lim[k]
            if i: hi=min(hi,off+(prev[k-1] if k else 0)-(w-left))
            for z in range(max(0,left-suf[k+1]),min(hi,left)+1):
                acc.append(z); row(k+1,left-z); acc.pop()
                if len(out)==cap: break
        if w<=suf[0]: row(0,w)
    visit(0,(0,)*N,())
    return tuple(out)
def hornmat():
    rows=[]
    for r in range(1,8):
        S=list(combinations(range(8),r))
        sh={s:tuple(v-i for i,v in reversed(list(enumerate(s)))) for s in S}
        idx={s:tuple(int(j in s) for j in range(8)) for s in S}
        by={}
        for s in S: by.setdefault(sum(sh[s]),[]).append(s)
        for a,b in product(S,repeat=2):
            for c in by.get(sum(sh[a])+sum(sh[b]),()):
                if len(lr(sh[a],sh[b],sh[c],2))==1:
                    rows.append(idx[a]+idx[b]+tuple(-i for i in idx[c]))
    return np.array(rows,dtype=np.int32)
H=hornmat(); assert len(H)==8499

# Rows 2..7 and letters 2..7 form a triangular array x. The bottom
# row has one letter k, and p specifies the unique delayed 1. Here p,k
# are zero-based in the FULL array. Class information, lambda gaps and
# the first mu gap determine the eight-row tableau without ambiguity.
edges=[(i,j) for i in range(1,7) for j in range(1,i+1)]
ix=tuple(zip(*edges))
classes=[(p,k) for p in range(1,7) for k in range(1,7)]+[(7,0)]
q=8+len(edges); Z=np.zeros(q,dtype=np.int32); E=np.eye(q,dtype=np.int32)
def data(y,pk):
    p,k=pk
    x=np.zeros((8,8),dtype=np.int32)
    x[ix]=y[8:]; x[p,0]=1; x[7,k]=1
    x[0,0]=x[:,1].sum()+y[7]-1
    l=np.r_[y[:7][::-1].cumsum()[::-1],0]
    m=x.sum(0); n=l+x.sum(1)
    return x,np.array([l,m,n],dtype=np.int32)
def S(y,pk):
    x,B=data(y,pk)
    h=list(y[8:])
    # All other x entries are fixed or the boundary's first row length.
    # These are precisely the possibly nonautomatic column and reading
    # word comparisons; the missing diagonal column test is n_i>=n_i+1.
    prefix=x.cumsum(1); vert=x.cumsum(0)
    for i in range(1,8):
        for j in range(i):
            h.append(y[i-1]+(prefix[i-1,j-1] if j else 0)-prefix[i,j])
    for j in range(1,7):
        for i in range(j,8):
            h.append(vert[i-1,j-1]-vert[i,j])
    return np.array(h,dtype=np.int32)
base={pk:S(Z,pk) for pk in classes}
F=np.array([S(e,classes[0])-base[classes[0]] for e in E]).T
assert all(np.array_equal(S(E[-1],pk)-base[pk],F[:,-1]) for pk in classes)

# All rectangles and six-edge cycles, in either orientation, including
# moves between bottom-letter classes and delayed-one classes.
def movelist(pk):
    p,k=pk; out={}
    ed={(i,j) for i in range(1,8) for j in range(min(i,6)+1)}
    for n in (2,3):
        for rs in combinations(range(1,8),n):
            for perm in permutations(rs[1:]):
                R=(rs[0],)+perm
                opts=[range(min(R[t],R[(t+1)%n],6)+1) for t in range(n)]
                for cols in product(*opts):
                    if len(set(cols))!=n: continue
                    pp,kk=p,k; dx={}
                    for t,j in enumerate(cols):
                        i,ii=R[t],R[(t+1)%n]
                        if (j==0 and i!=p) or (i==7 and j!=k): break
                        if j==0: pp=ii
                        if ii==7: kk=j
                        dx[i,j]=-1; dx[ii,j]=1
                    else:
                        w=tuple(dx.get(e,0) for e in edges); ppkk=(pp,kk)
                        assert ppkk in base
                        out[ppkk,w]=n
    ans=[]
    for (p2,d),n in out.items():
        need=np.maximum(0,base[pk]-base[p2]-F[:,8:]@d)
        neg=(p2,d)<(pk,(0,)*len(d))
        ans.append((p2,d,need,neg,n))
    return ans
moves={pk:movelist(pk) for pk in classes}
needs={pk:np.array([m[2] for m in moves[pk]],dtype=np.int32) for pk in classes}
print("tie classes",len(classes),"moves per class range",
      min(map(len,moves.values())),max(map(len,moves.values())),
      "preparation seconds",round(time.monotonic()-start,2),flush=True)

z=ct.CDLL(ctypes.util.find_library("z3")); ptr=ct.c_void_p; cs=ct.c_char_p
def api(n,ret,*args):
    f=getattr(z,"Z3_"+n); f.restype=ret; f.argtypes=args
    return f
cfg=api("mk_config",ptr)(); mkctx=api("mk_context",ptr,ptr)
delctx=api("del_context",None,ptr); ev=api("eval_smtlib2_string",cs,ptr,cs)
names=["x%d"%i for i in range(q)]
def lin(h):
    terms=[str(h[0])] if h[0] else []
    for a,s in zip(h[1:],names):
        if a: terms.append(s if a==1 else "(* %d %s)"%(a,s))
    return "0" if not terms else terms[0] if len(terms)==1 else "(+ "+" ".join(terms)+")"
def compact(ar):
    den=np.gcd.reduce(np.abs(ar[:,1:]),axis=1)
    if np.any((den==0)&(ar[:,0]<0)): return None
    h=ar[den>0]//den[den>0,None]
    by={}
    for row in h:
        a=tuple(map(int,row[1:])); c=int(row[0]); by[a]=min(by.get(a,c),c)
    return [(v,)+k for k,v in sorted(by.items())]
def asB(B): return tuple(tuple(map(int,p)) for p in B)
def key(x):
    x=np.array(x); return (int(np.argmax(x[1:,0]))+1,int(np.argmax(x[7]))),tuple(map(int,x[ix]))

def run(pk,budget):
    f=base[pk]; P0=data(Z,pk)[1]
    P=np.stack([P0]+[data(e,pk)[1]-P0 for e in E],axis=-1)
    hh=H@P.reshape(24,q+1); hh[:,0]-=1
    hs=compact(hh)
    if hs is None: return "infeasible constants",0,0,""
    Ha=np.array(hs,dtype=int)
    ctx=mkctx(cfg)
    def smt(cmd): return ev(ctx,cmd.encode()).decode().strip()
    cmd=["(set-option :timeout 4500)"]+["(declare-const %s Int)"%s for s in names]
    cmd+=["(define-fun s%d () Int %s)"%(i,lin(np.r_[c,a])) for i,(c,a) in enumerate(zip(f,F))]
    cmd+=["(assert (>= s%d 0))"%i for i in range(len(f))]
    cmd+=["(assert (>= x%d 0))"%i for i in range(8)]
    cost=[]
    for r in range(3):
        costr=[]
        for i,j in combinations(range(8),2):
            g=P[r,i]-P[r,j]
            if j==i+1: cmd.append("(assert (>= %s 0))"%lin(g))
            costr.append("(ite (= %s 0) 1 0)"%lin(g))
        cost.extend(costr)
        cmd.append("(assert (<= (+ "+" ".join(costr)+") 9))")
    cmd.append("(assert (<= (+ "+" ".join(cost)+") 13))")
    for r in (0,1): cmd.append("(assert (>= %s 5))"%lin(P[r,0]))
    dl=(P[0]+P[1]-P[2]).cumsum(0)
    for i in range(1,6): cmd.append("(assert (>= %s 2))"%lin(dl[i]))
    posted={i for i,h in enumerate(hs) if np.count_nonzero(h[1:])<=3}
    cmd+=["(assert (>= %s 0))"%lin(hs[i]) for i in sorted(posted)]
    assert smt("\n".join(cmd))==""
    catalog=set(); pos=[]; pending=[]; digest=hashlib.sha256()
    def reg(p2,d,need,neg):
        tup=p2,tuple(d)
        if tup in catalog: return False
        catalog.add(tup); name="m%d"%len(catalog)
        terms=[]
        for i in np.flatnonzero(need):
            if not np.any(F[i]):
                if f[i]<need[i]: return False
            else: terms.append("(>= s%d %d)"%(i,need[i]))
        t="true" if not terms else terms[0] if len(terms)==1 else "(and "+" ".join(terms)+")"
        pending.append("(define-fun %s () Bool %s)"%(name,t))
        if neg: pending.append("(assert (not %s))"%name)
        else: pos.append(name)
        digest.update(repr((p2,tuple(d),tuple(map(int,need)),neg)).encode()+b"\n")
        return True
    def flush(npos):
        if len(pos)>npos: pending.append("(assert ((_ at-most 2) "+" ".join(pos)+"))")
        assert smt("\n".join(pending))==""; pending.clear()
    for p2,d,need,neg,n in moves[pk]:
        if n==2: reg(p2,d,need,neg)
    flush(0)
    ctr=Counter(); t0=time.monotonic(); status="budget"
    for it in range(2000):
        if time.monotonic()-t0>budget: break
        st=smt("(check-sat)")
        if st!="sat": status=st; break
        vals=smt("(get-value ("+" ".join(names)+"))")
        y=np.array(list(map(int,re.findall(r"\(x\d+ (\d+)\)",vals))),dtype=np.int32)
        assert len(y)==q and min(S(y,pk))>=0
        # First use cheap displacement certificates; only ask for missing
        # Horn rows or expensive LR enumeration when no local cut exists.
        ok=np.flatnonzero(np.all(needs[pk]<=S(y,pk),axis=1))
        npos=len(pos); new=0
        if any(moves[pk][i][3] for i in ok) or len(ok)>=3:
            for i in ok:
                p2,d,need,neg,_=moves[pk][i]; new+=reg(p2,d,need,neg)
            assert new; flush(npos); ctr["cycle"]+=1; continue
        bad=np.flatnonzero(Ha[:,0]+Ha[:,1:]@y<0)
        if len(bad):
            assert all(i not in posted for i in bad)
            posted.update(bad.tolist())
            assert smt("\n".join("(assert (>= %s 0))"%lin(hs[i]) for i in bad))==""
            ctr["Horn"]+=1; continue
        x,B=data(y,pk); B=asB(B); ts=lr(*B,4)
        assert key(x)==(pk,tuple(y[8:]))
        if len(ts)<4:
            print("LOW",pk,B,"row multiplicities",ts,flush=True)
            for m in (2,3):
                bm=tuple(tuple(a*m for a in b) for b in B)
                tm=lr(*bm,1000); print("stretch",m,"count capped at 1000",len(tm),flush=True)
            status="low"; break
        for tt in ts:
            p2,v=key(tt); d=tuple(map(int,np.array(v)-y[8:]))
            if p2==pk and not any(d): continue
            assert np.array_equal(data(np.r_[y[:8],v],p2)[0],tt)
            need=np.maximum(0,f-base[p2]-F[:,8:]@d)
            assert np.all(need<=S(y,pk))
            new+=reg(p2,d,need,(p2,v)<key(x))
        assert new; flush(npos); ctr["tableaux"]+=1
    delctx(ctx)
    return status,dict(ctr),len(catalog),digest.hexdigest()

# Closing a class here excludes a low fiber whose lexicographically
# smallest tableau belongs to that class. All 37 are needed for closure.
order=sorted(classes,key=lambda pk:(pk!=(7,0),-pk[0],pk[1]))
stats=Counter(); audit=hashlib.sha256()
for pk in order:
    if time.monotonic()-start>252: break
    st,ctrs,n,sha=run(pk,8)
    stats[st]+=1; audit.update(repr((pk,st,ctrs,n,sha)).encode())
    print("delayed row, bottom letter",(pk[0]+1,pk[1]+1),st,ctrs,"moves",n,
          "seconds",round(time.monotonic()-start,2),flush=True)
    if st=="low": break
print("TOTAL",dict(stats),"audit",audit.hexdigest(),flush=True)
```
