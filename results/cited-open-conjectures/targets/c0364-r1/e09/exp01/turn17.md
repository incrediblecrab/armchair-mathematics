```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter
import ctypes as ct, ctypes.util, hashlib, re, time
import numpy as np

# Complete the two unresolved second-gap flags of the common leading pair.
# Work with actual tail tableaux, not with a possibly nonpartition
# compressed eight-row boundary. A positive gap after row 2 on either
# input is a paired-column direction of height two.
start=time.monotonic()

@lru_cache(maxsize=24000)
def tabs(l,m,n,cap):
    if (sum(l)+sum(m)!=sum(n) or any(x>y for x,y in zip(l,n))
        or any(min(p)<0 or any(a<b for a,b in zip(p,p[1:])) for p in (l,m,n))):
        return ()
    N=len(n); out=[]; path=[]
    def visit(i,used,prev):
        if i==N:
            out.append(tuple(path)); return
        w=n[i]-l[i]
        capk=[min(m[k]-used[k],used[k-1]-used[k] if k else w) for k in range(i+1)]
        tail=[0]*(i+2)
        for k in reversed(range(i+1)): tail[k]=tail[k+1]+capk[k]
        acc=[]
        def row(k,left):
            if k>i:
                if not left:
                    path.append(tuple(acc)+(0,)*(N-i-1))
                    visit(i+1,tuple(a+b for a,b in zip(used,path[-1])),tuple(np.cumsum(acc)))
                    path.pop()
                return
            hi=min(capk[k],left)
            if i: hi=min(hi,l[i-1]-l[i]+(prev[k-1] if k else 0)-(w-left))
            for z in range(max(0,left-tail[k+1]),hi+1):
                acc.append(z); row(k+1,left-z); acc.pop()
                if len(out)==cap: break
        if w<=tail[0]: row(0,w)
    visit(0,(0,)*N,())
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

def data(y,J):
    a=np.r_[y[:5][::-1].cumsum()[::-1],0]
    x=np.zeros((6,6),dtype=np.int32); x[ix]=y[5:]
    inn=a.copy(); inn[list(J)]+=1
    return a,inn,x,x.sum(0),inn+x.sum(1)
def B(y,J,u,v):
    a,inn,x,b,c=data(y,J)
    t=a[0]+u; s=b[0]+v
    return tuple(tuple(map(int,p)) for p in ((t,t,*a),(s,s,*b),(t+s-1,t+s-1,*c)))
def S(y,J):
    a,inn,x,b,c=data(y,J); row=x.cumsum(1); vert=x.cumsum(0)
    return np.array(list(y[5:])+list(inn[:-1]-inn[1:])+
       [inn[i]-inn[i+1]+(row[i,k-1] if k else 0)-row[i+1,k]
        for i in range(5) for k in range(i+2)]+
       [vert[i-1,k-1]-vert[i,k] for k in range(1,5) for i in range(k,6)]+
       [sum(x[j+1:,0]) for j in range(6)],dtype=np.int32)
# J's two low boxes are 1 then 2, necessarily in distinct rows.
# A low box in the first tail row is forbidden at zero lambda gap.
# At zero mu gap, all threes cannot occur before the delayed two:
# the sole additional condition is sum_{i>J[1]} x[i,0] >= 1.
# Other column and word comparisons are exactly those of the LR parent.
f={J:S(Z,J) for J in JS}; F=np.array([S(e,JS[0])-f[JS[0]] for e in E]).T
def thresh(J,v):
    t=np.zeros(len(F),dtype=int)
    if not v: t[len(t)-6+J[1]]=1
    return t
def candidates(u,v):
    return [J for J in JS if (u or J[0]>0) and (v or J[1]<5)]
def four(y,J,u,v):
    a,_,_,b,c=data(y,J); out=[]
    for jp in candidates(u,v):
        inn=a.copy(); inn[list(jp)]+=1
        # Apply the last-three condition DURING enumeration: merely
        # filtering the first four unconstrained tableaux is unsound.
        tt=restricted(tuple(inn),tuple(b),tuple(c),jp[1] if not v else -1,4-len(out))
        out.extend((jp,tuple(t[i][k] for i,k in edges)) for t in tt)
        if len(out)==4: break
    return out

@lru_cache(maxsize=20000)
def restricted(l,m,n,j,cap):
    if j<0: return tabs(l,m,n,cap)
    if (sum(l)+sum(m)!=sum(n) or any(x>y for x,y in zip(l,n))
        or any(min(p)<0 or any(a<b for a,b in zip(p,p[1:])) for p in (l,m,n))):
        return ()
    out=[]; path=[]
    def visit(i,used,prev):
        if i==j+1 and used[0]>=m[0]: return
        if i==6:
            out.append(tuple(path)); return
        w=n[i]-l[i]
        lim=[min(m[k]-used[k],used[k-1]-used[k] if k else w) for k in range(i+1)]
        suf=[0]*(i+2)
        for k in reversed(range(i+1)): suf[k]=suf[k+1]+lim[k]
        acc=[]
        def row(k,left):
            if k>i:
                if not left:
                    path.append(tuple(acc)+(0,)*(5-i))
                    visit(i+1,tuple(a+b for a,b in zip(used,path[-1])),tuple(np.cumsum(acc)))
                    path.pop()
                return
            hi=min(lim[k],left)
            if i: hi=min(hi,l[i-1]-l[i]+(prev[k-1] if k else 0)-(w-left))
            for t in range(max(0,left-suf[k+1]),hi+1):
                acc.append(t); row(k+1,left-t); acc.pop()
                if len(out)==cap: break
        if w<=suf[0]: row(0,w)
    visit(0,(0,)*6,())
    return tuple(out)

def compact(ar):
    den=np.gcd.reduce(np.abs(ar[:,1:]),axis=1)
    if np.any((den==0)&(ar[:,0]<0)): return None
    h=ar[den>0]//den[den>0,None]
    by={}
    for row in h:
        a=tuple(map(int,row[1:])); c=int(row[0]); by[a]=min(by.get(a,c),c)
    return sorted((v,)+k for k,v in by.items())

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
                    else: out[tuple(sorted(JJ)),tuple(d.get(e,0) for e in edges)]=n
    return [(jp,d,n) for (jp,d),n in out.items()]
mov={J:cycles(J) for J in JS}

# Exhaustive direct audits on a grid of small tail boundaries, including
# nonempty zero-gap examples and cases where the extra ballot test matters.
audit=Counter(); digest=hashlib.sha256()
ss=[tuple(int(i<h)+int(i<k) for i in range(6)) for h in range(6) for k in range(h+1)]
for a,b in product(ss,repeat=2):
    if a[0]+b[0]<2: continue
    for J in JS:
        y=Z.copy(); y[:5]=np.array(a[:-1])-a[1:]
        for k in range(5): y[5+edges.index((k,k))]=b[k]
        for u,v in ((0,0),(0,1),(1,0),(1,1)):
            T=B(y,J,u,v)
            if T[2][1]<T[2][2]: continue
            root=four(y,J,u,v); actual=tabs(*T,4)
            assert len(root)==len(actual),(T,u,v,J,root,actual)
            audit[u,v,len(actual)]+=1
            digest.update(repr((T,u,v,len(actual))).encode()+b"\n")
print("small boundary audits (with multiplicities)",sorted(audit.items()),
      "SHA256",digest.hexdigest(),"seconds",round(time.monotonic()-start,2),flush=True)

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
def run(J,u,v,budget):
    orig=np.array(sum(B(Z,J,u,v),()))
    ray=np.array(sum(B(Z,J,2*u,2*v),()))-orig
    P=np.column_stack([orig]+[np.array(sum(B(e,J,u,v),()))-orig for e in E])
    hp=H@ray; assert min(hp)>=0
    hh=H[hp==0]@P; hh[:,0]-=1
    hs=compact(hh)
    if hs is None: return "empty",0,{},None
    ha=np.array(hs,dtype=int); PP=P.reshape(3,8,q+1); rr=ray.reshape(3,8)
    base=f[J]-thresh(J,v)
    ctx=mkctx(cfg)
    def smt(cmd): return ev(ctx,cmd.encode()).decode().strip()
    cmd=["(set-option :timeout 5500)"]+["(declare-const %s Int)"%s for s in names]
    cmd+=["(define-fun s%d () Int %s)"%(i,lin(np.r_[c,a])) for i,(c,a) in enumerate(zip(base,F))]
    cmd+=["(assert (>= s%d 0))"%i for i in range(len(F))]
    cmd+=["(assert (>= x%d 0))"%i for i in range(5)]
    cost=[]
    for side in range(3):
        cc=[]
        for i,j in combinations(range(8),2):
            if rr[side,i]!=rr[side,j]: continue
            a=PP[side,i]-PP[side,j]
            if j==i+1: cmd.append("(assert (>= %s 0))"%lin(a))
            cc.append("(ite (= %s 0) 1 0)"%lin(a))
        cost+=cc
        cmd.append("(assert (<= (+ "+" ".join(cc)+") 9))")
        if side<2 and not rr[side,0]: cmd.append("(assert (>= %s 5))"%lin(PP[side,0]))
    cmd.append("(assert (<= (+ "+" ".join(cost)+") 13))")
    df=(PP[0]+PP[1]-PP[2]).cumsum(0)
    cmd+=["(assert (>= %s %d))"%(lin(df[i]),2 if i<6 else 1) for i in range(2,7)]
    posted={i for i,h in enumerate(hs) if np.count_nonzero(h[1:])<=3}
    cmd+=["(assert (>= %s 0))"%lin(hs[i]) for i in sorted(posted)]
    assert smt("\n".join(cmd))==""
    catalog=set(); pending=[]; plus=[]; hist=Counter(); audit=hashlib.sha256()
    def req(jp,d): return np.maximum(0,base-f[jp]+thresh(jp,v)-F[:,5:]@d)
    def reg(jp,d,r):
        key=jp,tuple(d)
        if key in catalog: return False
        catalog.add(key); name="m%d"%len(catalog)
        terms=[]
        for i in np.flatnonzero(r):
            if not np.any(F[i]):
                if base[i]<r[i]: return False
            else: terms.append("(>= s%d %d)"%(i,r[i]))
        t="true" if not terms else terms[0] if len(terms)==1 else "(and "+" ".join(terms)+")"
        pending.append("(define-fun %s () Bool %s)"%(name,t))
        if key<(J,(0,)*ne): pending.append("(assert (not %s))"%name)
        else: plus.append(name)
        audit.update(repr((key,tuple(map(int,r)))).encode()+b"\n")
        return True
    def flush(n):
        if len(plus)>n: pending.append("(assert ((_ at-most 2) "+" ".join(plus)+"))")
        assert smt("\n".join(pending))==""; pending.clear()
    moves=[(jp,d,req(jp,d),n) for jp,d,n in mov[J] if jp in candidates(u,v)]
    need=np.array([m[2] for m in moves],dtype=int)
    for jp,d,r,n in moves:
        if n==2: reg(jp,d,r)
    flush(0); t0=time.monotonic(); status="budget"
    for it in range(4000):
        if time.monotonic()-t0>budget: break
        st=smt("(check-sat)")
        if st!="sat": status=st; break
        val=smt("(get-value ("+" ".join(names)+"))")
        y=np.array(list(map(int,re.findall(r"\(x\d+ (\d+)\)",val))),dtype=int)
        assert len(y)==q
        s=base+F@y; assert min(s)>=0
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
        cert=four(y,J,u,v)
        if len(cert)<4:
            g=1
            while g<2**16:
                T=B(y,J,g*u,g*v)
                if (T[2][1]>=T[2][2] and min(H@np.array(sum(T,())))>=1
                    and min(T[0][0],T[1][0])>=5): break
                g*=2
            assert g<2**16
            actual=tabs(*T,4); assert len(actual)==len(cert)
            print("LOW",J,T,"all row multiplicities",actual,flush=True)
            print("doubling capped at 7",len(tabs(*(tuple(2*a for a in b) for b in T),7)),flush=True)
            status="low"; break
        for jp,vec in cert:
            d=tuple(map(int,np.array(vec)-y[5:]))
            if jp==J and not any(d): continue
            r=req(jp,d); assert np.all(r<=s)
            new+=reg(jp,d,r)
        assert new; flush(n); hist["four tableaux"]+=1
    delctx(ctx)
    return status,len(catalog),dict(hist),audit.hexdigest()

# Retest every class: the projected parent formulation is independent
# of the full-array search. Input swap supplies the flags (1,0).
jobs=[(u,v,J) for u,v in ((0,0),(0,1)) for J in reversed(candidates(u,v))]
stats=Counter()
for ii,(u,v,J) in enumerate(jobs):
    remain=258-(time.monotonic()-start)
    if remain<3: break
    st,n,h,sha=run(J,u,v,max(3,min(55,remain/(len(jobs)-ii))))
    stats[u,v,st]+=1
    print("second-gap flags",u,v,"delayed rows",tuple(i+3 for i in J),
          st,"moves",n,h,"SHA256",sha,"seconds",round(time.monotonic()-start,2),flush=True)
    if st=="low": break
print("TOTAL",dict(stats),flush=True)
```
