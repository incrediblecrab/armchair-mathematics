```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter
import ctypes as ct, ctypes.util, hashlib, re, time
import numpy as np

# Four-tableau pruning for the common leading PAIR, with arbitrary tails
# and no upper bound on a partition or deficit. Both input gaps after
# row 2 must be positive. No break of the output after row 2 is required.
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
H8=horns(8); H6=horns(6); assert len(H8)==8499
JS=list(combinations(range(6),2))
edges=[(i,k) for i in range(6) for k in range(min(i+1,5))]
ix=tuple(zip(*edges)); ne=len(edges); q=5+ne
Z=np.zeros(q,dtype=np.int32); E=np.eye(q,dtype=np.int32)
def data(y,J):
    a=np.r_[y[:5][::-1].cumsum()[::-1],0]
    x=np.zeros((6,6),dtype=np.int32); x[ix]=y[5:]
    inn=a.copy(); inn[list(J)]+=1
    return a,inn,x,x.sum(0),inn+x.sum(1)
def B(y,J,u=0,v=0):
    a,inn,x,b,c=data(y,J)
    t=a[0]+u; s=b[0]+v
    return tuple(tuple(map(int,p)) for p in ((t,t,*a),(s,s,*b),(t+s-1,t+s-1,*c)))
def S(y,J):
    a,inn,x,b,c=data(y,J); row=x.cumsum(1); vert=x.cumsum(0)
    return np.array(list(y[5:])+list(inn[:-1]-inn[1:])+
       [inn[i]-inn[i+1]+(row[i,k-1] if k else 0)-row[i+1,k]
        for i in range(5) for k in range(i+1)]+
       [vert[i-1,k-1]-vert[i,k] for k in range(1,5) for i in range(k,6)],dtype=np.int32)
# The omitted column inequalities for k>=i+1 in zero-based indexing
# use gamma_i>=gamma_(i+1) except k=i+1: this last one uses the FULL
# previous row but one, and is not automatic. Include it explicitly.
def slack(y,J):
    a,inn,x,b,c=data(y,J)
    return np.r_[S(y,J),[inn[i]-inn[i+1]+sum(x[i,:i+1])-sum(x[i+1,:i+2])
                          for i in range(5)]]
f={J:slack(Z,J) for J in JS}
F=np.array([slack(e,JS[0])-f[JS[0]] for e in E]).T
p0=np.array(sum(B(Z,JS[0]),()))
uv=(np.array(sum(B(Z,JS[0],1,1),()))-p0)
assert np.all(H8@uv>=0)
H=H8[H8@uv==0]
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
            for perm in permutations(rs[1:]):
                R=(rs[0],)+perm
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
    return [(jp,d,np.maximum(0,f[J]-f[jp]-F[:,5:]@d),n)
            for (jp,d),n in out.items()]
moves={J:cycles(J) for J in JS}
need={J:np.array([m[2] for m in moves[J]],dtype=np.int32) for J in JS}
print("projected Horn rows",len(H),"parent classes",len(JS),"short moves per parent",
      (min(map(len,moves.values())),max(map(len,moves.values()))),flush=True)

# Direct independent LR audit of the delayed-letter parent decomposition.
def allparents(y,J,cap):
    a,_,_,b,c=data(y,J); found=[]
    for jp in JS:
        inn=a.copy(); inn[list(jp)]+=1
        for tt in tabs(tuple(inn),tuple(b),tuple(c),cap-len(found)):
            found.append((jp,tuple(int(tt[i][k]) for i,k in edges)))
        if len(found)==cap: break
    return found
rng=np.random.default_rng(140414)
checks=0
for _ in range(2500):
    J=JS[int(rng.integers(len(JS)))]; y=rng.integers(0,3,size=q)
    a,inn,x,b,c=data(y,J)
    if min(slack(y,J))<0 or any(c[:-1]<c[1:]): continue
    T=B(y,J,2,2)
    if T[2][1]<T[2][2]: continue
    assert len(tabs(*T,7))==len(allparents(y,J,7))
    checks+=1
# Nonrandom audit, including low fibers.
for J in JS:
    for g in (0,1,2):
        y=Z.copy(); y[:5]=g
        for i in range(5): y[5+edges.index((i,i))]=g
        if min(slack(y,J))<0: continue
        T=B(y,J,3,3)
        assert len(tabs(*T,12))==len(allparents(y,J,12))
        checks+=1
print("independent eight-row audits",checks,flush=True)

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
def solve(J,budget):
    p=np.array(sum(B(Z,J),()))
    P=np.column_stack([p]+[np.array(sum(B(e,J),()))-p for e in E])
    h=H@P; h[:,0]-=1
    hs=compact(h)
    if hs is None: return "infeasible constants",0,{},None
    ha=np.array(hs,dtype=int); PP=P.reshape(3,8,q+1)
    ctx=mkctx(cfg)
    def smt(v): return ev(ctx,v.encode()).decode().strip()
    cmd=["(set-option :timeout 4200)"]+["(declare-const %s Int)"%s for s in names]
    cmd+=["(define-fun s%d () Int %s)"%(i,lin(np.r_[c,a])) for i,(c,a) in enumerate(zip(f[J],F))]
    cmd+=["(assert (>= s%d 0))"%i for i in range(len(f[J]))]
    cmd+=["(assert (>= x%d 0))"%i for i in range(5)]
    cost=[]
    for side in range(3):
        cc=[]
        for i,j in combinations(range(2,8),2):
            a=PP[side,i]-PP[side,j]
            if j==i+1: cmd.append("(assert (>= %s 0))"%lin(a))
            cc.append("(ite (= %s 0) 1 0)"%lin(a))
        cost+=cc
        cmd.append("(assert (<= (+ "+" ".join(cc)+") 8))")
    cmd.append("(assert (<= (+ "+" ".join(cost)+") 10))")
    D=(PP[0]+PP[1]-PP[2]).cumsum(0)
    cmd+=["(assert (>= %s %d))"%(lin(D[i]),2 if i<6 else 1) for i in range(2,7)]
    posted={i for i,h in enumerate(hs) if np.count_nonzero(h[1:])<=3}
    cmd+=["(assert (>= %s 0))"%lin(hs[i]) for i in sorted(posted)]
    assert smt("\n".join(cmd))==""
    catalog=set(); pending=[]; plus=[]; hist=Counter(); audit=hashlib.sha256()
    def reg(jp,d,req):
        key=jp,tuple(d)
        if key in catalog: return False
        catalog.add(key); name="m%d"%len(catalog)
        terms=[]
        for i in np.flatnonzero(req):
            if not np.any(F[i]):
                if f[J][i]<req[i]: return False
            else: terms.append("(>= s%d %d)"%(i,req[i]))
        t="true" if not terms else terms[0] if len(terms)==1 else "(and "+" ".join(terms)+")"
        pending.append("(define-fun %s () Bool %s)"%(name,t))
        if key<(J,(0,)*ne): pending.append("(assert (not %s))"%name)
        else: plus.append(name)
        audit.update(repr((key,tuple(map(int,req)))).encode()+b"\n")
        return True
    def flush(n):
        if len(plus)>n: pending.append("(assert ((_ at-most 2) "+" ".join(plus)+"))")
        assert smt("\n".join(pending))==""; pending.clear()
    for jp,d,req,n in moves[J]:
        if n==2: reg(jp,d,req)
    flush(0); t0=time.monotonic(); status="budget"
    for it in range(3000):
        if time.monotonic()-t0>budget: break
        res=smt("(check-sat)")
        if res!="sat": status=res; break
        val=smt("(get-value ("+" ".join(names)+"))")
        y=np.array(list(map(int,re.findall(r"\(x\d+ (\d+)\)",val))),dtype=int)
        assert len(y)==q and min(slack(y,J))>=0
        n=len(plus); s=slack(y,J)
        ok=np.flatnonzero(np.all(need[J]<=s,axis=1))
        if len(ok)>=3 or any((moves[J][i][0],moves[J][i][1])<(J,(0,)*ne) for i in ok):
            new=0
            for i in ok:
                jp,d,r,_=moves[J][i]; new+=reg(jp,d,r)
            assert new; flush(n); hist["local moves"]+=1; continue
        bad=np.flatnonzero(ha[:,0]+ha[:,1:]@y<0)
        if len(bad):
            assert not any(i in posted for i in bad)
            posted.update(bad.tolist())
            assert smt("\n".join("(assert (>= %s 0))"%lin(hs[i]) for i in bad))==""
            hist["Horn"]+=1; continue
        cert=allparents(y,J,4)
        if len(cert)<4:
            g=1
            while True:
                T=B(y,J,g,g)
                if (T[2][1]>T[2][2] and min(T[0][0],T[1][0])>=5
                    and min(H8@np.array(sum(T,())))>=1): break
                g*=2
            actual=tabs(*T,4); assert len(actual)==len(cert)
            print("LOW",J,T,"all row multiplicities",actual,flush=True)
            print("doubled count capped at 7",len(tabs(*(tuple(2*i for i in p) for p in T),7)),flush=True)
            status="low"; break
        new=0
        for jp,v in cert:
            d=tuple(map(int,np.array(v)-y[5:]))
            if jp==J and not any(d): continue
            r=np.maximum(0,f[J]-f[jp]-F[:,5:]@d)
            assert np.all(r<=s)
            new+=reg(jp,d,r)
        assert new; flush(n); hist["four tableaux"]+=1
    delctx(ctx)
    return status,len(catalog),dict(hist),audit.hexdigest()
stats=Counter()
for ii,J in enumerate(reversed(JS)):
    remain=260-(time.monotonic()-start)
    if remain<3: break
    st,n,h,sha=solve(J,max(3,min(55,remain/(len(JS)-ii))))
    stats[st]+=1
    print("canonical delayed rows",tuple(i+3 for i in J),st,"moves",n,h,"SHA256",sha,
          "seconds",round(time.monotonic()-start,2),flush=True)
    if st=="low": break
print("TOTAL",dict(stats),flush=True)
```
