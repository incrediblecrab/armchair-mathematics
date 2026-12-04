```python
from itertools import accumulate, permutations, zip_longest
from functools import lru_cache
from fractions import Fraction as Q
from collections import Counter
from math import lcm
import ctypes as C, ctypes.util, time
import numpy as np

start = time.monotonic()
class Budget(Exception): pass
def clock():
    if time.monotonic()-start > 247: raise Budget

lib = C.CDLL(ctypes.util.find_library("z3"))
P,S,U,I = C.c_void_p,C.c_char_p,C.c_uint,C.c_int
def api(n,ret,*args):
    f=getattr(lib,"Z3_"+n); f.restype=ret; f.argtypes=args
    return f
cfg=api("mk_config",P); cfgdel=api("del_config",None,P)
setparam=api("set_param_value",None,P,S,S)
context=api("mk_context",P,P); ctxdel=api("del_context",None,P)
solver=api("mk_solver",P,P); sinc=api("solver_inc_ref",None,P,P)
parse=api("solver_from_string",None,P,P,S)
check=api("solver_check",I,P,P); model=api("solver_get_model",P,P,P)
minc=api("model_inc_ref",None,P,P)
evaluate=api("model_eval",C.c_bool,P,P,P,C.c_bool,C.POINTER(P))
symbol=api("mk_string_symbol",P,P,S); const=api("mk_const",P,P,P,P)
reals=api("mk_real_sort",P,P); ints=api("mk_int_sort",P,P)
numeral=api("get_numeral_string",S,P,P)
reason=api("solver_get_reason_unknown",S,P,P)
def solve(script,names,timeout):
    clock()
    cn=cfg(); setparam(cn,b"timeout",str(timeout).encode())
    ct=context(cn); cfgdel(cn)
    try:
        so=solver(ct); sinc(ct,so); parse(ct,so,script.encode()); res=check(ct,so)
        if res==-1: return "unsat",None
        if res!=1: return reason(ct,so).decode(),None
        mo=model(ct,so); minc(ct,mo)
        R,Z=reals(ct),ints(ct)
        out=[]
        for name,integer in names:
            x=const(ct,symbol(ct,name.encode()),Z if integer else R)
            ptr=P()
            assert evaluate(ct,mo,x,True,C.byref(ptr))
            out.append(Q(numeral(ct,ptr).decode()))
        return "sat",out
    finally:
        ctxdel(ct)

def num(x):
    return str(int(x)) if x>=0 else "(- %d)"%(-int(x))
def op(o,ts,ident):
    ts=list(ts)
    return ident if not ts else ts[0] if len(ts)==1 else "("+o+" "+" ".join(ts)+")"
def sm(ts): return op("+",ts,"0")
def OR(ts): return op("or",ts,"false")
def AND(ts): return op("and",ts,"true")
def times(a,x):
    return x if a==1 else "(- %s)"%x if a==-1 else "(* %s %s)"%(num(a),x)
def expr(row,names): return sm(times(int(row[j]),names[j]) for j in np.flatnonzero(row))
def decl(names,typ): return "".join("(declare-const %s %s)\n"%(s,typ) for s in names)
def ass(z): return "(assert "+z+")\n"
def le(a,b): return "(<= %s %s)"%(a,b)
def ge(a,b): return "(>= %s %s)"%(a,b)
def eq(a,b): return "(= %s %s)"%(a,b)
assert solve(decl(["s"],"Real")+ass(eq("s","0")),[("s",False)],1000)==("sat",[Q(0)])

def tabs(w,m,g,limit=5):
    n,k=len(w),len(m)
    steps=0
    @lru_cache(None)
    def rec(i,u,prev):
        nonlocal steps
        steps+=1
        if steps%1024==0: clock()
        if i==n: return ((),) if u==m else ()
        rem=n-i-1
        lo=[max(0,m[j+rem]-u[j]) if j+rem<k else 0 for j in range(k)]
        hi=[min(m[j]-u[j],u[j-1]-u[j]) if j else m[0]-u[0] for j in range(k)]
        if any(a>b for a,b in zip(lo,hi)): return ()
        L,H=[0]*(k+1),[0]*(k+1)
        for j in reversed(range(k)): L[j],H[j]=L[j+1]+lo[j],H[j+1]+hi[j]
        cap=[g[i-1]+s for s in (0,*accumulate(prev[:-1]))] if i else [w[i]]*k
        row=[0]*k; out=[]
        def fill(j,left):
            if j==k:
                x=tuple(row)
                for tail in rec(i+1,tuple(a+b for a,b in zip(u,x)),x):
                    out.append((x,)+tail)
                    if len(out)==limit: break
                return
            for z in range(max(lo[j],left-H[j+1]),min(hi[j],left-L[j+1],cap[j]-w[i]+left)+1):
                row[j]=z; fill(j+1,left-z)
                if len(out)==limit: break
        if L[0]<=w[i]<=H[0]: fill(0,w[i])
        return tuple(out)
    out=rec(0,(0,)*k,(0,)*k); rec.cache_clear()
    return out

def conj(p): return tuple(sum(a>=j for a in p) for j in range(1,max(p,default=0)+1))
def trans(B): return tuple(map(conj,B))
def add(p,q): return tuple(a+b for a,b in zip_longest(p,q,fillvalue=0))
def orientations(B):
    n=len(B[2])
    def norm(p):
        p=p+(0,)*(n-len(p))
        return tuple(a-p[-1] for a in p)
    def dual(p): return tuple(p[0]-a for a in p[::-1])
    a,b,c=map(norm,B)
    for x,y,z in permutations((a,b,dual(c))):
        v=dual(z); t,rem=divmod(sum(x)+sum(y)-sum(v),n)
        assert not rem and t>=0
        yield x,y,tuple(a+t for a in v)

@lru_cache(None)
def matrices(n):
    ij=[(i,j) for i in range(n) for j in range(i+1)]
    I,J=np.array(ij).T
    A=list(-np.eye(len(I),dtype=int)); gaps=[-1]*len(A)
    for i in range(n):
        for j in range(1,n):
            A.append(((I<=i)&(J==j)).astype(int)-((I<i)&(J==j-1)))
            gaps.append(-1)
    for i in range(n-1):
        for j in range(n):
            A.append(((I==i+1)&(J<=j)).astype(int)-((I==i)&(J<j)))
            gaps.append(i)
    A=np.array(A); gaps=np.array(gaps)
    forms,inv=np.unique(np.c_[-A,np.array([gaps==i for i in range(n-1)],dtype=int).T],
                        axis=0,return_inverse=True)
    inv=inv.ravel()
    K,L=np.array([(i,j) for i in range(1,n-1) for j in range(i)]).T
    G=np.array([((K==i)&(L==j)).astype(int)-((K==i-1)&(L==j))-
                ((K==i)&(L==j-1))+((K==i-1)&(L==j-1)) for i,j in ij])
    R=A@G
    F=np.array([I==i for i in range(n)]+[J==j for j in range(n)],dtype=int)
    assert not np.any(F@G)
    assert np.array_equal(np.array([((I<=i)&(J<=j)).astype(int) for i,j in zip(K,L)])@G,
                          np.eye(len(K),dtype=int))
    return I,J,K,L,A,gaps,forms,inv,G,R

@lru_cache(None)
def moves(n):
    R=matrices(n)[-1]
    adj=[set(np.flatnonzero(np.any(R[R[:,i]!=0]!=0,axis=0)))-{i} for i in range(R.shape[1])]
    groups={frozenset([i]) for i in range(R.shape[1])}
    out=[]
    for size in range(1,5):
        out.extend(R[:,list(g)].sum(axis=1).astype(np.int8) for g in groups)
        if size!=4: groups={g|{j} for g in groups for i in g for j in adj[i]-g}
    return np.array(out)

def audit(label,B,targets):
    l,m,v=B; n=len(v); w=tuple(b-a for a,b in zip(l,v)); g=tuple(a-b for a,b in zip(l,l[1:]))
    m=tuple(a for a in m if a)
    X=np.pad(np.array(tabs(w,m,g)),((0,0),(0,0),(0,n-len(m))))
    assert len(X)==4
    I,J,K,L,A,idx,forms,inv,G,R=matrices(n)
    S=X[:,I,J]; AS=A@S.T
    b=np.array([0 if t<0 else g[t] for t in idx])
    Z=X.cumsum(axis=1).cumsum(axis=2)[:,K,L]
    assert (b[:,None]>=AS).all() and np.array_equal((Z-Z[0])@G.T,S-S[0])
    YN=["y%d"%i for i in range(forms.shape[1])]
    ZN=["z%d"%i for i in range(len(K))]
    SN=["s%d"%i for i in range(len(forms))]
    AR=[expr(row,ZN) for row in R]
    posrows=R.any(axis=1)
    head={}
    for integer,typ in ((False,"Real"),(True,"Int")):
        head[integer]=decl(YN+SN,typ)+"".join(ass(eq(s,expr(f,YN)))+ass(ge(s,"0"))
                                                for s,f in zip(SN,forms))
    def demand(aa):
        d=aa-b
        return tuple(sorted({(int(inv[i]),int(d[i])) for i in np.flatnonzero(d>0)}))
    blocks=set()
    dr=moves(n)
    for a0 in range(4):
        for sg in (-1,1):
            ds=AS[:,a0]-b+sg*dr
            for d in ds[ds.max(axis=1)==1]:
                blocks.add(tuple(sorted({(int(inv[t]),1) for t in np.flatnonzero(d>0)})))
    for a in range(4):
        for h in range(4):
            for t in range(4):
                dem=demand(AS[:,a]+AS[:,h]-AS[:,t])
                if dem: blocks.add(dem)
    small=[]; index={}
    for d in sorted(blocks,key=lambda t:(len(t),t)):
        ss=frozenset(d)
        if any(t<=ss for x in d for t in index.get(x,())): continue
        small.append(d);index.setdefault(d[0],[]).append(ss)
    blocks=set(small)
    def clause(d):return ass(OR(le(SN[i],num(k-1)) for i,k in d))
    counts=Counter()
    for r in range(n-1):
        rr=np.flatnonzero(idx==r)
        for j,row in enumerate(rr):
            if targets is not None and (r+1,j+1) not in targets: continue
            e=int(AS[row].argmax()); kept=[i for i in range(4) if i!=e]
            if AS[row,kept].max()>=AS[row,e]:continue
            base=kept[0]; V=Z[kept]-Z[base]; u,vv=V[1:]
            a=int(np.flatnonzero(u)[0]); cs=np.flatnonzero(u[a]*vv-vv[a]*u)
            if not len(cs):continue
            c=int(cs[0]); det=int(u[a]*vv[c]-u[c]*vv[a])
            loss=int(b[row]-AS[row,e])+1
            baseb=b-AS[:,base]; av=AS[:,kept]-AS[:,base,None]
            need=av.max(axis=1)
            sub=""
            for t in rr:
                sub+=ass(ge("(- %s %s)"%(SN[inv[t]],SN[inv[row]]),
                            num(max(AS[t,e]-AS[row,e],need[t]-baseb[t]+loss))))
            # eps[t] is the post-cut slack above the maximum over the
            # three survivors. It is integral for every actual translate.
            eps=[sm([num(baseb[t]-need[t]),SN[inv[t]]]+
                    ([num(-loss),"(- %s)"%SN[inv[row]]] if idx[t]==r else [])) for t in range(len(A))]
            edges=[]
            for h in range(3):
                i,k=(h+1)%3,(h+2)%3
                rows=np.flatnonzero((av[:,i]==av[:,k])&(av[:,i]>av[:,h]))
                edges.append((h,i,k,rows))
            escaped=[AND(ge(eps[t],"1") for t in rows) for _,_,_,rows in edges]
            common=np.flatnonzero((av==0).all(axis=1)&posrows)
            # Every common-tight normal annihilates both plane directions.
            # Subtract plane components to impose z[a]=z[c]=0. A nonzero
            # transverse tangent can be rescaled to have norm at least one.
            tangent=AND([eq(ZN[a],"0"),eq(ZN[c],"0"),
                         OR(t for d in range(len(K)) if d not in (a,c)
                            for t in (ge(ZN[d],"1"),le(ZN[d],"(- 1)")))]
                        +[OR((ge(eps[t],"1"),le(AR[t],"0"))) for t in common])
            query=decl(ZN,"Real")+sub+ass(OR(escaped+[tangent]))
            extrahead=decl(ZN,"Int")+"".join(ass(OR("(distinct %s %s)"%(x,num(z))
                                for x,z in zip(ZN,q))) for q in Z-Z[base])
            integer=False; reason0="iteration cap"; newcount=0
            for it in range(35):
                clock()
                sc=head[integer]+query+"".join(map(clause,sorted(blocks)))
                st,val=solve(sc,[(x,integer) for x in YN]+[(x,False) for x in ZN],4500)
                if st=="unsat":
                    reason0="CLOSED";break
                if st!="sat":
                    reason0=st;break
                y=np.array(val[:len(YN)],dtype=object)
                direction=np.array(val[len(YN):],dtype=object)
                si=forms@y; sl=si[inv]
                raw=baseb+sl
                after=raw-(idx==r)*(loss+sl[row])
                assert (si>=0).all() and (after>=need).all()
                floors=np.array([int(x//1) for x in raw])
                extraquery=extrahead+"".join(ass(le(ar,num(y))) for ar,y,k in zip(AR,floors,posrows) if k)
                st,ex=solve(extraquery,[(x,True) for x in ZN],2400)
                if st=="sat":
                    d=np.array([int(x) for x in ex]);off=R@d
                    assert (off<=floors).all() and not any(np.array_equal(d,q) for q in Z-Z[base])
                    dirs=[d]+[d+s*(Z[h]-Z[t]) for h in range(4) for t in range(h) for s in (-1,1)]
                    for t in range(len(d)):
                        for sg in (-1,1):
                            v1=d.copy();v1[t]+=sg;dirs.append(v1)
                    before=len(blocks)
                    for d1 in dirs:
                        od=R@d1
                        if not (od<=floors).all() or any(np.array_equal(d1,q) for q in Z-Z[base]):continue
                        dem=demand(AS[:,base]+od)
                        assert dem and all(si[i]>=k for i,k in dem)
                        blocks.add(dem)
                    assert len(blocks)>before
                    newcount+=len(blocks)-before
                    continue
                if st!="unsat":
                    reason0="fifth search "+st;break
                if not all(v.denominator==1 for v in y):
                    integer=True;continue
                Y=np.zeros((n,n),dtype=int);Y[I,J]=[int(x) for x in y[:len(I)]]
                gg=np.array(g)+np.array([int(x) for x in y[len(I):]])
                gg[r]-=loss+int(sl[row])
                W=tuple(map(int,np.array(w)+Y.sum(axis=1)))
                M=tuple(int(x) for x in X[0].sum(axis=0)+Y.sum(axis=0) if x)
                lam=tuple(accumulate((0,)+tuple(map(int,gg[::-1]))))[::-1]
                nu=add(lam,W)
                actual=tabs(W,M,tuple(map(int,gg)),4)
                assert len(actual)==3 and set(actual)=={tuple(map(tuple,(X[h]+Y)[:,:len(M)])) for h in kept}
                for h,i,k,rows in edges:
                    if all(after[t]>need[t] for t in rows):
                        center,den,D=V[i]+V[k],2,V[i]+V[k]-2*V[h]
                        break
                else:
                    center,den,D=V.sum(axis=0),3,direction
                    assert D[a]==D[c]==0 and any(D)
                rate=R@D; left=den*after-R@center
                step=min([Q(1)]+[Q(x)/Q(z) for x,z in zip(left,rate) if z>0])/2
                assert step>0
                point=np.array([(Q(int(x))+step*Q(z))/den for x,z in zip(center,D)],dtype=object)
                alpha=(point[a]*vv[c]-point[c]*vv[a])/det
                beta=(point[c]*u[a]-point[a]*u[c])/det
                assert (R@point<=after).all() and (any(point!=alpha*u+beta*vv) or min(alpha,beta)<0 or alpha+beta>1)
                q=lcm(*(x.denominator for x in point))
                T=q*(X[base]+Y).astype(object)
                T[I,J]+=np.array([int(x*q) for x in G@point],dtype=object)
                print("COUNTEREXAMPLE",(lam,M,nu),"base tableaux",actual,"scale",q,
                      "outside scaled tableau",T.tolist(),"H(q)>=",(q+1)*(q+2)//2+1,flush=True)
                raise SystemExit
            counts[reason0]+=1
            print(reason0,label,"interface",r+1,"letter",j+1,"discard",e,
                  "iterations",it+1,"new fifth clauses",newcount,flush=True)
    print("job totals",label,dict(counts),flush=True)

near=((7,5,4,3,3,3,1,0),(6,6,5,2,2),(12,10,5,5,5,5,3,2))
base=((6,4,4,3,3,3),(6,6,3,3,3,1,1),(9,7,7,7,7,3,3,3))
other=tuple(add(x,y) for x,y in zip(base,trans(((6,1),(5,2),(8,5,1)))))
jobs=[("near':0",trans(near),0,None),("near:5",near,5,None),
      ("other':5",trans(other),5,None),("near':3",trans(near),3,None),
      ("other':3",trans(other),3,None),("other':4",trans(other),4,None)]
try:
    for label,B,i,t in jobs:
        audit(label,list(orientations(B))[i],t)
except Budget:
    print("time budget; only individually CLOSED tests count",flush=True)
```
