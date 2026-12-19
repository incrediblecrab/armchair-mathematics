```python
from itertools import accumulate, permutations, zip_longest
from functools import lru_cache
from fractions import Fraction as Q
from collections import Counter
import ctypes as C, ctypes.util, time
import numpy as np

start = time.monotonic()
class Budget(Exception): pass
def clock():
    if time.monotonic()-start > 242: raise Budget

# Exact SMT over linear arithmetic. Real translation parameters in the first
# pass are a relaxation; every fifth-tableau clause is valid for integral ones.
path = ctypes.util.find_library("z3")
if not path:
    try:
        import z3
        from z3.z3core import _lib
        path = _lib._name
    except (ImportError, AttributeError):
        print("Exact SMT backend unavailable; no new exclusion.")
        raise SystemExit
lib = C.CDLL(path)
P, S, U, I = C.c_void_p, C.c_char_p, C.c_uint, C.c_int
def api(n,ret,*args):
    f=getattr(lib,"Z3_"+n)
    f.restype=ret; f.argtypes=args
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
def solve(script, names, timeout=3600):
    clock()
    cn=cfg(); setparam(cn,b"timeout",str(timeout).encode())
    ct=context(cn); cfgdel(cn)
    try:
        so=solver(ct); sinc(ct,so)
        parse(ct,so,script.encode())
        res=check(ct,so)
        if res==-1: return "unsat",None
        if res!=1: return "unknown:"+reason(ct,so).decode(),None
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
    x=int(x)
    return str(x) if x>=0 else "(- %d)"%(-x)
def sm(ts):
    ts=list(ts)
    return "0" if not ts else ts[0] if len(ts)==1 else "(+ "+" ".join(ts)+")"
def mul(a,x):
    return x if a==1 else "(- "+x+")" if a==-1 else "(* "+num(a)+" "+x+")"
def expr(row,names):
    return sm(mul(int(row[j]),names[j]) for j in np.flatnonzero(row))
def OR(ts):
    ts=list(ts)
    return "false" if not ts else ts[0] if len(ts)==1 else "(or "+" ".join(ts)+")"
def decl(names,typ):
    return "".join("(declare-const %s %s)\n"%(s,typ) for s in names)
def ass(s): return "(assert "+s+")\n"
def le(a,b): return "(<= "+a+" "+b+")"
def ge(a,b): return "(>= "+a+" "+b+")"
def tabs(w,m,g,limit=5):
    n,k=len(w),len(m)
    @lru_cache(None)
    def rec(i,u,prev):
        if i==n: return ((),) if u==m else ()
        rem=n-i-1
        lo=[max(0,m[j+rem]-u[j]) if j+rem<k else 0 for j in range(k)]
        hi=[min(m[j]-u[j],u[j-1]-u[j]) if j else m[0]-u[0] for j in range(k)]
        if any(a>b for a,b in zip(lo,hi)): return ()
        L,H=[0]*(k+1),[0]*(k+1)
        for j in reversed(range(k)):
            L[j],H[j]=L[j+1]+lo[j],H[j+1]+hi[j]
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
    par=np.c_[-A,np.array([gaps==i for i in range(n-1)],dtype=int).T]
    forms,inv=np.unique(par,axis=0,return_inverse=True)
    interior=[(i,j) for i in range(1,n-1) for j in range(i)]
    K,L=np.array(interior).T
    G=np.array([((K==i)&(L==j)).astype(int)-((K==i-1)&(L==j))-
                ((K==i)&(L==j-1))+((K==i-1)&(L==j-1)) for i,j in ij])
    R=A@G
    return I,J,K,L,A,gaps,forms,inv,G,R

def audit(label,B,targets):
    l,m,v=B; n=len(v); w=tuple(b-a for a,b in zip(l,v)); g=tuple(a-b for a,b in zip(l,l[1:]))
    m=tuple(a for a in m if a)
    X=np.pad(np.array(tabs(w,m,g)),((0,0),(0,0),(0,n-len(m))))
    assert len(X)==4
    I,J,K,L,A,idx,forms,inv,G,R=matrices(n)
    S=X[:,I,J]; AS=A@S.T
    b=np.array([0 if t<0 else g[t] for t in idx])
    assert (b[:,None]>=AS).all()
    Z0=X.cumsum(axis=1).cumsum(axis=2)[:,K,L]
    assert np.array_equal((Z0-Z0[0])@G.T,S-S[0])
    YN=["y%d"%i for i in range(forms.shape[1])]
    ZN=["z%d"%i for i in range(len(K))]
    SN=["s%d"%i for i in range(len(forms))]
    AR=[expr(row,ZN) for row in R]
    posrows=R.any(axis=1)
    def demand(aa):
        d=aa-b
        return tuple(sorted({(int(inv[i]),int(d[i])) for i in np.flatnonzero(d>0)}))
    blocks=set()
    # Enumerate signed connected hive-site sets up to four sites. Retain
    # only unit demands, each an exact clause excluding a fifth parent tableau.
    adj=[set(np.flatnonzero(np.any(R[R[:,i]!=0]!=0,axis=0)))-{i} for i in range(len(K))]
    sets={frozenset([i]) for i in range(len(K))}
    for size in range(1,5):
        for group in sets:
            ii=list(group); dr=R[:,ii].sum(axis=1)
            for sg in (-1,1):
                dd=AS+sg*dr[:,None]-b[:,None]
                for a in np.flatnonzero(dd.max(axis=0)==1):
                    blocks.add(tuple(sorted({(int(inv[t]),1) for t in np.flatnonzero(dd[:,a]>0)})))
        if size!=4: sets={q|{j} for q in sets for i in q for j in adj[i]-q}
    for a in range(4):
        for h in range(4):
            for t in range(4):
                dem=demand(AS[:,a]+AS[:,h]-AS[:,t])
                if dem: blocks.add(dem)
    # Remove supersets of already forbidden unit demands.
    minimal=[]; index={}
    for d in sorted(blocks,key=lambda t:(len(t),t)):
        ss=frozenset(d)
        if any(t<=ss for x in d for t in index.get(x,())): continue
        minimal.append(d); index.setdefault(d[0],[]).append(ss)
    blocks=set(minimal)
    def clause(d): return ass(OR(le(SN[i],num(k-1)) for i,k in d))
    print("prepared",label,"seed arrays",len(S),"exact initial fifth clauses",len(blocks),flush=True)

    for r,j in targets:
        rr=np.flatnonzero(idx==r)
        row=rr[j]; e=int(AS[row].argmax()); kept=[a for a in range(4) if a!=e]
        if max(AS[row,a] for a in kept)>=AS[row,e]:
            print("not a unique maximizer",label,r+1,j+1); continue
        a0=kept[0]; U=Z0[kept[1]]-Z0[a0]; V=Z0[kept[2]]-Z0[a0]
        a=int(np.flatnonzero(U)[0]); cs=np.flatnonzero(U[a]*V-V[a]*U)
        if not len(cs): continue
        c=int(cs[0]); det=int(U[a]*V[c]-V[a]*U[c]); sign=1 if det>0 else -1
        sub=ass(ge("aa","0")) if False else ""
        def lin2(p,q): return sm(mul(z,t) for z,t in ((p,ZN[a]),(q,ZN[c])) if z)
        sub+="(define-fun aa () Real %s)\n"%lin2(sign*V[c],-sign*V[a])
        sub+="(define-fun bb () Real %s)\n"%lin2(-sign*U[c],sign*U[a])
        outside=["(< aa 0)","(< bb 0)","(> (+ aa bb) %d)"%abs(det)]
        for t in range(len(K)):
            if t not in (a,c):
                outside.append("(distinct %s %s)"%(mul(abs(det),ZN[t]),sm(
                    mul(z,tag) for z,tag in ((U[t],"aa"),(V[t],"bb")) if z)))
        sub+=ass(OR(outside))
        # A nearby outside point always exists if there is any outside
        # point: interpolate from its first exit from the survivor triangle.
        for t,x in enumerate(ZN):
            sub+=ass(ge(x,num(min(0,U[t],V[t])-1)))+ass(le(x,num(max(0,U[t],V[t])+1)))
        base_rhs=b-AS[:,a0]
        loss=int(b[row]-AS[row,e])+1
        need=np.max(AS[:,kept]-AS[:,a0,None],axis=1)
        for t in range(len(A)):
            rhs=sm([num(base_rhs[t]),SN[inv[t]]]+(
                [num(-loss),"(- %s)"%SN[inv[row]]] if idx[t]==r else []))
            if idx[t]==r:
                sub+=ass(ge(rhs,num(need[t])))
                sub+=ass(ge("(- %s %s)"%(SN[inv[t]],SN[inv[row]]),num(AS[t,e]-AS[row,e])))
            if posrows[t]: sub+=ass(le(AR[t],rhs))
        extra_header=decl(ZN,"Int")+"".join(ass(OR("(distinct %s %s)"%(x,num(z))
                                for x,z in zip(ZN,q))) for q in Z0-Z0[a0])
        stats=Counter()
        integer=False
        for iteration in range(70):
            clock()
            typ="Int" if integer else "Real"
            head=decl(YN,typ)
            head+="".join("(define-fun %s () %s %s)\n"%(s,typ,expr(f,YN))+ass(ge(s,"0"))
                          for s,f in zip(SN,forms))
            st,val=solve(head+decl(ZN,"Real")+sub+"".join(map(clause,sorted(blocks))),
                         [(x,integer) for x in YN]+[(x,False) for x in ZN],6500)
            if st=="unsat":
                print("CLOSED unrestricted exact-four LR translates",label,"interface",r+1,
                      "letter",j+1,"discard",e,"iterations",iteration+1,"mode",typ,dict(stats),flush=True)
                break
            if st!="sat":
                print("UNRESOLVED",label,r+1,j+1,st,"iterations",iteration+1,dict(stats),flush=True)
                break
            vals=np.array(val[:len(YN)],dtype=object)
            zp=np.array(val[len(YN):],dtype=object)
            si=forms@vals
            assert min(si)>=0
            sl=si[inv]
            raw=base_rhs+sl
            after=raw-(idx==r)*(loss+sl[row])
            assert (R@zp<=after).all() and (after>=need).all()
            A0=sign*(zp[a]*int(V[c])-zp[c]*int(V[a]))
            B0=sign*(int(U[a])*zp[c]-int(U[c])*zp[a])
            assert any(abs(det)*zp!=A0*U+B0*V) or min(A0,B0)<0 or A0+B0>abs(det)
            floors=np.array([x.numerator//x.denominator for x in raw],dtype=int)
            extra_q=extra_header+"".join(ass(le(ar,num(y))) for ar,y,used in zip(AR,floors,posrows) if used)
            st,ex=solve(extra_q,[(x,True) for x in ZN],2000)
            if st=="sat":
                z=np.array([int(x) for x in ex]); off=R@z
                assert (off<=floors).all() and not any(np.array_equal(z,q) for q in Z0-Z0[a0])
                # Strengthen the conflict by trying unit changes around this
                # particular fifth hive, also translating toward known ones.
                dirs=[z]+[z+s*(Z0[h]-Z0[t]) for h in range(4) for t in range(h) for s in (-1,1)]
                for t in range(len(z)):
                    for sgn in (-1,1):
                        z1=z.copy(); z1[t]+=sgn; dirs.append(z1)
                new=0
                for d in dirs:
                    off=R@d
                    if not (off<=floors).all() or any(np.array_equal(d,q) for q in Z0-Z0[a0]):continue
                    dem=demand(AS[:,a0]+off)
                    assert dem and all(si[i]>=k for i,k in dem)
                    if dem not in blocks: blocks.add(dem);new+=1
                assert new
                stats["fifth clauses added"]+=new
                continue
            if st!="unsat":
                print("UNRESOLVED fifth search timeout",label,r+1,j+1,flush=True)
                break
            if not all(x.denominator==1 for x in vals):
                integer=True; stats["needed integral parameters"]+=1
                continue
            Y=np.zeros((n,n),dtype=int);Y[I,J]=[int(x) for x in vals[:len(I)]]
            G0=np.array(g)+np.array([int(x) for x in vals[len(I):]])
            D=loss+int(sl[row]); G0[r]-=D
            W=tuple(map(int,np.array(w)+Y.sum(axis=1)))
            M=tuple(int(x) for x in X[0].sum(axis=0)+Y.sum(axis=0) if x)
            lam=tuple(accumulate((0,)+tuple(map(int,G0[::-1]))))[::-1]
            nu=add(lam,W)
            actual=tabs(W,M,tuple(map(int,G0)),4)
            assert len(actual)==3 and set(actual)=={tuple(map(tuple,(X[h]+Y)[:,:len(M)])) for h in kept}
            from math import lcm
            q=lcm(*(x.denominator for x in zp))
            outside_rows=q*(X[a0]+Y)
            outside_rows[I,J]+=np.array([int(x*q) for x in G@zp])
            print("COUNTEREXAMPLE",(lam,M,nu),"parent gap reduction",D,"three arrays",actual,
                  "scale",q,"outside scaled rows",outside_rows.tolist(),"separating data",
                  (a,c,str(A0),str(B0),abs(det)),"H(q)>=",(q+1)*(q+2)//2+1,flush=True)
            raise SystemExit
        else: print("UNRESOLVED iteration cap",label,r+1,j+1,dict(stats),flush=True)

near=((7,5,4,3,3,3,1,0),(6,6,5,2,2),(12,10,5,5,5,5,3,2))
base=((6,4,4,3,3,3),(6,6,3,3,3,1,1),(9,7,7,7,7,3,3,3))
other=tuple(add(x,y) for x,y in zip(base,trans(((6,1),(5,2),(8,5,1)))))
jobs=[("near':0",trans(near),0,[(4,1),(6,0)]),
      ("near:5",near,5,[(5,4),(6,2),(6,3)]),
      ("near':3",trans(near),3,[(5,3),(5,4),(7,5)]),
      ("other':3",trans(other),3,[(7,0),(7,6)]),
      ("other':4",trans(other),4,[(7,1),(7,7)]),
      ("other':5",trans(other),5,[(7,j) for j in range(12)]+[(8,j) for j in range(12)])]
try:
    for label,B,i,targets in jobs:
        audit(label,list(orientations(B))[i],targets)
except Budget:
    print("time budget; only individually CLOSED tests count",flush=True)
```
