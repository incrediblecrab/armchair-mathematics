```python
from collections import Counter
from ctypes import CDLL, c_void_p, c_char_p
from ctypes.util import find_library
from functools import lru_cache
from multiprocessing import get_context
from time import monotonic
import os, re

# Refine the 26 surviving first/last orders without bounding t. Add the
# median occurrence of each letter and a cut bisecting each 2t-clique.
# The five prefix counts at every landmark must lie on a common lattice
# chain. Separate models by actual alternating stubs plus clique tails.
A = "ABCDE"
K = ("AB","AC","BE","CD","DE")
N = {a:{a} for a in A}
for a,b in K:
    N[a].add(b)
    N[b].add(a)
schemes = """
ABDCEabced ABDCEabecd ABDCEacbed ABDCEbaced ABDCEbaecd ABDCEbcaed
ABDCEcabed ABDCaEbced ABDCaEbecd ABDCaEcbed ABDCacEbed ABDCcEabed
ABDCcEbaed ABDCcaEbed ABDECabced ABDECacbed ABDECbaced ABDECbaecd
ABDECcabed ABDECcbaed ABDEbCaced ABDEbCaecd ABDEbCcaed ABDCEcbaed
ABDECabecd ABDECbcaed
""".split()
assert len(set(schemes))==26

def init():
    global cfg,dcfg,mk,drop,ev,lib
    path=find_library("z3")
    if not path:
        import z3
        path=os.path.join(os.path.dirname(z3.__file__),"lib","libz3.so")
    lib=CDLL(path)
    def f(name,params,result):
        z=getattr(lib,name)
        z.argtypes,z.restype=params,result
        return z
    cfg=f("Z3_mk_config",[],c_void_p)
    dcfg=f("Z3_del_config",[c_void_p],None)
    mk=f("Z3_mk_context",[c_void_p],c_void_p)
    drop=f("Z3_del_context",[c_void_p],None)
    ev=f("Z3_eval_smtlib2_string",[c_void_p,c_char_p],c_char_p)

def plus(*xs):
    xs=[str(x) for x in xs if str(x)!="0"]
    return "0" if not xs else xs[0] if len(xs)==1 else "(+ "+" ".join(xs)+")"

def score(w):
    R=[1]*len(w)
    best=0
    for i in reversed(range(len(w))):
        l=1
        for j in range(i+1,len(w)):
            if w[j] in N[w[i]]:
                l,R[j]=max(l,R[j]+1),max(R[j],l+1)
        best=max(l,best)
    return best

def work(s):
    z=cfg();ctx=mk(z);dcfg(z)
    def cmd(txt):
        ans=ev(ctx,txt.encode()).decode().strip()
        if "(error " in ans: raise RuntimeError(ans[:300])
        return ans
    try:
        # A point is between vertices. A marked vertex e spans B[e]..E[e].
        letters=[c.upper() for c in s]+list(A)+[None]*5
        m=len(letters)
        start,end=2*m,2*m+1
        B=lambda i:2*i
        E=lambda i:2*i+1
        times=[""]*(2*m+2)
        co=[None]*(2*m+2)
        times[start],times[end]="0","(* 5 t)"
        co[start],co[end]=["0"]*5,["t"]*5
        vs=["t","h"]
        constraints=["(>= t 12)","(<= (* 2 h) t)","(< t (+ (* 2 h) 2))"]
        for i,k in enumerate(letters):
            row=["x%d%s"%(i,a) for a in A]
            v="u%d"%i
            vs+=row+[v]
            co[B(i)]=row
            co[E(i)]=[plus(x,int(a==k)) for a,x in zip(A,row)]
            times[B(i)],times[E(i)]=v,plus(v,int(k is not None))
            constraints.append("(= %s %s)"%(v,plus(*row)))
            for a,x,y in zip(A,row,co[E(i)]):
                constraints.extend(["(>= %s 0)"%x,"(<= %s t)"%y])
            if i<10:
                constraints.append("(= %s %s)"%(row[A.index(k)],
                                   "0" if s[i].isupper() else "(- t 1)"))
            elif i<15:
                constraints.append("(= %s h)"%row[A.index(k)])
            else:
                constraints.append("(= %s t)"%plus(*(row[A.index(c)] for c in K[i-15])))
        for i in range(m):
            for j in range(i):
                def before(x,y):
                    return "(and "+" ".join(
                        "(<= %s %s)"%(u,v) for u,v in
                        zip(co[E(x)],co[B(y)]))+")"
                if i<10:
                    constraints.append(before(j,i))
                else:
                    constraints.append("(or %s %s)"%(before(i,j),before(j,i)))
        cmd("(set-option :timeout 1800)(set-logic QF_LIA)\n"
            +"\n".join("(declare-const %s Int)"%v for v in vs)+"\n"
            +"\n".join("(assert %s)"%v for v in constraints))
        @lru_cache(None)
        def xp(pt,group):
            return plus(*(co[pt][A.index(a)] for a in group))
        seen=set()
        tic=monotonic()
        for step in range(100):
            st=cmd("(check-sat)")
            if st!="sat":
                return s,st,step,len(seen),None
            vals={v:int(x) for v,x in re.findall(r"\((\w+)\s+(\d+)\)",
                        cmd("(get-value ("+" ".join(vs)+"))"))}
            t=vals["t"]
            pos=[0]*(2*m+2)
            num=[None]*(2*m+2)
            pos[end],num[start],num[end]=5*t,[0]*5,[t]*5
            for i,k in enumerate(letters):
                row=[vals[x] for x in co[B(i)]]
                pos[B(i)]=sum(row);pos[E(i)]=sum(row)+int(k is not None)
                num[B(i)]=row
                num[E(i)]=[x+int(a==k) for a,x in zip(A,row)]
            pts=sorted(range(2*m+2),key=lambda p:(pos[p],p))
            marked=sorted((pos[B(i)],i,k) for i,k in enumerate(letters) if k)
            @lru_cache(None)
            def amt(pt,group):
                return sum(num[pt][A.index(a)] for a in group)
            @lru_cache(None)
            def tail(lo,hi,right,k):
                ans=max((amt(hi,C)-amt(lo,C),(),C) for C in K if k in C)
                for where,e,a in marked:
                    if not pos[lo]<=where<pos[hi] or a not in N[k]:
                        continue
                    u,v=(lo,B(e)) if right else (E(e),hi)
                    h,path,C=tail(u,v,not right,a)
                    if 1+h>ans[0]:
                        ans=1+h,(e,)+path,C
                return ans
            bad={}
            for lo in pts:
                for hi in pts:
                    if pos[hi]<pos[lo]: continue
                    for k in A:
                        neigh="".join(sorted(N[k]))
                        for odd in (0,1):
                            L,R=(k,neigh) if odd else (neigh,k)
                            x,y=amt(lo,L),len(R)*t-amt(hi,R)
                            h=2*min(x,y+odd)-odd
                            if h<0: continue
                            v,path,C=tail(lo,hi,bool(odd),k)
                            extra=v+h-2*t
                            if extra<=0: continue
                            # Require only the chronology actually used,
                            # so the resulting cut applies in other orders too.
                            guards=[]
                            def ordered(i,j):
                                if i!=j and i!=start and j!=end and times[i]!=times[j]:
                                    guards.append("(> %s %s)"%(times[i],times[j]))
                            u,z,side=lo,hi,bool(odd)
                            for e in path:
                                if side:
                                    ordered(E(e),z)
                                    z=B(e)
                                else:
                                    ordered(u,B(e))
                                    u=E(e)
                                side=not side
                            ordered(u,z)
                            X=xp(lo,L)
                            Y="(- (* %d t) %s)"%(len(R),xp(hi,R))
                            g="(- %s %s)"%(xp(z,C),xp(u,C))
                            rhs="(- (* 2 t) %s)"%plus(len(path),g)
                            guards+=["(<= (- (* 2 %s) %d) %s)"%(X,odd,rhs),
                                     "(<= (+ (* 2 %s) %d) %s)"%(Y,odd,rhs)]
                            if odd: guards.append("(= %s 0)"%X)
                            cut="(assert (or "+" ".join(guards)+"))"
                            bad[cut]=extra
            tail.cache_clear();amt.cache_clear()
            if not bad:
                sample=None
                if t<=150:
                    chunks=[]
                    for i,j in zip(pts,pts[1:]):
                        chunks.extend(a*(y-x) for a,x,y in zip(A,num[i],num[j]))
                    w="".join(chunks)
                    assert all(w.count(a)==t for a in A)
                    sample=(t,score(w))
                    if sample[1]==2*t:
                        return s,"VERIFIED HIT",step,len(seen),(t,w,score(w))
                return s,"escape",step,len(seen),sample or (t,None)
            fresh=[b for b in sorted(bad,key=bad.get,reverse=True) if b not in seen][:100]
            assert fresh
            cmd("\n".join(fresh));seen.update(fresh)
            if monotonic()-tic>14:
                return s,"cutoff",step+1,len(seen),None
        return s,"round limit",100,len(seen),None
    finally:
        drop(ctx)

if __name__=="__main__":
    from multiprocessing import TimeoutError as PoolTimeout
    start=monotonic()
    out=[]
    with get_context("fork").Pool(2,initializer=init) as p:
        it=p.imap_unordered(work,schemes)
        for _ in schemes:
            try: row=it.next(timeout=max(.01,267-(monotonic()-start)))
            except PoolTimeout: break
            out.append(row)
            print(row,flush=True)
    print("median landmark relaxation for arbitrary t >= 12",
          dict(Counter(x[1] for x in out)),"not completed",26-len(out))
```
