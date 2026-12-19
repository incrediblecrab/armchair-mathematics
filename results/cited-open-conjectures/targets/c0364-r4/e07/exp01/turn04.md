```python
import ctypes as C, ctypes.util, itertools, re, time
from collections import Counter
import numpy as np
import sympy as sp

# Cutoff-free subsearch: all midpoint anchors with the two neighbors +/-e_p.
# Eliminate p exactly: the fiber in coordinate p is an interval with integer
# endpoints for every integral assignment of the other 20 coordinates.
T=time.monotonic()
V=[(i,j) for j in range(9) for i in range(j+1)]
vi={v:k for k,v in enumerate(V)}
I=[k for k,(i,j) in enumerate(V) if 0<i<j<8]
coords=[V[k] for k in I]
rows=[]
for (a,b),(c,d) in [((0,1),(1,1)),((1,1),(1,0)),((1,0),(0,-1))]:
    for i,j in V:
        pts=[(i,j),(i+a,j+b),(i+c,j+d),(i+a+c,j+b+d)]
        if all(v in vi for v in pts):
            r=np.zeros(45,dtype=np.int64)
            for v,t in zip(pts,(-1,1,1,-1)):r[vi[v]]=t
            rows.append(r)
R=np.array(rows); D=R[:,I]
lib=C.CDLL(ctypes.util.find_library("z3")); P=C.c_void_p
def sig(n,args,res):
    f=getattr(lib,n); f.argtypes=args; f.restype=res
    return f
cfg=sig("Z3_mk_config",[],P); dcfg=sig("Z3_del_config",[P],None)
ctx=sig("Z3_mk_context",[P],P); dctx=sig("Z3_del_context",[P],None)
ev=sig("Z3_eval_smtlib2_string",[P,C.c_char_p],C.c_char_p)
class Z:
    def __init__(self):
        c=cfg(); self.c=ctx(c); dcfg(c)
        self.cmd("(set-option :print-success false)")
    def cmd(self,t):
        out=ev(self.c,t.encode()).decode().strip()
        assert "(error " not in out,out[:500]
        return out
    def check(self,ms):
        return self.cmd("(set-option :timeout %d)(check-sat)"%max(1,ms))
    def vals(self,vs):
        out=self.cmd("(get-value ("+" ".join(vs)+"))")
        nums=re.findall(r"\(\w+\s+(-?\d+|\(-\s+\d+\))\)",out)
        assert len(nums)==len(vs),out
        return np.array([int(t.replace("(","").replace(")","").replace(" ","")) for t in nums],dtype=np.int64)
    def close(self): dctx(self.c)
def ls(p,n):return [p+str(i) for i in range(n)]
def dec(v,t):return "".join("(declare-const %s %s)"%(x,t) for x in v)
def ass(x):return "(assert "+x+")"
def many(op,xs,empty):
    xs=list(xs)
    return empty if not xs else xs[0] if len(xs)==1 else "("+op+" "+" ".join(xs)+")"
def Or(xs):return many("or",xs,"false")
def And(xs):return many("and",xs,"true")
def dot(a,vs):
    return many("+",(vs[i] if a[i]==1 else "(- %s)"%vs[i] if a[i]==-1
                     else "(* %d %s)"%(a[i],vs[i]) for i in np.flatnonzero(a)),"0")
S=ls("s",84); base=dec(S,"Int")+"".join(ass("(>= %s 0)"%v) for v in S)
eqs=[]
for i in I:
    ix=np.flatnonzero(R[:,i]==1)
    for v in sp.Matrix(R[ix].T).nullspace():
        v=v*sp.ilcm(*(t.q for t in v))
        r=np.zeros(84,dtype=np.int64); r[ix]=np.array(v,dtype=np.int64).ravel()
        eqs.append(r); base+=ass("(= %s 0)"%dot(r,S))
M=sp.Matrix(R[:,3:]); piv=list(M.T.rref()[1]); inv=M[piv,:].inv()
assert len(piv)==42 and all(t.q==1 for t in inv) and sp.Matrix(np.array(eqs)).rank()==42
inv=np.array(inv,dtype=np.int64)
def boundary(s):
    h=np.r_[np.zeros(3,dtype=np.int64),inv@s[piv]]
    assert np.array_equal(R@h,s)
    def edge(path):return tuple(map(int,np.diff([h[vi[v]] for v in path])))
    a=edge([(0,j) for j in range(9)]); b=edge([(i,8) for i in range(9)])
    c=edge([(j,j) for j in range(9)])
    x=max(0,-min(a)); y=max(0,-min(b),-min(c)-x)
    parts=tuple(tuple(v+k for v in t) for t,k in [(a,x),(b,y),(c,x+y)])
    assert all(min(t)>=0 and all(f>=g for f,g in zip(t,t[1:])) for t in parts)
    return parts,h

neighbors=[set() for _ in I]
for i,(a,b) in enumerate(coords):
    for j,(c,d) in enumerate(coords):
        if (a-c,b-d) in {(0,1),(0,-1),(1,0),(-1,0),(1,1),(-1,-1)}:
            neighbors[i].add(j)
patch={(i,) for i in range(21)}
patches=[]
for k in range(1,8):
    patches.extend(sorted(patch))
    if k<7:
        patch={tuple(sorted((*a,j))) for a in patch for i in a for j in neighbors[i] if j not in a}
B=np.zeros((len(patches),21),dtype=np.int8)
for i,t in enumerate(patches): B[i,list(t)]=1
directions=np.vstack((B,-B))
reps={}
for p,(i,j) in enumerate(coords):
    reps.setdefault(tuple(sorted((i,j-i,8-j))),p)
print("pivot orbit representatives",[(k,coords[p]) for k,p in reps.items()],
      "signed patch library",len(directions),flush=True)

def enumerate_hives(s,limit):
    z=Z(); u=ls("u",21); ans=[]
    try:
        z.cmd(dec(u,"Int")+"".join(ass("(>= %s %d)"%(dot(r,u),-t)) for r,t in zip(D,s)))
        while len(ans)<limit:
            st=z.check(6000)
            if st!="sat":return ans,st
            v=z.vals(u); assert min(s+D@v)>=0
            ans.append(v); z.cmd(ass(Or("(distinct %s %d)"%(a,b) for a,b in zip(u,v))))
        return ans,"limit"
    finally:z.close()

def run(p,budget):
    begin=time.monotonic(); rem=[k for k in range(21) if k!=p]
    A=D[:,rem]; b=D[:,p]; pos=np.flatnonzero(b==1); neg=np.flatnonzero(b==-1)
    zero=np.flatnonzero(b==0); assert len(pos)==len(neg)==6
    # w extends to an integer offset iff these 72+36 inequalities hold.
    E=np.vstack((A[zero],(A[pos,None,:]+A[None,neg,:]).reshape(-1,20)))
    expr=[S[i] for i in zero]+["(+ %s %s)"%(S[i],S[j]) for i in pos for j in neg]
    minimum=np.r_[np.zeros(len(zero),int),np.full(len(pos)*len(neg),2)]
    def key(req):
        return tuple((int(i),int(req[i])) for i in np.flatnonzero(req>minimum))
    def block(k):
        return ass(Or("(< %s %d)"%(expr[i],t) for i,t in k))
    txt=base+"".join(ass("(>= %s 1)"%S[i]) for i in np.flatnonzero(b))
    # No fourth point projecting to zero: both interval endpoints must be +/-1.
    for ix in (pos,neg):
        txt+=ass(Or("(= %s 1)"%S[i] for i in ix))
    # The tangent cone is R e_p times the cone on the zero rows. The
    # eliminated pair inequalities have slack >=2, hence are never tight.
    y=ls("y",20); v=ls("v",20)
    txt+=dec(y,"Real")+dec(v,"Real")
    txt+="".join(ass("(<= (- 1) %s 1)"%t) for t in y)+ass(Or("(= %s 1)"%t for t in y))
    for k,i in enumerate(zero):
        a=dot(E[k],v); t=dot(E[k],y)
        txt+=ass(Or(["(>= %s 1)"%S[i],And(["(>= %s %s)"%(a,t),"(>= %s (- %s))"%(a,t)])]))
    # v=0 gives a reversible y. Otherwise v+y and v-y are independent
    # when y[k]=0 and v[k]!=0. Conversely such witnesses exist for any
    # cone of span >=2, using a relative-interior v and scaling it.
    txt+=ass(Or([And("(= %s 0)"%x for x in v)]+[
        And(["(= %s 0)"%t,Or(["(>= %s 1)"%a,"(<= %s (- 1))"%a])]) for t,a in zip(y,v)]))
    W=np.unique(directions[:,rem],axis=0)
    W=W[np.any(W!=0,axis=1)]
    # Prefilter with blockers for cheap projected moves. Every blocker
    # forbids *all* lifts w+t e_p, not only t=0,+/-1.
    keys=set()
    for chunk in np.array_split(W,12):
        req= -chunk@E.T
        sizes=(req>minimum).sum(axis=1)
        for q in req[sizes<=9]:keys.add(key(q))
    keys=sorted(keys,key=lambda k:(len(k),k))
    selected=[]
    for k in keys:
        if len(selected)>=1800:break
        selected.append(k)
    txt+="".join(block(k) for k in selected)
    z=Z(); stats=Counter(); last=None
    try:
        z.cmd(txt)
        while time.monotonic()-begin<budget:
            st=z.check(int(1000*(budget-(time.monotonic()-begin))))
            if st!="sat":stats[st]+=1; break
            s=z.vals(S); parts,h=boundary(s)
            rhs=np.r_[s[zero],(s[pos,None]+s[None,neg]).ravel()]
            ws=[]
            for chunk in np.array_split(W,20):
                hit=np.flatnonzero(np.min(rhs+chunk@E.T,axis=1)>=0)
                if len(hit):
                    ws.extend(chunk[hit[:12]])
                if len(ws)>=12:break
            if not ws:
                ans,status=enumerate_hives(s,4)
                ws=[u[rem] for u in ans if np.any(u[rem])]
                if not ws:
                    if status!="unsat":stats["offset unknown"]+=1; break
                    assert len(ans)==3
                    print("CANDIDATE",parts,"normalized hive",h.tolist(),"base offsets",
                          [u.tolist() for u in ans],flush=True)
                    laws={0,1}
                    for m in range(2,22):
                        pred=[2*m+1,(m+1)*(m+2)//2]
                        zz,st2=enumerate_hives(m*s,max(pred[i] for i in laws)+1)
                        if st2=="unknown":print("stretch unresolved",m,len(zz),flush=True);break
                        laws={i for i in laws if st2=="unsat" and len(zz)==pred[i]}
                        print("stretch",m,len(zz),st2,"surviving",laws,flush=True)
                        if not laws:break
                    stats["base exhausted"]+=1;break
            new=set()
            for w in ws:
                u=np.zeros(21,dtype=np.int64); u[rem]=w
                r=s+D@u
                lo=max(-r[pos]); hi=min(r[neg]); assert lo<=hi
                u[p]=lo
                assert np.any(w) and min(s+D@u)>=0
                new.add(key(-E@w))
                last=(parts,int(lo),w.tolist())
            z.cmd("".join(block(k) for k in new))
            stats["realizable models"]+=1;stats["additional lift cuts"]+=len(new)
    finally:z.close()
    print("pivot",coords[p],"static lift cuts",len(selected),"outcome",dict(stats),
          "seconds",round(time.monotonic()-begin,2),flush=True)
    return stats
for bary,p in reps.items():
    outcome=run(p,48)
    if outcome["base exhausted"]:break
print("total seconds",round(time.monotonic()-T,2))
```
