```python
import ctypes as C, ctypes.util, itertools, math, re, time
from collections import Counter
import numpy as np
import sympy as sp

start = time.monotonic()
V = [(i,j) for j in range(9) for i in range(j+1)]
vi = {v:k for k,v in enumerate(V)}
I = [k for k,(i,j) in enumerate(V) if 0<i<j<8]
coords = [V[i] for i in I]
rows = []
for (a,b),(c,d) in [((0,1),(1,1)),((1,1),(1,0)),((1,0),(0,-1))]:
    for i,j in V:
        pts = [(i,j),(i+a,j+b),(i+c,j+d),(i+a+c,j+b+d)]
        if all(v in vi for v in pts):
            r = np.zeros(45,dtype=np.int64)
            for v,t in zip(pts,(-1,1,1,-1)): r[vi[v]] = t
            rows.append(r)
R = np.array(rows); D = R[:,I]
eye = np.eye(21,dtype=np.int64)
lib = C.CDLL(ctypes.util.find_library("z3")); P = C.c_void_p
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
        return self.cmd("(set-option :timeout %d)(check-sat)"%max(1,int(ms)))
    def vals(self,vs):
        out=self.cmd("(get-value ("+" ".join(vs)+"))")
        nums=re.findall(r"\(\w+\s+(-?\d+|\(-\s+\d+\))\)",out)
        assert len(nums)==len(vs),out
        return np.array([int(t.replace("(","").replace(")","").replace(" ","")) for t in nums],dtype=np.int64)
    def close(self): dctx(self.c)
def ls(p,n): return [p+str(i) for i in range(n)]
def dec(v,t): return "".join("(declare-const %s %s)"%(x,t) for x in v)
def ass(x): return "(assert "+x+")"
def many(op,xs,empty):
    xs=list(xs)
    return empty if not xs else xs[0] if len(xs)==1 else "("+op+" "+" ".join(xs)+")"
def Or(xs): return many("or",xs,"false")
def And(xs): return many("and",xs,"true")
def dot(a,vs):
    return many("+",(vs[i] if a[i]==1 else "(- %s)"%vs[i] if a[i]==-1
                     else "(* %d %s)"%(a[i],vs[i]) for i in np.flatnonzero(a)),"0")
def bits(k):
    while k:
        v=k&-k; yield v.bit_length()-1; k-=v

S=ls("s",84)
B=[None]+[ls("b%d_"%k,84) for k in (1,2,3)]
base=dec(S,"Int")
for k in (1,2,3):
    base+=dec(B[k],"Bool")+"".join(ass("(= %s (>= %s %d))"%(b,s,k)) for b,s in zip(B[k],S))
base+="".join(ass("(>= %s 0)"%s) for s in S)
eqs=[]; local4=set()
for i in I:
    ix=np.flatnonzero(R[:,i]==1)
    vv=[]
    for v in sp.Matrix(R[ix].T).nullspace():
        v=v*sp.ilcm(*(t.q for t in v))
        r=np.zeros(84,dtype=np.int64); r[ix]=np.array(v,dtype=np.int64).ravel()
        eqs.append(r); vv.append(r); base+=ass("(= %s 0)"%dot(r,S))
    for a,b in itertools.product(range(-2,3),repeat=2):
        r=a*vv[0]+b*vv[1]
        if np.count_nonzero(r)==4 and np.max(np.abs(r))==1:
            lhs=tuple(map(int,np.flatnonzero(r==1))); rhs=tuple(map(int,np.flatnonzero(r==-1)))
            assert len(lhs)==len(rhs)==2
            local4.add((lhs,rhs))
# Boolean consequences of local sum equalities. These remain necessary with
# arbitrarily large integral slacks; no upper bound on the search is imposed.
for (i,j),(k,l) in sorted(local4):
    for x,y in itertools.product(range(3),repeat=2):
        for u,v in itertools.product(range(2),repeat=2):
            if x+y!=u+v+1:continue
            base+=ass(Or((["(not %s)"%B[x][i]] if x else [])+
                         (["(not %s)"%B[y][j]] if y else [])+[B[u+1][k],B[v+1][l]]))
M=sp.Matrix(R[:,3:]); piv=list(M.T.rref()[1]); inv=M[piv,:].inv()
assert len(piv)==42 and all(t.q==1 for t in inv)
assert sp.Matrix(np.array(eqs)).rank()==42 and not np.any(np.array(eqs)@R)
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
def block_vec(vs,u):
    return ass(Or("(distinct %s %d)"%(v,t) for v,t in zip(vs,u)))
def offset_solver(s):
    z=Z(); u=ls("u",21)
    z.cmd(dec(u,"Int")+"".join(ass("(>= %s %d)"%(dot(r,u),-t)) for r,t in zip(D,s)))
    return z,u
def stretch(s):
    laws={0,1}
    for m in range(2,22):
        pred=[2*m+1,math.comb(m+2,2)]
        z,u=offset_solver(m*s); count=0
        try:
            while True:
                st=z.check(7000)
                if st!="sat":break
                w=z.vals(u); assert min(m*s+D@w)>=0
                count+=1; z.cmd(block_vec(u,w))
            print("scale",m,"exact" if st=="unsat" else "lower bound",count,flush=True)
            if st!="unsat":return
            laws={i for i in laws if count==pred[i]}
            if not laws:return
        finally:z.close()

# Find all oriented two-unit triangle classes not immediately excluded by
# a fourth coplanar hive at the formal minimum s=max(0,-Du,-Dv).
sym=[]
for perm in itertools.permutations(range(3)):
    def rotate(i,j):
        t=(i,j-i,8-j); return t[perm[0]],8-t[perm[2]]
    sym.append([coords.index(rotate(*v)) for v in coords])
tri={}; quick=Counter()
for p,q in itertools.combinations(range(21),2):
    for sg,tg in itertools.product((-1,1),repeat=2):
        key=min(tuple(sorted(((g[p],sg),(g[q],tg)))) for g in sym)
        u=sg*eye[p]; v=tg*eye[q]; m=np.maximum.reduce([np.zeros(84,int),-D@u,-D@v])
        found=any(np.all(m+a*D[:,p]+b*D[:,q]>=0)
                  for a,b in itertools.product(range(-2,3),repeat=2)
                  if (a,b) not in ((0,0),(sg,0),(0,tg)))
        quick[found]+=1
        if not found:tri[key]=tri.get(key,0)+1
print("signed two-unit triangle shapes: immediate fourth",quick[True],
      "remaining",quick[False],"remaining symmetry orbits",len(tri),flush=True)

half=((np.arange(1024)[:,None]>>np.arange(10))&1).astype(np.int8)
def static(E,minimum,skip,limit):
    # A key records thresholds on the 1-coordinate Fourier--Motzkin
    # right sides, INCLUDING deficits 2 and 3. Z3 only sees cheap,
    # non-dominated keys. Every key has an actual projected move witness.
    left=half@E[:,:10].T.astype(np.int8); right=half@E[:,10:].T.astype(np.int8)
    width=(len(E)+7)//8; stride=8*width
    ixrange=np.arange(1024)
    keys={}
    for j in range(1024):
        F=left+right[j]
        for sg in (-1,1):
            req=-F if sg==1 else F
            cost=np.maximum(req-minimum,0).sum(axis=1,dtype=np.int16)
            ix=np.flatnonzero(cost<=8)
            if not len(ix):continue
            rr=req[ix]
            packed=[np.packbits((rr>=k)&(minimum<k),axis=1,bitorder="little") for k in (1,2,3)]
            pp=np.concatenate(packed,axis=1)
            for i,buf in zip(ix,pp):
                code=sg*((j<<10)+int(i))
                if code in skip:continue
                key=int.from_bytes(buf.tobytes(),"little")
                if not key:return {0:code},stride,1
                keys.setdefault(key,code)
    selected={}
    for k in sorted(keys,key=lambda a:(a.bit_count(),a)):
        a=(k-1)&k
        while a and a not in selected:a=(a-1)&k
        if a:continue
        selected[k]=keys[k]
        if len(selected)>=limit:break
    return selected,stride,len(keys)

def run(p,sg,q,tg,budget):
    t0=time.monotonic()
    midpoint=q is None
    zero21=np.zeros(21,dtype=int)
    pts=[zero21,sg*eye[p],-sg*eye[p] if midpoint else tg*eye[q]]
    m=np.maximum.reduce([-D@u for u in pts])
    b=D[:,p]; rem=[i for i in range(21) if i!=p]; A=D[:,rem]
    pos=np.flatnonzero(b==1); neg=np.flatnonzero(b==-1); zero=np.flatnonzero(b==0)
    pairs=[(i,j) for i in pos for j in neg]
    E=np.vstack((A[zero],[A[i]+A[j] for i,j in pairs]))
    def rhs(s):return np.r_[s[zero],[s[i]+s[j] for i,j in pairs]]
    minimum=rhs(m).astype(np.int8)
    ES=[S[i] for i in zero]+["(+ %s %s)"%(S[i],S[j]) for i,j in pairs]
    EB={}; txt=base
    for k in (1,2,3):
        for j in range(len(E)):
            if j<len(zero):
                EB[k,j]=B[k][zero[j]]
            else:
                i,l=pairs[j-len(zero)]; var="f%d_%d"%(k,j); EB[k,j]=var
                txt+="(define-fun %s () Bool %s)"%(var,Or(
                    And(([B[t][i]] if t else [])+([B[k-t][l]] if k-t else []))
                    for t in range(k+1)))
    txt+="".join(ass(B[int(m[i])][i]) for i in np.flatnonzero(m))
    def directblock(u):
        a=-D@u
        return ass(Or("(< %s %d)"%(S[i],a[i]) for i in np.flatnonzero(a>m)))
    # These are all base-slice extremal tests, not a cutoff in p. The
    # interval of lifts of any fixed projected offset has integer endpoints.
    slices={}
    for u in pts:slices.setdefault(tuple(u[rem]),[]).append(int(u[p]))
    for w,heights in slices.items():
        assert sorted(heights)==list(range(min(heights),max(heights)+1))
        for t in (min(heights)-1,max(heights)+1):
            u=np.zeros(21,dtype=int);u[rem]=w;u[p]=t
            txt+=directblock(u)
    skip={0} if midpoint else {0,tg*(1<<rem.index(q))}
    selected,stride,raw=static(E,minimum,skip,4800)
    for k in selected:
        txt+=ass(Or("(not %s)"%EB[1+i//stride,i%stride] for i in bits(k)))
    if midpoint:
        # Quotient by the known reversible axis. Seek a line or span >=2.
        y=ls("y",20);v=ls("v",20)
        txt+=dec(y,"Real")+dec(v,"Real")
        txt+="".join(ass("(<= (- 1) %s 1)"%t) for t in y)+ass(Or("(= %s 1)"%t for t in y))
        for i in zero:
            a=dot(A[i],v); t=dot(A[i],y)
            txt+=ass(Or([B[1][i],And(["(>= %s %s)"%(a,t),"(>= %s (- %s))"%(a,t)])]))
        txt+=ass(Or([And("(= %s 0)"%a for a in v)]+[
            And(["(= %s 0)"%t,Or(["(>= %s 1)"%a,"(<= %s (- 1))"%a])]) for t,a in zip(y,v)]))
    else:
        # At the barycenter every rhombus affected by e_p or e_q is
        # strict. An off-plane tangent there is exactly the d>=3 test.
        other=[i for i in range(21) if i not in (p,q)]
        v=ls("v",19);txt+=dec(v,"Real")
        txt+=ass(Or(a for x in v for a in ("(>= %s 1)"%x,"(<= %s (- 1))"%x)))
        for i in zero:
            if not D[i,q]:
                txt+=ass(Or([B[1][i],"(>= %s 0)"%dot(D[i,other],v)]))
        # In d=2 an integral interior hive would permit both +/-e_p
        # and +/-e_q, since all rhombus coefficients have modulus <=1.
        # Thus a base-three triangle of this shape cannot trigger that case.
    label=("midpoint",coords[p]) if midpoint else ("triangle",(coords[p],sg),(coords[q],tg))
    print("test",label,"cheap projected keys",raw,"static blockers",len(selected),flush=True)
    stats=Counter(); z=Z()
    try:
        z.cmd(txt)
        while time.monotonic()-t0<budget:
            st=z.check(1000*(budget-(time.monotonic()-t0)))
            if st!="sat":stats[st]+=1;break
            s=z.vals(S); parts,h=boundary(s); stats["realizable models"]+=1
            ou,us=offset_solver(s)
            try:
                for w in slices:ou.cmd(block_vec([us[i] for i in rem],w))
                zz=ou.check(5000)
                if zz=="unknown":stats["offset unknown"]+=1;break
                if zz=="unsat":
                    assert all(min(s+D@u)>=0 for u in pts)
                    print("EXHAUSTIVE BASE",parts,"normalized hive",h.tolist(),
                          "base offsets",[u.tolist() for u in pts],flush=True)
                    stretch(s);stats["base exhausted"]+=1;break
                w=ou.vals(us)[rem]
            finally:ou.close()
            # Certify the integer lift and lazily forbid its whole
            # projected feasibility region, not just this individual model.
            u=np.zeros(21,dtype=np.int64);u[rem]=w
            r=s+D@u;u[p]=max(-r[pos])
            assert tuple(w) not in slices and min(s+D@u)>=0
            req=-E@w;assert np.all(req<=rhs(s))
            txtcut=ass(Or("(< %s %d)"%(ES[i],req[i]) for i in np.flatnonzero(req>minimum)))
            z.cmd(txtcut); stats["dynamic projected cuts"]+=1
    finally:z.close()
    print("outcome",label,dict(stats),"seconds",round(time.monotonic()-t0,2),flush=True)
    return stats

# First finish the corner case that timed out last turn. Spend the rest
# on surviving noncollinear triangle classes, largest symmetry orbits first.
stats=run(0,1,None,None,115)
proved=Counter(); sampled=0
if not stats["base exhausted"]:
    for shape,mult in sorted(tri.items(),key=lambda z:(-z[1],z[0])):
        left=278-(time.monotonic()-start)
        if left<12:break
        (p,sg),(q,tg)=shape
        st=run(p,sg,q,tg,min(26,left))
        sampled+=1
        if st["unsat"]:proved["orbits"]+=1;proved["oriented shapes"]+=mult
        if st["base exhausted"]:break
print("corner",dict(stats),"triangle classes attempted",sampled,
      "new cutoff-free triangle exclusions",dict(proved),"seconds",round(time.monotonic()-start,2))
```
