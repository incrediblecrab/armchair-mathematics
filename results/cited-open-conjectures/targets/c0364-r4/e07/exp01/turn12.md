```python
import ctypes as C, ctypes.util, itertools, math, pathlib, re, shutil, subprocess, tempfile, time
from collections import Counter
import numpy as np
import sympy as sp

# Eliminate the 84 unknown anchor slacks before searching for a
# non-indicator collinear step U. At the formal minimum |DU| the
# endpoints have slacks 2(DU)_+ and 2(-DU)_+. Thus a signed indicator
# moves an endpoint iff ALL its deficit rows have the correct strict
# sign in DU: no magnitude tests or boundary variables are needed.
T=time.monotonic()
V=[(i,j) for j in range(9) for i in range(j+1)]
vi={v:k for k,v in enumerate(V)}
I=[k for k,(i,j) in enumerate(V) if 0<i<j<8]
co=[V[k] for k in I]
rows=[]
for (a,b),(c,d) in [((0,1),(1,1)),((1,1),(1,0)),((1,0),(0,-1))]:
    for i,j in V:
        pts=[(i,j),(i+a,j+b),(i+c,j+d),(i+a+c,j+b+d)]
        if all(v in vi for v in pts):
            r=np.zeros(45,np.int32)
            for v,t in zip(pts,(-1,1,1,-1)):r[vi[v]]=t
            rows.append(r)
R=np.array(rows);D=np.ascontiguousarray(R[:,I])
assert D.shape==(84,21)
sym=[]
for perm in itertools.permutations(range(3)):
    def rotate(v):
        i,j=v;t=(i,j-i,8-j)
        return t[perm[0]],8-t[perm[2]]
    sym.append([co.index(rotate(v)) for v in co])
neighbors=np.array([sum(1<<j for j,(x,y) in enumerate(co)
                         if (x-i,y-k) in ((0,1),(0,-1),(1,0),(-1,0),(1,1),(-1,-1)))
                    for i,k in co],np.int32)

# A disconnected signed indicator can be dropped: entries with opposite
# coefficients in one rhombus are adjacent, so no two components can
# cancel in a deficit row. Check this property directly for this D.
for r in D:
    for i in np.flatnonzero(r>0):
        for j in np.flatnonzero(r<0):assert neighbors[i]>>int(j)&1

cpp=r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <vector>
using namespace std;
using B=unsigned __int128;
struct K {B one,two;int code,cost;};
vector<K> data0;
int pc(B x){return __builtin_popcountll((uint64_t)x)+__builtin_popcountll((uint64_t)(x>>64));}
int low(B x){return (uint64_t)x?__builtin_ctzll((uint64_t)x):64+__builtin_ctzll((uint64_t)(x>>64));}
extern "C" int make(const int*D,const int*nb){
 unsigned pos[84]={},neg[84]={};
 for(int i=0;i<84;i++)for(int j=0;j<21;j++){
  if(D[21*i+j]>0)pos[i]|=1u<<j;if(D[21*i+j]<0)neg[i]|=1u<<j;}
 for(unsigned m=1;m<(1u<<21);m++){
  unsigned reached=m&-m,front=reached;
  while(front){unsigned a=front&-front;front-=a;
   unsigned fresh=nb[__builtin_ctz(a)]&m&~reached;front|=fresh;reached|=fresh;}
  if(reached!=m)continue;
  K k[2]{};k[0].code=m;k[1].code=-(int)m;
  for(int i=0;i<84;i++){int v=__builtin_popcount(m&pos[i])-__builtin_popcount(m&neg[i]);
   if(v){K&w=k[v>0];w.one|=(B)1<<i;if(abs(v)>1)w.two|=(B)1<<i;if(abs(v)>2)abort();}}
  for(K&w:k){if(!w.one)abort();data0.push_back(w);}
 }return data0.size();
}
extern "C" int basis(int mid,int cap,int*out,int*complete){
 vector<int> ii(data0.size());iota(ii.begin(),ii.end(),0);
 for(K&w:data0)w.cost=pc(w.one)+(mid?pc(w.two):0);
 sort(ii.begin(),ii.end(),[](int a,int b){auto &x=data0[a],&y=data0[b];
  if(x.cost!=y.cost)return x.cost<y.cost;
  if(x.one!=y.one)return x.one<y.one;
  return x.code<y.code;});
 vector<K> buckets[84];int n=0;*complete=1;
 for(int ix:ii){K w=data0[ix];if(!mid)w.two=0;bool found=false;int at=-1;
  for(B z=w.one;z;z&=z-1){int j=low(z);
   if(at<0||buckets[j].size()<buckets[at].size())at=j;
   for(const K&v:buckets[j])if(!(v.one&~w.one)&&!(v.two&~w.two)){found=true;break;}
   if(found)break;}
  if(!found){if(n==cap){*complete=0;break;}out[n++]=w.code;buckets[at].push_back(w);}
 }return n;
}
'''
tmp=tempfile.TemporaryDirectory();root=pathlib.Path(tmp.name)
(root/"s.cpp").write_text(cpp)
subprocess.run([shutil.which("g++") or "clang++","-O3","-march=native","-std=c++17",
                "-shared","-fPIC",str(root/"s.cpp"),"-o",str(root/"s.so")],check=True)
lib=C.CDLL(str(root/"s.so"))
ptr=np.ctypeslib.ndpointer(np.int32,flags="C_CONTIGUOUS")
lib.make.argtypes=[ptr,ptr];lib.make.restype=C.c_int
lib.basis.argtypes=[C.c_int,C.c_int,ptr,C.POINTER(C.c_int)];lib.basis.restype=C.c_int
connected=lib.make(D,neighbors)
def basis(mid):
    arr=np.zeros(22000,np.int32);done=C.c_int()
    n=lib.basis(mid,len(arr),arr,C.byref(done))
    print("midpoint" if mid else "endpoint","minimal blocker count",n,
          "complete",bool(done.value),"signed connected masks",connected,
          "elapsed",round(time.monotonic()-T,2),flush=True)
    return arr[:n].copy(),done.value
endcodes,ec=basis(0);midcodes,mc=basis(1)

zlib=C.CDLL(ctypes.util.find_library("z3"));P=C.c_void_p
def sig(n,args,res):
    f=getattr(zlib,n);f.argtypes=args;f.restype=res;return f
cfg=sig("Z3_mk_config",[],P);dcfg=sig("Z3_del_config",[P],None)
ctx=sig("Z3_mk_context",[P],P);dctx=sig("Z3_del_context",[P],None)
ev=sig("Z3_eval_smtlib2_string",[P,C.c_char_p],C.c_char_p)
class Z:
    def __init__(self):
        c=cfg();self.c=ctx(c);dcfg(c);self.cmd("(set-option :print-success false)")
    def cmd(self,t):
        out=ev(self.c,t.encode()).decode().strip()
        assert "(error " not in out,out[:500]
        return out
    def check(self,ms):return self.cmd("(set-option :timeout %d)(check-sat)"%max(1,int(ms)))
    def vals(self,vs):
        out=self.cmd("(get-value ("+" ".join(vs)+"))")
        nums=re.findall(r"\(\w+\s+(-?\d+|\(-\s+\d+\))\)",out)
        assert len(nums)==len(vs),out
        return np.array([int(t.replace("(","").replace(")","").replace(" ","")) for t in nums],dtype=np.int64)
    def close(self):dctx(self.c)
def ls(p,n):return [p+str(i) for i in range(n)]
def dec(v):return "".join("(declare-const %s Int)"%x for x in v)
def ass(x):return "(assert "+x+")"
def many(op,xs,empty):
    xs=list(xs)
    return empty if not xs else xs[0] if len(xs)==1 else "("+op+" "+" ".join(xs)+")"
def Or(x):return many("or",x,"false")
def And(x):return many("and",x,"true")
def dot(a,vs):
    return many("+",(vs[i] if a[i]==1 else "(- %s)"%vs[i] if a[i]==-1
                     else "(* %d %s)"%(a[i],vs[i]) for i in np.flatnonzero(a)),"0")
U=ls("u",21);G=ls("g",84)
base=dec(U)
for i,r in enumerate(D):base+="(define-fun %s () Int %s)"%(G[i],dot(r,U))
P1=ls("p",84);N1=ls("n",84);M1=ls("m",84);M2=ls("t",84)
for i,g in enumerate(G):
    for v,e in [(P1[i],"(>= %s 1)"%g),(N1[i],"(<= %s (- 1))"%g),
                (M1[i],Or([P1[i],N1[i]])),(M2[i],Or(["(>= %s 2)"%g,"(<= %s (- 2))"%g]))]:
        base+="(define-fun %s () Bool %s)"%(v,e)
def maskvec(code):
    return np.array([(abs(int(code))>>j)&1 for j in range(21)],np.int64)*(1 if code>0 else -1)
def neg(v):return "(not %s)"%v
for code in endcodes:
    a=-D@maskvec(code);ix=np.flatnonzero(a>0)
    assert max(a)<=2 and len(ix)
    for vs in (P1,N1):base+=ass(Or(neg(vs[i]) for i in ix))
for code in midcodes:
    a=-D@maskvec(code);ix=np.flatnonzero(a>0)
    assert max(a)<=2 and len(ix)
    base+=ass(Or(neg((M1 if a[i]==1 else M2)[i]) for i in ix))

def equal(v):return And("(= %s %d)"%(x,t) for x,t in zip(U,v))
def fourth(s,u):
    z=Z();w=ls("w",21)
    try:
        z.cmd(dec(w)+"".join(ass("(>= %s %d)"%(dot(r,w),-v)) for r,v in zip(D,s)))
        for v in (np.zeros(21,int),u,-u):
            z.cmd(ass(Or("(distinct %s %d)"%(x,t) for x,t in zip(w,v))))
        st=z.check(2500)
        if st=="sat":
            v=z.vals(w)
            assert np.any(v) and not any(np.array_equal(v,a) for a in (u,-u)) and min(s+D@v)>=0
            return st,v
        return st,None
    finally:z.close()
def fixed_move_cut(w,j):
    # The exceptions are essential for non-indicator moves: a feasible
    # translated offset is not a fourth point if it lands on 0 or +/-U.
    a=-D@w;ix=np.flatnonzero(a>0)
    if not j:
        fail=[And(["(< %s %d)"%(G[i],a[i]),"(> %s %d)"%(G[i],-a[i])]) for i in ix]
        exc=[w,-w]
    else:
        fail=[("(< %s %d)"%(G[i],(a[i]+1)//2) if j==1 else
               "(> %s %d)"%(G[i],-((a[i]+1)//2))) for i in ix]
        exc=[-j*w]
        if not np.any(w%2):exc.append(-j*(w//2))
    return ass(Or(fail+[equal(t) for t in exc]))
def raycut(v):
    # Remove this one primitive direction, separately listed as unresolved.
    j=int(np.flatnonzero(v)[0])
    return ass(Or("(distinct (* %d %s) (* %d %s))"%(v[j],U[i],v[i],U[j])
                  for i in range(21) if i!=j))
def primitive(u):
    v=u//math.gcd(*map(int,u))
    return v if v[np.flatnonzero(v)[0]]>0 else -v

reps={}
for p,(i,j) in enumerate(co):reps.setdefault(tuple(sorted((i,j-i,8-j))),p)
extra={};rays={};result=[]
for bary,p in reps.items():
    z=Z();st=Counter();begin=time.monotonic()
    stop=min(T+279,begin+max(8,(T+279-begin)/(len(reps)-len(result))))
    try:
        txt=base+ass("(>= %s 1)"%U[p])
        for a in U:txt+=ass("(<= (- %s) %s %s)"%(U[p],a,U[p]))
        # Exclude scalar multiples of signed indicators, not just 0/1.
        # A nonprimitive multiple itself has a fourth point on the axis.
        txt+=ass(Or(x for a in U for x in ["(< %s 0)"%a,
                  And(["(> %s 0)"%a,"(< %s %s)"%(a,U[p])])]))
        z.cmd(txt+"".join(extra.values())+"".join(rays.values()))
        while time.monotonic()<stop:
            chk=z.check(1000*(stop-time.monotonic()))
            if chk!="sat":st[chk]+=1;break
            u=z.vals(U);g=D@u;s=np.abs(g)
            assert max(abs(u))==u[p] and (min(u)<0 or any(0<x<u[p] for x in u))
            st["directions"]+=1
            q,w=fourth(s,u)
            if q=="unknown":st["offset timeout"]+=1;break
            if q=="sat":
                new=[]
                for j0 in (-1,0,1):
                    rel=w-j0*u
                    for perm in sym:
                        v=rel[perm]
                        for vv in (v,-v):
                            k=tuple(map(int,vv))
                            if k in extra:continue
                            expr="".join(fixed_move_cut(vv,j) for j in (-1,0,1))
                            extra[k]=expr;new.append(expr)
                assert new
                z.cmd("".join(new));st["general fourth models"]+=1
                continue
            v=primitive(u)
            assert np.array_equal(u,v) or np.array_equal(u,-v)
            rr=sp.Matrix(D[g==0].tolist()).rank()
            balanced_rank=sp.Matrix.hstack(sp.Matrix(R[:,3:]),sp.Matrix(s)).rank()
            orbit=min(tuple(map(int,primitive(v[k]))) for k in sym)
            print("FORMAL THREE ray",orbit,"rank of zero normals",rr,
                  "formal minimum realizable",balanced_rank==42,flush=True)
            for perm in sym:
                vv=primitive(v[perm]);k=tuple(map(int,vv))
                if k not in rays:rays[k]=raycut(vv);z.cmd(rays[k])
            st["formal rays retained"]+=1
    finally:z.close()
    result.append((bary,dict(st)))
    print("maximum pivot",co[p],dict(st),"seconds",round(time.monotonic()-begin,2),flush=True)
print("complete signed-indicator endpoint/midpoint libraries",bool(ec),bool(mc),
      "pivot results",result,"general move cuts including symmetries",len(extra),
      "retained formal rays including symmetry",len(rays),"elapsed",round(time.monotonic()-T,2))
tmp.cleanup()
```
