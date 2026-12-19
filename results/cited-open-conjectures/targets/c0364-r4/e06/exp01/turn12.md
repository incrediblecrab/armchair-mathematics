```python
import ctypes as C
from ctypes.util import find_library
from fractions import Fraction
from itertools import combinations, product
from collections import Counter
from time import monotonic
import os, re, shutil, subprocess, tempfile
import numpy as np

start=monotonic()
deadline=start+262
pending=[(1,3),(1,11),(1,32770),(1,32778),(2,6),(2,10),(2,18),(2,74),
 (2,274),(2,32776),(2,32784),(2,32792),(2,32840),(3,11),(3,32776),
 (8,24),(8,32784),(8,32786),(10,26),(16,144),(16,2192),(16,33152),
 (32769,32770),(32769,32778),(32770,32776),(32770,32784),(32770,32840),
 (32771,32776),(32776,32784),(32784,32896)]
nodes=[(i,j) for j in range(8) for i in range(j+1)]
idx={v:k for k,v in enumerate(nodes)}
I=np.array([k for k,(i,j) in enumerate(nodes) if 0<i<j<7],dtype=np.int32)
R=[]
for j in range(7):
    for i in range(j):
        R.append(tuple(idx[v] for v in ((i,j),(i+1,j+1),(i+1,j),(i,j+1))))
    for i in range(1,j+1):
        R.append(tuple(idx[v] for v in ((i,j),(i-1,j),(i-1,j-1),(i,j+1))))
        R.append(tuple(idx[v] for v in ((i,j),(i,j+1),(i-1,j),(i+1,j+1))))
R=np.array(R,dtype=np.int32)
F=np.zeros((63,36),dtype=np.int32)
for r,(a,b,c,d) in enumerate(R):
    F[r,[a,b]]=1;F[r,[c,d]]=-1
D=F[:,I]
eid={frozenset((a,b)):r for r,(a,b,c,d) in enumerate(R)}
eq=[]
for k in I:
    i,j=nodes[k]
    z=[eid[frozenset((k,idx[i+x,j+y]))] for x,y in
       ((1,0),(1,1),(0,1),(-1,0),(-1,-1),(0,-1))]
    for t in range(3):
        a,b,c,d=(z[(w+t)%6] for w in (0,1,3,4))
        assert np.array_equal(F[a]+F[b],F[c]+F[d])
        eq.append((a,b,c,d))
eq=np.array(eq,dtype=np.int32)
def decode(a):
    return (((a>>np.arange(15))&1)*(1 if a<32768 else -1)).astype(np.int32)
def vertices(key):
    return [np.zeros(15,dtype=np.int32)]+[decode(t) for t in key]
def unit(key):
    return sum(int(np.abs(a-b).sum())==1 for a,b in combinations(vertices(key),2))>=2
todo=[k for k in pending if not unit(k)]
print("covered by the cutoff-free coordinate-unit-square tests",len(pending)-len(todo),
      "remaining",todo,flush=True)

src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstring>
using namespace std;
using H=array<int,36>;
static int R[63][4],E[45][4],I[15],u[15],v[15],p,q,det;
static int *witness,m;static const int *s;static bool found,full;
static long long cnt;
extern "C" void init(const int *r,const int *e,const int *i){
    memcpy(R,r,sizeof(R));memcpy(E,e,sizeof(E));memcpy(I,i,sizeof(I));
}
extern "C" void shape(const int *a,const int *b){
    memcpy(u,a,sizeof(u));memcpy(v,b,sizeof(v));det=0;
    for(int j=1;j<15&&!det;j++)for(int i=0;i<j&&!det;i++){
        p=i;q=j;det=u[p]*v[q]-u[q]*v[p];}
    assert(det==1||det==-1);
}
static void visit(H l,H h){
    for(;;){
        bool change=false;
        for(int r=0;r<63;r++){
            auto [a,b,c,d]=R[r];int slack=m*s[r]+h[a]+h[b]-l[c]-l[d];
            if(slack<0)return;
            for(int k:{a,b})if(h[k]-slack>l[k]){l[k]=h[k]-slack;change=true;}
            for(int k:{c,d})if(l[k]+slack<h[k]){h[k]=l[k]+slack;change=true;}
        }
        if(!change)break;
    }
    int k=-1;for(int t:I)if(l[t]<h[t]&&(k<0||h[t]-l[t]<h[k]-l[k]))k=t;
    if(k<0){
        ++cnt;int a=(l[I[p]]*v[q]-l[I[q]]*v[p])/det;
        int b=(u[p]*l[I[q]]-u[q]*l[I[p]])/det;
        bool in=a>=0&&b>=0&&a+b<=m;
        for(int j=0;j<15&&in;j++)in=(l[I[j]]==a*u[j]+b*v[j]);
        if(!in){found=true;for(int j=0;j<15;j++)witness[j]=l[I[j]];}return;
    }
    for(int t=l[k];t<=h[k]&&(full||!found);t++){
        H ll=l,hh=h;ll[k]=hh[k]=t;visit(ll,hh);}
}
extern "C" long long scan(const int *sl,int scale,int all,int *out){
    s=sl;m=scale;full=all;found=false;cnt=0;witness=out;
    int c=(*max_element(s,s+63)+1)/2;
    H lo{},hi{};for(int k:I){lo[k]=-182*c*m;hi[k]=182*c*m;}
    visit(lo,hi);if(!found)assert(cnt==(m+1)*(m+2)/2);
    return found?-cnt:cnt;
}
extern "C" int balance(int *l,int *h){
    const int inf=100000000;
    for(int pass=0;pass<70;pass++){
        bool changed=false;
        for(auto &e:E)for(int side=0;side<2;side++)for(int t=0;t<2;t++){
            int a=e[2*side+t],b=e[2*side+1-t],c=e[2-2*side],d=e[3-2*side];
            if(h[b]!=inf){int z=l[c]+l[d]-h[b];if(z>l[a]){l[a]=z;changed=true;}}
            if(h[c]!=inf&&h[d]!=inf){int z=h[c]+h[d]-l[b];if(z<h[a]){h[a]=z;changed=true;}}
            if(h[a]<l[a])return 0;
            if(l[a]>1000)return 1;
        }
        if(!changed)break;
    }
    return 1;
}
'''
Z=C.CDLL(find_library("z3"))
def bind(obj,n,r,*a):
    f=getattr(obj,n);f.argtypes=list(a);f.restype=r;return f
ptr=C.c_void_p
mkcfg=bind(Z,"Z3_mk_config",ptr)
mkctx=bind(Z,"Z3_mk_context",ptr,ptr)
dcfg=bind(Z,"Z3_del_config",None,ptr)
dctx=bind(Z,"Z3_del_context",None,ptr)
ev=bind(Z,"Z3_eval_smtlib2_string",C.c_char_p,ptr,C.c_char_p)
class Solver:
    def __init__(self,text):
        c=mkcfg();self.z=mkctx(c);dcfg(c);self.add(text)
    def run(self,t):return ev(self.z,t.encode()).decode().strip()
    def add(self,t):
        if t:
            out=self.run(t);assert not out,out
    def close(self):dctx(self.z)
def number(x):
    if isinstance(x,str):return Fraction(x)
    if x[0]=="-":return -number(x[1])
    assert x[0]=="/",x
    return number(x[1])/number(x[2])
def values(Q,prefix,n):
    tx=Q.run("(get-value ("+" ".join(prefix+str(k) for k in range(n))+"))")
    stack=[[]]
    for t in re.findall(r"\(|\)|[^\s()]+",tx):
        if t=="(":stack.append([])
        elif t==")":
            x=stack.pop();stack[-1].append(x)
        else:stack[-1].append(t)
    dic={k:number(v) for k,v in stack[0][0]}
    return [dic[prefix+str(k)] for k in range(n)]
def form(row,names):
    t=[]
    for k in np.flatnonzero(row):
        assert abs(row[k])==1
        t.append(names[k] if row[k]==1 else "(- %s)"%names[k])
    return "(+ "+" ".join(t)+")" if len(t)>1 else (t or ["0"])[0]
def ass(t):return "(assert "+t+")"
def ors(ts):return "(or false "+" ".join(ts)+")"
def enc(cl):return ass(ors(["(<= s%d %d)"%(r,t-1) for r,t in cl]))
y=["y%d"%k for k in range(15)]
s=["s%d"%k for k in range(63)]
INF=10**8
zero=np.zeros(15,dtype=np.int32)
B=((np.arange(1,32768)[:,None]>>np.arange(15))&1).astype(np.int8)
sparse=[]
for k in range(2,5):
    for pos in combinations(range(15),k):
        for sg in product((-1,1),repeat=k):
            if len(set(sg))==1:continue
            w=np.zeros(15,dtype=np.int8);w[list(pos)]=sg;sparse.append(w)
W=np.vstack((B,-B,np.array(sparse)));DW=W@D.astype(np.int8).T
del B,sparse

def certificate(sl,O,dy):
    f=[None]*36;f[0]=f[1]=f[2]=0
    while None in f:
        before=f.count(None)
        for r,verts in enumerate(R):
            miss=[k for k in verts if f[k] is None]
            if len(miss)==1:
                k=miss[0]
                f[k]=int(F[r,k])*(int(sl[r])-sum(int(F[r,j])*f[j] for j in verts if j!=k))
        assert f.count(None)<before
    f=np.array(f,dtype=np.int64)
    assert np.array_equal(F@f,sl)
    paths=[[idx[0,j] for j in range(8)],[idx[j,7] for j in range(8)],[idx[j,j] for j in range(8)]]
    l,m,n=[np.diff(f[path]) for path in paths]
    a=max(0,-min(l),-min(n));b=max(0,-min(m))
    f+=np.array([a*j+b*i for i,j in nodes],dtype=np.int64)
    parts=[tuple(map(int,np.diff(f[path]))) for path in paths]
    assert all(v[-1]>=0 and all(x>=z for x,z in zip(v,v[1:])) for v in parts)
    assert scan(sl,1,True)[0]==3
    sums15={tuple(i*O[1]+j*O[2]) for i in range(16) for j in range(16-i)}
    assert len(sums15)==136 and tuple(dy) not in sums15 and min(D@dy+15*sl)>=0
    print("COUNTEREXAMPLE partitions",parts,"base",sorted(tuple(map(int,f[I]+o)) for o in O),
          "Y15",tuple(map(int,15*f[I]+dy)),flush=True)
    for m in range(2,16):
        cnt,w=scan(sl,m,True)
        if cnt<0:
            print("first failure",m,"exact stretched count",-cnt,"extra",tuple(map(int,m*f[I]+w)),flush=True)
            return
    raise AssertionError("scale-15 discrepancy not reproduced")

def prepare(key):
    O=vertices(key);u,v=O[1:]
    sh(u,v)
    L=np.maximum.reduce([-D@o for o in O])
    l=L.copy();h=np.full(63,INF,dtype=np.int32)
    for it in range(10):
        if not bal(l,h) or scan(l)[0]<0:return None
        changed=False
        for r in np.flatnonzero(h>l):
            ll=l.copy();hh=h.copy();ll[r]+=1
            if not bal(ll,hh) or scan(ll)[0]<0:
                h[r]=l[r];changed=True
        if not changed:break
    if not bal(l,h) or scan(l)[0]<0:return None
    clauses=set()
    for o in O:
        ds=D@o
        need=-DW-ds.astype(np.int8)
        unmet=need>l
        ids=(np.sum(unmet,axis=1)<=4)&~np.any(need>h,axis=1)
        for t in O:ids &= ~np.all(W==(t-o),axis=1)
        for j in np.flatnonzero(ids):
            cl=tuple((int(r),int(need[j,r])) for r in np.flatnonzero(unmet[j]))
            if not cl:return None
            clauses.add(cl)
    p,q=next((i,j) for i,j in combinations(range(15),2) if u[i]*v[j]!=u[j]*v[i])
    det=int(u[p]*v[q]-u[q]*v[p]);assert abs(det)==1
    aa=form([v[q]//det,-v[p]//det],[y[p],y[q]])
    bb=form([-u[q]//det,u[p]//det],[y[p],y[q]])
    return O,l,h,clauses,p,q,aa,bb

def query(data,end,realfirst):
    O,l,h,clauses,p,q,aa,bb=data;u,v=O[1:]
    sh(u,v);counts=Counter()
    for typ in (["Real","Int"] if realfirst else ["Int"]):
        logic="QF_LRA" if typ=="Real" else "QF_LIA"
        text=["(set-logic "+logic+")"]+["(declare-const %s %s)"%(k,typ) for k in s+y]
        text += [ass("(>= s%d %d)"%(r,z)) for r,z in enumerate(l)]
        text += [ass("(<= s%d %d)"%(r,z)) for r,z in enumerate(h) if z<INF]
        text += [ass("(= (+ s%d s%d) (+ s%d s%d))"%tuple(t)) for t in eq]
        text += [ass("(>= (+ (* 15 s%d) %s) 0)"%(r,form(row,y))) for r,row in enumerate(D)]
        text += ["(define-fun aa () %s %s)"%(typ,aa),"(define-fun bb () %s %s)"%(typ,bb)]
        outside=["(<= aa (- 1))","(<= bb (- 1))","(>= (+ aa bb) 16)"]
        for k in range(15):
            if k in (p,q):continue
            z="(- %s %s)"%(y[k],form([u[k],v[k]],["aa","bb"]))
            outside.extend(["(<= %s (- 1))"%z,"(>= %s 1)"%z])
        text += [ass(ors(outside))]+[enc(c) for c in sorted(clauses)]
        Q=Solver("\n".join(text))
        try:
            while monotonic()<end:
                ms=max(1,int(1000*(end-monotonic())))
                ans=Q.run("(set-option :timeout %d)\n(check-sat)"%ms)
                if ans=="unsat":return "UNSAT "+typ,counts
                if ans=="unknown":return "unknown",counts
                assert ans=="sat",ans
                raw=values(Q,"s",63)
                upper=np.array([-((-z.numerator)//z.denominator) for z in raw],dtype=np.int32)
                assert np.all(upper>=l) and np.all(upper<=h)
                cnt,w=scan(upper)
                if cnt>0:
                    assert cnt==3
                    if typ=="Real":counts["integer restarts"]+=1;break
                    yy=values(Q,"y",15)
                    assert all(z.denominator==1 for z in raw+yy)
                    certificate(upper,O,np.array(list(map(int,yy)),dtype=np.int64))
                    return "counterexample",counts
                counts[typ+" fourth models"]+=1
                g=np.maximum(l,-D@w)
                for r in sorted(np.flatnonzero(g>l),key=lambda j:-int(g[j]-l[j])):
                    if g[r]<=l[r]:continue
                    trial=g.copy();trial[r]=l[r]
                    cnt2,w2=scan(trial)
                    if cnt2<0:
                        w=w2;g=np.maximum(l,-D@w)
                        assert np.all(g<=trial)
                cl=tuple((int(r),int(g[r])) for r in np.flatnonzero(g>l))
                assert cl not in clauses and all(raw[r]>t-1 for r,t in cl)
                clauses.add(cl)
                Q.add(enc(cl))
            else:return "unknown",counts
        finally:Q.close()
    return "unknown",counts

with tempfile.TemporaryDirectory() as td:
    path=os.path.join(td,"oracle.cpp");so=os.path.join(td,"oracle.so")
    with open(path,"w") as f:f.write(src)
    subprocess.run([shutil.which("g++") or "clang++","-std=c++17","-O3","-shared","-fPIC",path,"-o",so],check=True)
    A=C.CDLL(so)
    arr=np.ctypeslib.ndpointer(np.int32,flags="C_CONTIGUOUS")
    bind(A,"init",None,arr,arr,arr)(R,eq,I)
    sh=bind(A,"shape",None,arr,arr)
    bal=bind(A,"balance",C.c_int,arr,arr)
    native=bind(A,"scan",C.c_longlong,arr,C.c_int,C.c_int,arr)
    def scan(sl,m=1,all=False):
        w=np.empty(15,dtype=np.int32)
        count=native(np.ascontiguousarray(sl,dtype=np.int32),m,int(all),w)
        return count,w
    results={};work={};stats=Counter()
    for key in todo:
        d=prepare(key)
        if d is None:results[key]="forced fourth or incompatible"
        else:work[key]=d
    for rnd in range(2):
        keys=list(work)
        for i,k in enumerate(keys):
            if monotonic()>=deadline:break
            budget=min(9 if rnd==0 else 90,(deadline-monotonic())/(len(keys)-i))
            ans,st=query(work[k],monotonic()+budget,rnd==0)
            stats.update(st);results[k]=ans
            print(k,ans,dict(st),"seconds",round(monotonic()-start,1),flush=True)
            if ans=="counterexample":raise SystemExit
            if ans!="unknown":del work[k]
        if not work:break
    print("30 final representatives: previously certified unit-square",30-len(todo),
          "direct results",dict(Counter(results.values())),"remaining",list(work),
          "diagnostics",dict(stats),flush=True)
```
