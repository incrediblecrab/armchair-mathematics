```python
import base64, zlib, ctypes, subprocess, shutil, tempfile, time
from pathlib import Path
from collections import Counter
from fractions import Fraction
from math import lcm, prod
import numpy as np
from sympy.combinatorics import Permutation, PermutationGroup

start = time.monotonic()
def log(*a): print(*a, flush=True)
rng = np.random.default_rng(411782)
blob = r"""c-kG6g<}<D97WG%bZo?6FhDvt7_p7+(cL3P!-&y6y1To@KpLb)lvHUIkPsA50YxMP3lO~c54`uj-#zENRBA(*7Sci4n5FX!QC)RWUV2hRowSL?%B7_Gm{EMeZ;aJRO7S^G^*cY1j*_flA`5kw2^=Ift?0{0{lyLrk%<KUAU#tk$Up^>T=n>oT(nafJ?ANx*uz)c;Vot00wXy<urAY(VB%Gr`{bbprIk}lsG|ooR%>O~QcdC&l@up5SX0SQH`S-BQmC(@RhF!j*M9zFjSiE8x$49{Mw3mwb)0U@XFY`(%Pnp*gh^`642fZs)G9@3AQ76X0A3QLm0GJF6rzzj6Q~jTmdPZjnc_IY7S0f&$|}QKtR=Mu=`<y1L38~>IgR06-X;Z~F_Zpk#;>$cBdYR*y?jq*bs?pW@q)IB;36H#q1>v?9Oh^h$tbKuU1KptD5ml1sJ~gQ?X=e^7Engxl!R6a&?5S&5<l}VS@jOxl|{>ylO?Loaz-g588w__TA**JrV?tZnnY8X=FHbn_0m2DbCt)WB2?{&QFRs36<R8c51Fa*Y@{@iL{U%Mc%R~`#&}k!pnB*bH5E=zH71GrQIXjiuBuu_6QsF}AY8N9KrMAACBqa;Ue!<`)uAg5m_|98Xr4~+0r?cE*Mw4q&Ge$I;weTRrPXX|@d=qJzyM`XMWxeG7HOS+;s#r(tqz1Roi=*JbnW76mT4#7v75FOP;%<>9_dwq_GIBYE2*#CjH5s6SizTkN>hGev?i-4Y59oWOjNAq(ML0Q2DGHJrYML+8Y(+OS<Ow-u#|iZVgRL-lnRPrn$9snnRJ#08l(K`!!>W3U_Q#Lu(_N?PR3}2Uo*^{kMysvqL=>kFzV6KZ|dz$DsavVEu)5>GFVmojx_e`lHIxIZ%yaVY^DC*>xExjMg`PR$?V{A^OcEICOt1bG}(7pOfSW#qA!?@9`?16*0RtXMVYWkcA%{97UTsNnVsWYrmxocA~O|cKkF;R1hr7833+37S1r*qp8IMCh*YR=UYC{H<MoSq+i6NcW%C)R{5H6s8P4}VnfrXx(WbjTOSPAH+Sv0q8y+;74_t!Ts^#mhRa-TnnR=>$wzA!~&p{01Y+rzRzD+X|yu#Z&raPVV%H)^wf=|qMxL509E(X}oOs2b!2D?EmxZ*Z6rxVr8LT5K7wVBGT(wgCIyJ@lJ>WJ4|Zypldv)AT&xBD@G!{+uX1#S8~iYUDq-eStrbBg?GsT-6~2itRtq;@8+ZJwp}Ha9EBT)3%rwYA$gLdi{W9gQ~OXH0$on9FUp-91pG9cyQMLx@spTNvlUO?JW7xD01qoTF~dA@?(#sf=(V=9u?H#cL@QUDSz0>ps<0!fsw*s>a!xi##H^SuLt?m1GQ4RGNn-euo)dpy{^jgdM10J|omb8{OAsD(I42rzV@&NpY4dNDbZ66}n@hH`|3^wRiWT-LLZQ(_NQ5kwI$YI^=V+#@mgwjCXBMlidwG@1jq!!<pUDu_{1g;*?c4Iq8OGaKCb@lnT4OZ@O1i!S*ANxo+JcS0Ib~RNK|q;Og#je`DG2e~RI1=^Au%t77#Z-^gRI"""
gs=np.frombuffer(zlib.decompress(base64.b85decode(blob)),dtype="<i2").reshape(2,416)
H=PermutationGroup([Permutation(g.tolist()) for g in gs])
assert H.order()==251596800
hb=H.base
ht=[np.array([p.array_form for p in tr.values()],dtype=np.int16) for tr in H.basic_transversals]
e=np.arange(416,dtype=np.int16)
# Recover the unique orbital of valency 100.
K=H.stabilizer(0)
N=next(sorted(o) for o in K.orbits() if len(o)==100)
A=np.zeros((416,416),dtype=np.uint8)
for t in ht[0]: A[t[0],t[N]]=1
assert np.array_equal(A,A.T) and (A.sum(axis=1)==100).all()
def rand(T,e):
    p=e
    for t in T: p=p[t[rng.integers(len(t))]]
    return p
def order(p):
    u=bytearray(len(p)); o=1
    for a in range(len(p)):
        if u[a]: continue
        b=a; k=0
        while not u[b]: u[b]=1; b=int(p[b]); k+=1
        o=lcm(o,k)
    return o
def power(p,k):
    r=np.arange(len(p),dtype=np.int16)
    while k:
        if k&1: r=r[p]
        p=p[p]; k//=2
    return r
while True:
    p=rand(ht,e); o=order(p)
    if o%2==0:
        t=power(p,o//2)
        if np.sum(t==e)==32: break
invgs=np.argsort(gs,axis=1)
R=[t]; idx={t.tobytes():0}
for x in R:
    for g,v in zip(gs,invgs):
        y=g[x[v]]; key=y.tobytes()
        if key not in idx: idx[key]=len(R); R.append(y)
assert len(R)==4095
R=np.array(R)
comm=np.flatnonzero((R[:,t]==t[R]).all(axis=1)); Rc=R[comm]
partners=[i for i in comm if i!=0 and (t[R[i]]).tobytes() in idx and (Rc[:,R[i]]==R[i][Rc]).all()]
assert len(partners)==2
block=np.any(R[[0]+partners]==e,axis=0)
F=[block]; lookup={block.tobytes()}
for z in F:
    for v in invgs:
        b=z[v]; k=b.tobytes()
        if k not in lookup: lookup.add(k); F.append(b)
F=np.array(sorted(F,key=lambda r:r.tobytes()),dtype=np.int16)
assert F.shape==(1365,416) and (F.sum(axis=1)==96).all()
I=F@F.T
assert Counter(I[0].tolist())=={96:1,48:20,24:320,21:1024}
S=np.zeros((1782,1782),dtype=np.uint8)
S[0,1:417]=1; S[1:417,0]=1; S[1:417,1:417]=A
S[417:,1:417]=F; S[1:417,417:]=F.T; S[417:,417:]=(I==24)
U=np.arange(1782,dtype=np.int16)
n0=U[1:417]; n1=np.flatnonzero(S[1])
def isomorphism(X,Y):
    def adj(X):return [sum(1<<int(j) for j in np.flatnonzero(row)) for row in X]
    ax,ay=adj(X),adj(Y)
    def search(parts,queue):
        while queue:
            s,t=queue.pop()
            sm=sum(1<<i for i in s); tm=sum(1<<i for i in t)
            nxt=[]
            for l,r in parts:
                dl={}; dr={}
                for i in l: dl.setdefault((ax[i]&sm).bit_count(),[]).append(i)
                for i in r: dr.setdefault((ay[i]&tm).bit_count(),[]).append(i)
                if dl.keys()!=dr.keys() or any(len(v)!=len(dr[j]) for j,v in dl.items()): return
                if len(dl)==1: nxt.append((l,r)); continue
                subs=[(dl[j],dr[j]) for j in sorted(dl)]
                nxt.extend(subs); big=max(range(len(subs)),key=lambda i:len(subs[i][0]))
                queue.extend(subs[:big]+subs[big+1:])
            parts=nxt
        i=min((i for i,p in enumerate(parts) if len(p[0])>1),
              key=lambda i:len(parts[i][0]),default=None)
        if i is None:
            p=np.empty(len(X),dtype=np.int16)
            for l,r in parts:p[l[0]]=r[0]
            if np.array_equal(X,Y[np.ix_(p,p)]):return p
            return
        l,r=parts[i]; a=l[0]
        for b in r:
            one=([a],[b])
            p=search(parts[:i]+[one,(l[1:],[j for j in r if j!=b])]+parts[i+1:],[one])
            if p is not None:return p
    return search([(list(range(len(X))),list(range(len(X))))],[])
def extender(neigh):
    sub=np.arange(416)
    for k in (64,96,128,416):
        take=sub[:k]
        rows=np.packbits(S[:,neigh[take]],axis=1)
        lookup={r.tobytes():i for i,r in enumerate(rows)}
        if len(lookup)==1782: break
    assert len(lookup)==1782
    def lift(p):
        rows=np.packbits(S[:,n0[np.argsort(p)[take]]],axis=1)
        return np.fromiter((lookup[r.tobytes()] for r in rows),dtype=np.int16,count=1782)
    return lift
lift=extender(n0)
w=extender(n1)(isomorphism(A,S[np.ix_(n1,n1)]))
assert w[0]==1 and np.array_equal(S,S[np.ix_(w,w)])
HG=[lift(g) for g in gs]
GG=HG+[w[g[np.argsort(w)]] for g in HG]
assert all(np.array_equal(S,S[np.ix_(p,p)]) for p in GG)
trans={0:U}; todo=[0]
for a in todo:
    for g in GG:
        b=int(g[a])
        if b not in trans: trans[b]=g[trans[a]]; todo.append(b)
assert len(todo)==1782
t0=np.array([trans[i] for i in range(1782)])
iv=np.argsort(t0,axis=1)
for g in GG:
    h=(iv[g[U,None],g[t0[:,1:417]]]-1).astype(np.int16)
    assert h.min()>=0 and h.max()<416
    for b,t in zip(hb,ht):
        d=np.full(416,-1); d[t[:,b]]=np.arange(len(t)); j=d[h[:,b]]
        assert (j>=0).all()
        h=np.argsort(t,axis=1)[j[:,None],h]
    assert np.all(h==e)
base=[0]+[int(a)+1 for a in hb]
T=[t0]+[np.array([lift(p) for p in t]) for t in ht]
size=prod(map(len,T)); assert size==448345497600
log("Certified degree, chain base, factors, order:",len(U),base,list(map(len,T)),size,
    "elapsed",time.monotonic()-start)

cpp=r'''
#include <algorithm>
#include <vector>
#include <numeric>
#include <cstdint>
using namespace std;
using P=vector<int16_t>;
struct Level{int b;vector<P> t,inv;P lab;};
struct Eng{
 int n; vector<Level>L; P e;
 Eng(int n):n(n),e(n){iota(e.begin(),e.end(),0);}
 void init(){
  P lab=e;
  for(int i=int(L.size())-1;i>=0;--i){
   auto&s=L[i];s.lab=lab;P par=e;
   auto root=[&](int a){while(par[a]!=a){par[a]=par[par[a]];a=par[a];}return a;};
   for(auto&t:s.t)for(int a=0;a<n;++a)par[root(lab[a])]=root(lab[t[a]]);
   for(auto&a:lab)a=root(a);
  }
 }
 const int16_t *x,*y; const uint64_t *cx,*cy; vector<P> cyc;
 bool solve(int i,const P&p,const P&v,const vector<pair<int,int>>& old){
  if(i==int(L.size())){
   for(int a=0;a<n;++a)if(p[x[a]]!=y[p[a]])return false;
   return true;
  }
  for(int j=0;j<int(L[i].t.size());++j)if(branch(i,j,p,v,old))return true;
  return false;
 }
 bool branch(int i,int j,const P&p,const P&v,const vector<pair<int,int>>& old){
  auto&s=L[i];auto&t=s.t[j];auto&h=s.inv[j];auto&lab=s.lab;
  int b=p[t[s.b]];
  if(cx[s.b]!=cy[b])return false;
  for(auto pr:old)if(lab[h[v[pr.second]]]!=lab[pr.first])return false;
  for(int a:cyc[i]){if(cx[a]!=cy[b]||lab[h[v[b]]]!=lab[a])return false; b=y[b];}
  if(b!=p[t[s.b]])return false;
  vector<pair<int,int>> now=old;
  b=p[t[s.b]];for(int a:cyc[i]){now.push_back({a,b});b=y[b];}
  P q(n),w(n);for(int a=0;a<n;++a){q[a]=p[t[a]];w[q[a]]=a;}
  return solve(i+1,q,w,now);
 }
 long long test(const int16_t*X,const int16_t*Y,const uint64_t*CX,const uint64_t*CY,bool cent){
  x=X;y=Y;cx=CX;cy=CY;cyc.clear();
  for(auto&s:L){P c;int b=s.b;do{c.push_back(b);b=x[b];}while(b!=s.b);cyc.push_back(c);}
  vector<pair<int,int>> old;
  if(!cent)return solve(0,e,e,old);
  long long ans=1;
  for(int i=0;i<int(L.size());++i){
   int k=0;for(int j=0;j<int(L[i].t.size());++j)k+=branch(i,j,e,e,old);
   ans*=k;for(int a:cyc[i])old.push_back({a,a});
  }
  return ans;
 }
};
extern "C" {
void* make(int n){return new Eng(n);}
void add(void*ptr,int b,int k,const int16_t*data){
 auto*g=(Eng*)ptr;Level s;s.b=b;
 for(int j=0;j<k;++j){
  P p(data+j*g->n,data+(j+1)*g->n),v(g->n);
  for(int a=0;a<g->n;++a)v[p[a]]=a;
  s.t.push_back(p);s.inv.push_back(v);
 }g->L.push_back(s);
}
void ready(void*p){((Eng*)p)->init();}
long long test(void*p,const int16_t*x,const int16_t*y,const uint64_t*cx,const uint64_t*cy,int c){
 return ((Eng*)p)->test(x,y,cx,cy,c);}
}
'''
tmp=tempfile.TemporaryDirectory(prefix="suzuki-",dir=".")
wd=Path(tmp.name).resolve()
(wd/"s.cpp").write_text(cpp)
subprocess.run([shutil.which("c++") or "g++","-std=c++17","-O3","-shared","-fPIC",
                str(wd/"s.cpp"),"-o",str(wd/"s.so")],check=True)
lib=ctypes.CDLL(str(wd/"s.so")); ptr=ctypes.c_void_p; ci=ctypes.c_int
lib.make.argtypes=[ci];lib.make.restype=ptr
lib.add.argtypes=[ptr,ci,ci,ptr];lib.ready.argtypes=[ptr]
lib.test.argtypes=[ptr,ptr,ptr,ptr,ptr,ci];lib.test.restype=ctypes.c_longlong
eng=lib.make(1782)
for b,t in zip(base,T):lib.add(eng,b,len(t),t.ctypes.data)
lib.ready(eng)
def test(p,q,pc,qc,central=False):
    return lib.test(eng,p.ctypes.data,q.ctypes.data,pc.ctypes.data,qc.ctypes.data,central)
def color(p,o):
    h=U; c=np.zeros(1782,dtype=np.uint64)
    for j in range(1,o+1):
        h=h[p]
        c=c*3+S[U,h]+2*(h==U).astype(np.uint64)
    return c
def graphchars(p):
    f=int((p==U).sum()); tr=int(S[U,p].sum())
    a=tr-416+16*(f-1)
    assert a%36==0
    return f,a//36,f-1-a//36
goal=218963130880
reps=[]; colors=[]; cs=[]; keys={}; seen=Counter(); mass=0
def consider(p,o,code):
    global mass
    if np.any(p==U):return
    f,a,b=graphchars(p); key=(o,a); seen[key]+=1
    k=seen[key]
    if k>30 and k&(k-1):return
    col=color(p,o); sig=(key,tuple(sorted(Counter(col.tolist()).items())))
    subset=keys.setdefault(sig,[])
    for j in subset:
        if test(p,reps[j],col,colors[j]):return
    c=test(p,p,col,col,True)
    assert c and size%c==0
    mass+=size//c; subset.append(len(reps))
    reps.append(p.copy()); colors.append(col); cs.append(c)
    log("Suz zero class",len(reps),"order",o,"centralizer",c,"chi780,chi1001",(a,b),
        "rep code",code,"mass left",goal-mass,"elapsed",round(time.monotonic()-start,1))
    assert mass<=goal
for trial in range(100000):
    code=tuple(int(rng.integers(len(t))) for t in T)
    p=U
    for j,t in zip(code,T):p=p[t[j]]
    if np.any(p==U):continue
    o=order(p); w=U
    for k in range(1,o):
        w=w[p]
        if o%k==0 or (trial<100 and k==o-1):
            from math import gcd
            consider(w,o//gcd(o,k),code+(k,))
    if mass==goal or time.monotonic()-start>245:break
log("Suz certified zero mass",mass,"/",goal,"order",size,"fraction",Fraction(mass,size))
log("zero class (order,centralizer,chi780) multiplicities",
    sorted(Counter((order(p),c,graphchars(p)[1]) for p,c in zip(reps,cs)).items()))
if mass==goal:
    from math import gcd
    for j,p in enumerate(reps):
        o=order(p); found={}
        for k in range(2,o):
            if gcd(k,o)!=1:continue
            q=power(p,k); col=color(q,o)
            sig=((o,graphchars(q)[1]),tuple(sorted(Counter(col.tolist()).items())))
            found[k]=1+next(i for i in keys[sig] if test(q,reps[i],col,colors[i]))
        log("rational powers class",j+1,found)
tmp.cleanup()
```
