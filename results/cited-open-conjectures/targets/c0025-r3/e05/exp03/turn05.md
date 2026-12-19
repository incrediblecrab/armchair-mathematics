```python
import base64, zlib, ctypes, subprocess, tempfile
from pathlib import Path
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations
from math import lcm, prod
import numpy as np
from sympy.combinatorics import Permutation, PermutationGroup

blob=r"""c-kG6g<}<D97WG%bZo?6FhDvt7_p7+(cL3P!-&y6y1To@KpLb)lvHUIkPsA50YxMP3lO~c54`uj-#zENRBA(*7Sci4n5FX!QC)RWUV2hRowSL?%B7_Gm{EMeZ;aJRO7S^G^*cY1j*_flA`5kw2^=Ift?0{0{lyLrk%<KUAU#tk$Up^>T=n>oT(nafJ?ANx*uz)c;Vot00wXy<urAY(VB%Gr`{bbprIk}lsG|ooR%>O~QcdC&l@up5SX0SQH`S-BQmC(@RhF!j*M9zFjSiE8x$49{Mw3mwb)0U@XFY`(%Pnp*gh^`642fZs)G9@3AQ76X0A3QLm0GJF6rzzj6Q~jTmdPZjnc_IY7S0f&$|}QKtR=Mu=`<y1L38~>IgR06-X;Z~F_Zpk#;>$cBdYR*y?jq*bs?pW@q)IB;36H#q1>v?9Oh^h$tbKuU1KptD5ml1sJ~gQ?X=e^7Engxl!R6a&?5S&5<l}VS@jOxl|{>ylO?Loaz-g588w__TA**JrV?tZnnY8X=FHbn_0m2DbCt)WB2?{&QFRs36<R8c51Fa*Y@{@iL{U%Mc%R~`#&}k!pnB*bH5E=zH71GrQIXjiuBuu_6QsF}AY8N9KrMAACBqa;Ue!<`)uAg5m_|98Xr4~+0r?cE*Mw4q&Ge$I;weTRrPXX|@d=qJzyM`XMWxeG7HOS+;s#r(tqz1Roi=*JbnW76mT4#7v75FOP;%<>9_dwq_GIBYE2*#CjH5s6SizTkN>hGev?i-4Y59oWOjNAq(ML0Q2DGHJrYML+8Y(+OS<Ow-u#|iZVgRL-lnRPrn$9snnRJ#08l(K`!!>W3U_Q#Lu(_N?PR3}2Uo*^{kMysvqL=>kFzV6KZ|dz$DsavVEu)5>GFVmojx_e`lHIxIZ%yaVY^DC*>xExjMg`PR$?V{A^OcEICOt1bG}(7pOfSW#qA!?@9`?16*0RtXMVYWkcA%{97UTsNnVsWYrmxocA~O|cKkF;R1hr7833+37S1r*qp8IMCh*YR=UYC{H<MoSq+i6NcW%C)R{5H6s8P4}VnfrXx(WbjTOSPAH+Sv0q8y+;74_t!Ts^#mhRa-TnnR=>$wzA!~&p{01Y+rzRzD+X|yu#Z&raPVV%H)^wf=|qMxL509E(X}oOs2b!2D?EmxZ*Z6rxVr8LT5K7wVBGT(wgCIyJ@lJ>WJ4|Zypldv)AT&xBD@G!{+uX1#S8~iYUDq-eStrbBg?GsT-6~2itRtq;@8+ZJwp}Ha9EBT)3%rwYA$gLdi{W9gQ~OXH0$on9FUp-91pG9cyQMLx@spTNvlUO?JW7xD01qoTF~dA@?(#sf=(V=9u?H#cL@QUDSz0>ps<0!fsw*s>a!xi##H^SuLt?m1GQ4RGNn-euo)dpy{^jgdM10J|omb8{OAsD(I42rzV@&NpY4dNDbZ66}n@hH`|3^wRiWT-LLZQ(_NQ5kwI$YI^=V+#@mgwjCXBMlidwG@1jq!!<pUDu_{1g;*?c4Iq8OGaKCb@lnT4OZ@O1i!S*ANxo+JcS0Ib~RNK|q;Og#je`DG2e~RI1=^Au%t77#Z-^gRI"""
gs=np.frombuffer(zlib.decompress(base64.b85decode(blob)),dtype="<i2").reshape(2,416)
G=PermutationGroup([Permutation(g.tolist()) for g in gs])
assert G.order()==251596800
K=G.stabilizer(0)
N=np.array(sorted(next(o for o in K.orbits() if len(o)==100)))
A=np.zeros((416,416),dtype=np.uint8)
assert G.base[0]==0
for t in G.basic_transversals[0].values():
    p=np.asarray(t.array_form)
    A[p[0],p[N]]=1
B=A[np.ix_(N,N)]
J=PermutationGroup([Permutation(np.searchsorted(N,np.array(g.array_form)[N]).tolist())
                    for g in K.generators])
assert J.order()==604800

cpp=r'''
#include <vector>
#include <numeric>
#include <cstdint>
using namespace std;
using P=vector<int16_t>;
struct Lvl {int b;vector<P> T,V;P lab;};
struct Eng {
 int n; P e; vector<Lvl>L;
 Eng(int n):n(n),e(n){iota(e.begin(),e.end(),0);}
 void init(){
  P lab=e;
  for(int i=L.size()-1;i>=0;--i){
   auto&s=L[i];s.lab=lab;P par=e;
   auto root=[&](int a){while(a!=par[a]){par[a]=par[par[a]];a=par[a];}return a;};
   for(auto&t:s.T)for(int a=0;a<n;++a)par[root(lab[a])]=root(lab[t[a]]);
   for(auto&a:lab)a=root(a);
  }
 }
 const int16_t *x,*y;const uint64_t *cx,*cy;vector<P> cyc;
 using Pr=vector<pair<int,int>>;
 bool solve(int i,const P&p,const P&v,const Pr&old){
  if(i==int(L.size())){
   for(int a=0;a<n;++a)if(p[x[a]]!=y[p[a]])return false;
   return true;
  }
  for(int j=0;j<int(L[i].T.size());++j)if(branch(i,j,p,v,old))return true;
  return false;
 }
 bool branch(int i,int j,const P&p,const P&v,const Pr&old){
  auto&s=L[i];auto&t=s.T[j];auto&h=s.V[j];auto&lab=s.lab;
  int b=p[t[s.b]];
  for(int a:cyc[i]){if(cx[a]!=cy[b]||lab[h[v[b]]]!=lab[a])return false;b=y[b];}
  if(b!=p[t[s.b]])return false;
  for(auto pr:old)if(lab[h[v[pr.second]]]!=lab[pr.first])return false;
  Pr now=old;b=p[t[s.b]];
  for(int a:cyc[i]){now.push_back({a,b});b=y[b];}
  P q(n),w(n);for(int a=0;a<n;++a){q[a]=p[t[a]];w[q[a]]=a;}
  return solve(i+1,q,w,now);
 }
 long long test(const int16_t*X,const int16_t*Y,const uint64_t*CX,const uint64_t*CY,bool cent){
  x=X;y=Y;cx=CX;cy=CY;cyc.clear();
  for(auto&s:L){P c;int b=s.b;do{c.push_back(b);b=x[b];}while(b!=s.b);cyc.push_back(c);}
  Pr old;if(!cent)return solve(0,e,e,old);
  long long ans=1;
  for(int i=0;i<int(L.size());++i){
   int k=0;for(int j=0;j<int(L[i].T.size());++j)k+=branch(i,j,e,e,old);
   ans*=k;for(int a:cyc[i])old.push_back({a,a});
  }
  return ans;
 }
};
extern "C" {
void* make(int n){return new Eng(n);}
void add(void*ptr,int b,int k,const int16_t*data){
 auto*g=(Eng*)ptr;Lvl s;s.b=b;
 for(int j=0;j<k;++j){
  P p(data+j*g->n,data+(j+1)*g->n),v(g->n);
  for(int a=0;a<g->n;++a)v[p[a]]=a;
  s.T.push_back(p);s.V.push_back(v);
 }g->L.push_back(s);
}
void ready(void*p){((Eng*)p)->init();}
long long test(void*p,const int16_t*x,const int16_t*y,const uint64_t*cx,const uint64_t*cy,int c){
 return ((Eng*)p)->test(x,y,cx,cy,c);}
}
'''
tmp=tempfile.TemporaryDirectory(prefix="tower-",dir=".")
wd=Path(tmp.name).resolve()
(wd/"s.cpp").write_text(cpp)
subprocess.run(["c++","-std=c++17","-O3","-shared","-fPIC",str(wd/"s.cpp"),"-o",str(wd/"s.so")],check=True)
lib=ctypes.CDLL(str(wd/"s.so")); ptr=ctypes.c_void_p; ci=ctypes.c_int
lib.make.argtypes=[ci];lib.make.restype=ptr
lib.add.argtypes=[ptr,ci,ci,ptr];lib.ready.argtypes=[ptr]
lib.test.argtypes=[ptr,ptr,ptr,ptr,ptr,ci];lib.test.restype=ctypes.c_longlong

def order(p):
    seen=bytearray(len(p)); o=1
    for a in range(len(p)):
        if seen[a]: continue
        b=a;k=0
        while not seen[b]:seen[b]=1;k+=1;b=int(p[b])
        o=lcm(o,k)
    return o
def power(p,k):
    q=np.arange(len(p),dtype=np.int16)
    while k:
        if k%2:q=q[p]
        p=p[p];k//=2
    return q
def chars(X,p,k,r,s):
    e=np.arange(len(p));f=int((p==e).sum());t=int(X[e,p].sum())
    a=t-k-s*(f-1)
    assert a%(r-s)==0
    a//=r-s
    return 1,a,f-1-a
def gram(rows):
    assert [[sum(w*x[i]*x[j] for w,x in rows) for j in range(3)] for i in range(3)]==[
        [1,0,0],[0,1,0],[0,0,1]]
rng=np.random.default_rng(20261205)
for name,H,X,k,r,s in [("J2",J,B,36,6,-4),("G2(4)",G,A,100,20,-4)]:
    size=int(H.order()); H.schreier_sims()
    T=[np.array([p.array_form for p in tr.values()],dtype=np.int16) for tr in H.basic_transversals]
    e=np.arange(len(X),dtype=np.int16)
    eng=lib.make(len(X))
    for b,t in zip(H.base,T):lib.add(eng,int(b),len(t),t.ctypes.data)
    lib.ready(eng)
    def color(p,o):
        c=np.zeros(len(e),dtype=np.uint64);h=e
        for _ in range(o):
            h=h[p];c=c*3+X[e,h]+2*(h==e).astype(np.uint64)
        return c
    def test(p,q,pc,qc,cen):
        return lib.test(eng,p.ctypes.data,q.ctypes.data,pc.ctypes.data,qc.ctypes.data,cen)
    bysig=defaultdict(list);P=[e];C=[size];cols=[color(e,1)];mass=1
    def consider(p):
        global mass
        o=order(p)
        if o==1:return
        col=color(p,o); sig=(o,tuple(sorted(Counter(col.tolist()).items())))
        for j in bysig[sig]:
            if test(p,P[j],col,cols[j],0):return
        c=test(p,p,col,col,1)
        assert c>0 and size%c==0
        bysig[sig].append(len(P));P.append(p.copy());cols.append(col);C.append(c)
        mass+=size//c;assert mass<=size
    for i in range(5000):
        p=e
        for t in T:p=p[t[rng.integers(len(t))]]
        o=order(p);h=e
        for d in range(1,o):
            h=h[p]
            if o%d==0 or d==o-1:consider(h)
        if mass==size:break
    assert mass==size
    rows=[(Q(1,c),chars(X,p,k,r,s)) for p,c in zip(P,C)]
    gram(rows)
    Z=Counter()
    for p,c,(_,vals) in zip(P,C,rows):
        if sum(vals)==0:Z[(order(p),c,vals[1],vals[2])]+=1
    print(name,"degree and graph constituents",rows[0][1],
          "zero classes (order,C,chi+,chi-) and multiplicity",sorted(Z.items()),flush=True)
    if name=="G2(4)":
        for o in (8,12,15):
            facts=[]
            for p,c,(_,vals) in zip(P,C,rows):
                if order(p)!=o: continue
                pcs=[]
                for d in (2,3,5):
                    q=power(p,d);col=color(q,order(q))
                    pcs.append(test(q,q,col,col,1))
                facts.append((sum(vals),c,tuple(pcs)))
            print("G2(4) order",o,"(fixed,C,(C2,C3,C5))",sorted(facts),flush=True)

# For Suz identify the positive rows by actual restriction to G2(4).
# A positive class of order o and character row v fuses some nonempty
# subset of the stabilizer classes with those same invariants.
t=next(p for p,c in zip(P,C) if c==61440 and order(p)==2)
R=[t]; idx={t.tobytes():0}
invgs=np.argsort(gs,axis=1)
for x in R:
    for g,v in zip(gs,invgs):
        y=g[x[v]];key=y.tobytes()
        if key not in idx:idx[key]=len(R);R.append(y)
assert len(R)==4095
R=np.asarray(R);rc=R[(R[:,t]==t[R]).all(axis=1)]
partners=[p for p in rc if not np.array_equal(p,t) and (p[t]).tobytes() in idx and (rc[:,p]==p[rc]).all()]
assert len(partners)==2
block=np.any(np.array([t]+partners)==e,axis=0)
F=[block]; lookup={block.tobytes():0}
for b in F:
    for v in invgs:
        y=b[v];key=y.tobytes()
        if key not in lookup:lookup[key]=len(F);F.append(y)
F=np.asarray(F); Fi=F.astype(np.int16)
assert F.shape==(1365,416)
Cfar=(Fi@Fi.T==24)
S=np.zeros((1782,1782),dtype=np.uint8);S[0,1:417]=1;S[1:417,0]=1
S[1:417,1:417]=A;S[1:417,417:]=F.T;S[417:,1:417]=F;S[417:,417:]=Cfar
positive=defaultdict(list); suzrows=[]
for p,c in zip(P,C):
    far=np.array([lookup[b.tobytes()] for b in F[:,np.argsort(p)]])
    q=np.concatenate(([0],1+p,417+far))
    v=chars(S,q,416,20,-16)
    positive[(order(p),v)].append(c)
    suzrows.append((Q(1,c*sum(v)),v))
Z=[(3,34992,-3,1),(4,288,0,1),(6,432,-3,1),(6,1296,3,2),
   (8,32,0,1),(9,54,0,2),(11,11,-1,1),(12,24,-1,1),(12,36,0,1),
   (12,72,1,1),(14,28,-1,1),(18,18,0,2),(20,20,-2,1),(24,24,1,1)]
cand=defaultdict(set)
for (o,v),cs in positive.items():
    for k in range(1,len(cs)+1):
        for subset in combinations(cs,k):
            cent=sum(v)/sum(Q(1,c) for c in subset)
            if cent.denominator==1:cand[o].add(int(cent))
for o,c,a,m in Z:
    assert c not in cand[o], (o,c,cand[o])
    suzrows.append((Q(m,c),(1,a,-1-a)))
gram(suzrows)
assert sum(w for w,x in suzrows)==1
print("Suz: all (order,C) zero-class labels separate from every positive class.",
      "Exact constituent Gram matrix is I_3; identity row",suzrows[0][1],flush=True)
print("Suz positive centralizer possibilities by shared zero order:",
      {o:sorted(cand[o]) for o in sorted({z[0] for z in Z})},flush=True)
tmp.cleanup()
```
