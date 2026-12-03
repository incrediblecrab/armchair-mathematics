```python
from itertools import combinations as C, permutations, product, islice
from functools import lru_cache
from collections import defaultdict, Counter
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import base64,zlib,struct,ctypes as ct,subprocess,shutil
from pysat.solvers import Solver

def bits(x): return tuple(i for i in range(x.bit_length()) if x>>i&1)
def mask(it): return sum(1<<i for i in it)

@lru_cache(None)
def aut(S):
    G,A=S; cells=defaultdict(list)
    for i in range(sum(g.bit_count() for g in G)):
        cells[next(g.bit_count() for g in G if g>>i&1),
              tuple(sorted(a.bit_count() for a in A if a>>i&1))].append(i)
    cells=list(cells.values()); ans=[]
    for pp in product(*(permutations(c) for c in cells)):
        g=list(range(sum(map(len,cells))))
        for c,q in zip(cells,pp):
            for i,j in zip(c,q): g[i]=j
        def image(q): return mask(g[i] for i in bits(q))
        if all(image(q) in G for q in G) and all(image(q) in A for q in A): ans.append(tuple(g))
    return ans

def templates(S):
    G,A=S; n=sum(g.bit_count() for g in G); M=len(A)
    cg={i:h for h,q in enumerate(G) for i in bits(q)}
    pl={(i,j):h for h,q in enumerate(A) for i in bits(q) for j in bits(q) if i!=j}
    f=[]; nv=0
    def var():
        nonlocal nv
        nv+=1; return nv
    def order(n):
        o={}
        for i,j in C(range(n),2):
            z=var(); o[i,j]=z; o[j,i]=-z
        for i,j,k in C(range(n),3):
            u,v,w=o[i,j],o[j,k],o[k,i]; f.extend(((u,v,w),(-u,-v,-w)))
        return o
    O=order(len(G)); T=order(M); Y={}
    for q in G:
        pp=bits(q)
        for (i,j),v in order(len(pp)).items(): Y[pp[i],pp[j]]=v
    cut=max(range(len(G)),key=lambda i:G[i].bit_count())
    f.extend((O[cut,k],) for k in range(len(G)) if k!=cut)
    aa=[g for g in aut(S) if all(G[cut]>>g[i]&1 for i in bits(G[cut]))]
    for i in range(n):
        for j in {g[i] for g in aa}-{i}:
            f.append(((-Y[i,j] if cg[i]==cg[j] else O[cg[i],cg[j]]),))
        aa=[g for g in aa if g[i]==i]
    side={}
    for e,q in enumerate(A):
        for k in range(n):
            if q>>k&1: continue
            v=side[e,k]=var()
            for i in bits(q):
                if cg[i]==cg[k]:
                    z=Y[i,k]; f.extend(((-v,z),(v,-z)))
                else:
                    z=O[cg[i],cg[k]]; w=T[pl[i,k],e]
                    f.extend(((-z,-v,w),(-z,v,-w),(z,-v,-w),(z,v,w)))
    keep=sorted({abs(v) for dic in (O,Y,side) for v in dic.values()})
    with Solver(name='g4',bootstrap_with=f) as s:
        while s.solve():
            m=set(s.get_model())
            gs=sorted(range(len(G)),key=lambda i:sum(O[j,i] in m for j in range(len(G)) if j!=i))
            Q=[(q,mask(i for i in range(n) if not q>>i&1 and side[e,i] not in m)) for e,q in enumerate(A)]
            Z=[]
            for i in range(n):
                es=sorted((e for e,q in enumerate(A) if q>>i&1),key=lambda e:sum(T[d,e] in m for d in range(M) if d!=e))
                below=mask(k for k in range(n) if k!=i and (Y[k,i] in m if cg[i]==cg[k] else O[cg[i],cg[k]] in m))
                row=[]
                for e in es:
                    row.extend((len(Q),e)); Q.append((1<<i,below))
                    assert below&~A[e]==Q[e][1]
                    below^=A[e]^(1<<i)
                row.append(len(Q)); Q.append((1<<i,below)); Z.append(tuple(row))
            yield tuple(G[h] for h in gs),tuple(Q),tuple(Z)
            s.add_clause([-v if v in m else v for v in keep])

cpp=r'''
#include <algorithm>
#include <vector>
#include <cstdint>
#include <cstring>
using U=uint64_t;
inline int ix(U a){return __builtin_ctzll(a);}
inline int ct(U a){return __builtin_popcountll(a);}
struct Path{int s,sm,own,cost,r[9];U edges;};
struct State{U d[9][40],fs[32];int used,assign[9];};
struct Solver{
 int n,m,E,F,H,P,W,blue[32],deg[9]{},rd[9]{},owner[64],below[64],sym[9][9]{},ij[9][9],unsafe;
 U red[9]{},ec[31][40]{},ep[64][40]{};
 std::vector<Path> paths; std::vector<U> compat;
 long long nodes=0,limit;
 int chosen[9],edgewit[32];
 U *tab(int p,int i){return compat.data()+(p*(n+1)+i)*W;}
 int dfs(State &s){
  if(++nodes>limit)return -1;
  bool dirty=true;
  while(dirty){
   dirty=false;
   U reach[9]{};
   for(int j=0;j<m;j++)if(s.assign[j]<0){
    int cnt=0;for(int k=0;k<W;k++)cnt+=ct(s.d[j][k]);if(!cnt)return 0;
    if(cnt<=H){
     for(int k=0;k<W;k++)for(U x=s.d[j][k];x;x&=x-1)reach[j]|=paths[k*64+ix(x)].edges;
    }else{
     for(int e=0;e<H;e++)for(int k=0;k<W;k++)if(s.d[j][k]&ep[e][k]){reach[j]|=U(1)<<e;break;}
    }
   }else reach[j]=paths[s.assign[j]].edges;
   for(int f=0;f<F;f++){
    U v=s.fs[f];for(int j=0;j<m;j++)if(blue[f]>>j&1)v&=reach[j];
    if(!v)return 0;if(v!=s.fs[f]){s.fs[f]=v;dirty=true;}
   }
   for(int i=0;i<n;i++){
    int only=-1,cost=0,blocked=0;
    for(int f=0;f<F;f++)if(s.fs[f]&red[i]){
     only=only==-1?f:-2;
     if(!(s.fs[f]&~red[i])){
      if(blocked&blue[f])return 0;
      blocked|=blue[f];cost+=ct(blue[f]);
     }
    }
    if(cost+rd[i]>m||(unsafe&&only==-1))return 0;
    if(unsafe&&only>=0&&(s.fs[only]&~red[i])){s.fs[only]&=red[i];dirty=true;}
    for(int f=0;f<F;f++)if((s.fs[f]&red[i])&&(s.fs[f]&~red[i])&&
       ((blue[f]&blocked)||ct(blue[f])+cost+rd[i]>m)){s.fs[f]&=~red[i];dirty=true;}
   }
   for(int f=0;f<F;f++)if(ct(s.fs[f])<=8){
    U ok[40]{};for(U h=s.fs[f];h;h&=h-1){int e=ix(h);for(int k=0;k<W;k++)ok[k]|=ep[e][k];}
    for(int j=0;j<m;j++)if(blue[f]>>j&1 && s.assign[j]<0)
     for(int k=0;k<W;k++)if(s.d[j][k]&~ok[k]){s.d[j][k]&=ok[k];dirty=true;}
   }
   for(int e=0;e<E;e++)if(!(s.used>>e&1)){
    int j0=-1;for(int j=0;j<m;j++)if(s.assign[j]<0){
     bool has=false;for(int k=0;k<W&&!has;k++)has=s.d[j][k]&ec[e][k];
     if(has){if(j0>=0){j0=-2;break;}j0=j;}
    }
    if(j0==-1)return 0;
    if(j0>=0)for(int k=0;k<W;k++)if(s.d[j0][k]&~ec[e][k]){s.d[j0][k]&=ec[e][k];dirty=true;}
   }
  }
  int j0=-1,best=1<<29,col=-1;
  for(int j=0;j<m;j++)if(s.assign[j]<0){
   int v=0;for(int k=0;k<W;k++)v+=ct(s.d[j][k]);if(!v)return 0;
   if(v<best){best=v;j0=j;}
  }
  for(int e=0;e<E;e++)if(!(s.used>>e&1)){
   int v=0;for(int j=0;j<m && v<best;j++)if(s.assign[j]<0)for(int k=0;k<W;k++)v+=ct(s.d[j][k]&ec[e][k]);
   if(!v)return 0;if(v<best){best=v;col=e;}
  }
  if(j0<0){
   int g=-1,z=65;for(int f=0;f<F;f++)if(ct(s.fs[f])>1&&ct(s.fs[f])<z){z=ct(s.fs[f]);g=f;}
   if(g<0){std::copy(s.assign,s.assign+m,chosen);for(int f=0;f<F;f++)edgewit[f]=ix(s.fs[f]);return 1;}
   for(U h=s.fs[g];h;h&=h-1){State z=s;z.fs[g]=h&-h;int v=dfs(z);if(v)return v;}return 0;
  }
  for(int j=0;j<m;j++)if(s.assign[j]<0&&(col>=0||j==j0)){
   for(int k=0;k<W;k++)for(U h=s.d[j][k]&(col<0?~U(0):ec[col][k]);h;h&=h-1){
    int p=64*k+ix(h);auto&a=paths[p];State z=s;z.used|=a.own;z.assign[j]=p;
    bool ok=true;
    for(int f=0;f<F;f++)if(blue[f]>>j&1){z.fs[f]&=a.edges;if(!z.fs[f]){ok=false;break;}}
    if(!ok)continue;
    for(int i=0;i<m&&ok;i++)if(i!=j){
     int f=ij[i][j],q=z.assign[i];
     if(q>=0){
      if(f>=0){
       U avail=0;for(U hh=z.fs[f];hh;hh&=hh-1){int e=ix(hh);if(tab(p,owner[e])[q/64]>>(q%64)&1)avail|=U(1)<<e;}
       z.fs[f]=avail;if(!avail)ok=false;
      }
     }else{
      U nz=0,poss[40]{};
      if(f<0)std::copy(tab(p,n),tab(p,n)+W,poss);
      else for(U hh=z.fs[f];hh;hh&=hh-1){U*t=tab(p,owner[ix(hh)]);for(int l=0;l<W;l++)poss[l]|=t[l];}
      for(int l=0;l<W;l++){
       if(sym[j][i])poss[l]&=l<k?0:l>k?~U(0):((~U(0)<<(p%64)) & ~(U(1)<<(p%64)));
       if(sym[i][j])poss[l]&=l>k?0:l<k?~U(0):((U(1)<<(p%64))-1);
       nz|=(z.d[i][l]&=poss[l]);
      }
      if(!nz)ok=false;
     }
    }
    if(ok){int r=dfs(z);if(r)return r;}
   }
  }return 0;
 }
 int run(const int*x,int u,long long lim){
  unsafe=u;limit=lim;n=*x++;m=*x++;E=*x++;F=*x++;H=*x++;P=*x++;W=(P+63)/64;
  if(W>40||H>64||n>9||m>9||E>=31||F>=32)return -2;
  for(int e=0;e<H;e++){owner[e]=*x++;below[e]=*x++;red[owner[e]]|=U(1)<<e;}
  for(int i=0;i<n;i++)rd[i]=*x++;
  for(int i=0;i<m;i++)for(int j=0;j<m;j++)ij[i][j]=-1;
  for(int f=0;f<F;f++){blue[f]=*x++;for(int i=0;i<m;i++)if(blue[f]>>i&1){
    deg[i]++;for(int j=0;j<m;j++)if(blue[f]>>j&1)ij[i][j]=f;}}
  for(int i=0;i<m;i++)for(int j=0;j<m;j++)sym[i][j]=*x++;
  compat.resize(P*(n+1)*W);State s{};
  for(int i=0;i<m;i++)s.assign[i]=-1;
  for(int f=0;f<F;f++)for(int i=0;i<n;i++)if(rd[i]+ct(blue[f])<=m)s.fs[f]|=red[i];
  for(int p=0;p<P;p++){
   Path a{};a.s=*x++;a.sm=*x++;a.own=*x++;a.cost=*x++;
   for(int i=0;i<n;i++){a.r[i]=*x++;int e=*x++;if(e>=0){a.edges|=U(1)<<e;ep[e][p/64]|=U(1)<<(p%64);}}
   for(int e=0;e<E;e++)if(a.own>>e&1)ec[e][p/64]|=U(1)<<(p%64);
   for(int j=0;j<m;j++)if(a.cost+deg[j]<=n)s.d[j][p/64]|=U(1)<<(p%64);
   paths.push_back(a);
  }
  for(int p=0;p<P;p++)for(int q=p;q<P;q++){
   auto&a=paths[p];auto&b=paths[q];if(a.own&b.own)continue;
   int gt=0,lt=0;for(int i=0;i<n;i++){gt|=(a.r[i]<b.r[i])<<i;lt|=(a.r[i]>b.r[i])<<i;}
   auto allow=[&](int i){tab(p,i)[q/64]|=U(1)<<(q%64);tab(q,i)[p/64]|=U(1)<<(p%64);};
   if(a.s==b.s && (!((gt&a.sm)|(lt&~a.sm))||!((lt&a.sm)|(gt&~a.sm))))allow(n);
   for(U hh=a.edges&b.edges;hh;hh&=hh-1){
    int e=ix(hh),pat=a.sm^b.sm^below[e];
    if((a.s<=b.s && !((gt&~pat)|(lt&pat)))||(a.s>=b.s && !((lt&~pat)|(gt&pat))))allow(owner[e]);
   }
  }
  return dfs(s);
 }
};
extern "C" int run(const int*x,int u,long long budget,long long*nn,int*w){
 Solver s{};int r=s.run(x,u,budget);*nn=s.nodes;if(r==1){
 std::copy(s.chosen,s.chosen+s.m,w);std::copy(s.edgewit,s.edgewit+s.F,w+s.m);}return r;
}
'''
tmp=TemporaryDirectory(); d=Path(tmp.name)
(d/"cover.cpp").write_text(cpp)
subprocess.run([shutil.which("c++") or "g++","-std=c++14","-O3","-shared","-fPIC",str(d/"cover.cpp"),"-o",str(d/"cover.so")],check=True)
fn=ct.CDLL(str(d/"cover.so")).run
I=ct.c_int; LL=ct.c_longlong
fn.argtypes=[ct.POINTER(I),I,LL,ct.POINTER(LL),ct.POINTER(I)]
@lru_cache(1024)
def paths(t,cap,unsafe):
    RG,Q,rows=t; n=len(rows); M=sum(q.bit_count()>1 for q,b in Q)
    pos={(i,e):k for i,row in enumerate(rows) for k,e in enumerate(row)}
    pi=[]; allm=(1<<n)-1
    for s in range(1,len(RG)+1):
        above=sum(RG[s:]); lookup=defaultdict(list)
        for u,(q,b) in enumerate(Q): lookup[(above^b)&~q].append((u,q))
        rank=[-1]*(2*n)
        def dfs(state,own,cost):
            if state==allm:
                if own or not unsafe: pi.append((s,allm^above,own,cost,*rank))
                return
            for u,q in lookup[state]:
                nc=cost+(q.bit_count() if u<M else 0)
                if nc>cap: continue
                for i in bits(q): rank[2*i:2*i+2]=pos[i,u],u-M if u>=M else -1
                dfs(state|q,own|(1<<u) if u<M else own,nc)
        dfs(0,0,0)
    return tuple(pi)

def test(t,Z,limit,unsafe=True):
    RG,Q,rows=t; G,B=Z; n=len(rows); m=sum(g.bit_count() for g in G)
    M=sum(q.bit_count()>1 for q,b in Q); H=len(Q)-M
    cap=n-min(sum(q>>j&1 for q in B) for j in range(m))
    pi=paths(t,cap,unsafe); sy=[[0]*m for j in range(m)]
    if unsafe:
        a=aut(Z)
        for i in range(m):
            for j in {g[i] for g in a}-{i}: sy[i][j]=1
            a=[g for g in a if g[i]==i]
    words=[n,m,M,len(B),H,len(pi)]
    for q,b in Q[M:]: words.extend((bits(q)[0],b))
    words.extend((len(row)-1)//2 for row in rows)
    words.extend(B); words.extend(x for row in sy for x in row); words.extend(x for row in pi for x in row)
    nn=LL(); w=(I*42)()
    res=fn((I*len(words))(*words),unsafe,limit,ct.byref(nn),w)
    return res,nn.value,(tuple(pi[v] for v in w[:m]),tuple(w[m:m+len(B)])) if res==1 else None
def det(a,b,c):
    return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
def st(p,P):
    G={mask(i for i,x in enumerate(P) if not det(p,q,x)) for q in P}
    A={mask(i for i,x in enumerate(P) if not det(q,r,x)) for q,r in C(P,2) if det(p,q,r)}
    return tuple(sorted(G)),tuple(sorted(A))
p=(1,0,0)
ctrl=(st(p,[(-1,0,1),(1,0,1),(0,-1,1),(0,0,1),(0,1,1)]),
      st(p,[(0,1,0),(-1,-2,1),(-1,2,1),(1,-2,1),(1,2,1)]))
for S,Z in (ctrl,ctrl[::-1]):
    assert any(test(t,Z,100000,False)[0]==1 for t in templates(S))
def parse(h,s):
    raw=zlib.decompress(base64.b85decode(s)); assert sha256(raw).hexdigest()==h
    words=iter(struct.unpack("<"+"H"*(len(raw)//2),raw)); D={}
    for _ in range(next(words)):
        a=next(words); G=[next(words) for _ in range(next(words))]; A=[next(words) for _ in range(next(words))]
        G.extend(1<<i for i in bits(511^sum(G)))
        for i,j in C(range(9),2):
            q=(1<<i)|(1<<j)
            if not any(x&q==q for x in G+A): A.append(q)
        D[a]=tuple(sorted(G)),tuple(sorted(A))
    ids=list(D); return D,[(ids[a],ids[b]) for a,b in zip(words,words)]

# SHARDS
sh=[
("512797dac82b2eb2d02812021b4fd3cb8fb7e1fdaa20a71ab25736a8ded7acd0",r"""c-n2(eQ;D)9mer<_ind93)+yx6dMSTmbWDY$Q#+q%O)WtytGMx5FoKhlQ!$_Dz9m~fR+url-Af%3IU?l&=y*nbVkP+$Nu3+u|;PJ)oQEQI-`y{qt?!JrZ`p|9lz(?yJYXVJ9j>FHqY<ebMBtKZ+TU$obD4vqCo`2ZK6QjBmN-Tj3HwcX}Kq@Q)!cy){{1fK`mW7-4ye4<c;)h@}y1lF3*uStKP@8bQ8Vh$cEw0Tghc_J)fKJ6Ss>z;djzcjd}T|O2S#$0(#YnWLC0J^>Sy6@-uT!WakU)(PlgS9un7$SIP2NfpAv#U8i3%EBl_)FFSip^_$Hs6WI?{R_@Avq_VIpyHsGRS+ld(3*_p$v&#j3HJ&@Y;vC^<R`ye8mh9{;l})UI%&w}L-PtuYvpaj+nc1EGT#Y#D%HB~u^R)Dr^qehH!k3l3tLAoR?~#SI>{pC9-;-W<=FZOES9`m&57hDK>0i~}bI5N|*%i@YoHIUhR<hfb-cY}GsW|3J|EbcjmVQb)$CLhxwA7RSn<LB1k^jf}<=yFj)qLGrY8IO6$b3e28X)cVq*GMi<63%Kp<FXPom%KuN2ce~)W~}JX0aT(iC_FyF;x_bxuR7(DQb*2jH|`=oZiYcDs?$4KP%4M5%kJC#rEvp%DZZ`(Hxcc)M&XX&&@Q&9qRsNR~Cxbg=zE|XN=LAnLC?aIq&R~@>DK3`*<ra&y?qWOO8tAEPb@gPNim+zE7r7TO!Y}mYd&asaP+Lh(C!lMyNzyPq`}L68o(5dn$D$_MOLDX>dmKR;C4g>inD}rf~)=5N+al=h*Us_Or%YDG17ELNZ6CNL5lfDznsRmvU6XK~tE{x=qw%r7dXx3UUqHl`TPg4{v3=+UHV^%Kbt6O7wXu4><F9D-SyJcq{){Zi;;MJNU$BcmhqY@Ug;me23}cE^)VL7DvSt<6|RV<qe*^u)==U>3LCwsmAeE?yQhcd2c?WLY@z~D#aCkRXL_s!(BU2<x|Ih3%N|65+54}tK^%AJ3FlUC0*HIm8tr<)1#`VVPt2ISJ|uNPLDbJyVD`Hzt5FDT_sn~ogG(W>gh98_S=p-J;DA-Eqhk&ucs%~{(5?<%CF|q^WRmQyb%>~Rm(Ie-W2PN?-+kn>13|6?DWqnovo#RA(cG`UFnA^?bg!2SNloxJ^4q~avk;blWJ3C_UdNR8`XYi1b5yW%A8dNVg~P03q-vb;u}U(F3%fx9wi^lk;g)rw=%slOr^zB*~r{yRV9_9G7^&CAy?)5A^B`bsW;3_Wh1lvASCZ1$GF3}^VdSAdiv`5-*U`-S<Ucaj=Am1Cu*Ohx*NDFH=NPDmH)9`_MJbI|5)Wd%R7r*Sz*cRS>9jmBVHgH)jHN%_H$X!8=d}{70Kl5tju%Voj0p|(37vXO!bu1^9`0?jpMCswK7j4cfQTC@928o;T)-+?^JoxlXt2k^5$KZ-&rBO(ruac`?Qw#INwdrhpo(iA-Af#dn0cXrqN-%XpC5<^LDORMy<?yrCxc#vft{Gp2|yVANjVUS1vm9T=G;dsZ}gu?E^O}w{z!y!?N$5VJ*L6na&%iJO7DgkD}*S)%d0Azsc<Unlp}`zis)QJgHTFVP)>;?)=wkq$W>(-F3!J<iBy9u@m|GH)qx>A6S|90C)adwMVW>bu4qAn#?s<!+TJxctV_{mS_Clcx%+B{)^<9E>~zY>lrUsX4J1%Qa+vSM2IdSL>%M7;IqMJAFYqpq%~>%Y71bJkoR#vZ(x4jCj4RtI?;t5^r8>_h#-m><QNI0F~+^V3vou2+a&eGk^gN67&pMU0mcn5Zh(FP#tkrTfN=wi8(`c3;|3TvpvFibjWLXK4t62VsB)W(9q2?CdeDnL^do{OVvzeJkY+ErO~o|qKqtD;gI@HZ9}z?mLmUaD#S~G-w^@WB7Gnv@u@uWtfl5@N2DJ!bC01h%!l*+%)}j$jXhsWKu^C&j8+))9`>-DaIDmsVgu_VU2vRtOVVuTUjBpi~p%QyBfHbQx9}BSvK`cfYmY^I<u?)*mflAb11!@t(O02?atU(xcs7C|Vq7hAKMhn`o8N09>d$1n^IE2GUVh|~u!Z1$bEJkpVUvNGaA&A8&!xEHZDVAY5Do}|kRHFtfP>T>Oti&p;#u|iChk7(%EgG>7O=!k_XhAF5uo+vh6}zw-d$14tF@OU&h(kDxB#t13G)`d{r*Re|yuqi%XK@GeFdg|QKp{SdBK9w$y%RI=dEA9!%%nDxb{0zbTtYh=b1)aBWTmus;~vc8?|HQIu>cFP2th1H8TB&SB`C*IEW>hCpptqeZ566fgB7Sn2o_di6;@*n!l*+%8n70PScfJwV?EdDdalI{v>RwQ(r%>PM7xRhUfO$U@1t)ETG58h*n+KS=QnBRH)-cLY3Fxn=NxP2c-vX;ZS22|{kL(i>ELq*pF8-xozL6(yhClB=t2*A(T9FS5Je2KZvttIVO;EFpPl5LYU@G|deMh|L=Z&`vR?veddlq!xF6l<!2{?;A0EU*=tl%!L=-W^@h~32qevhHIqoYM!#JbI89mPEaYmP0FZ$4r2%?BV))Po`1aW%Ftq=W(Ac`1dErB#ux%DH0C}M~s0a+izINu`9w}{hIZV^NggUk|0V~mR2qKF}m1kxDio5!ihEe82Hfi%W2PAa!J5=dhV<0Nu>7?0plB#=THuZS<vei^&48+)*q`d-?7*pC7J9-vLAEzMP)=Ilyym8Zp5@Krp9!$@KfN03s6a02IW0WXuv?I<3{F+71M@ih$L>v#%J<2atd2|SCFIE7)H#u=Q&2)==D;#+tQ-^M7;;d#7(7jYgJ@Dk+lT*R38KbO6lK>"""),
("8211d64854e371bef07b2acc661c7992fe89e931f5f59ed34ca08356973eba4d",r"""c-n23TWl298G!%UUE8g}Zen9d7O;&CzJM`quy<qc;KdNkVtd&OzS3aU+!7a)_4M8p+S(Y~K@`z8Re7mIqrUX1Nu>0pszm8cjoL_kXw|EfsC|i)2NbmuYSpOUe`a>Q7qt51^MB_*x0y3D$Llgs?~|vbO)6xQG{}3Bwr*KAZj(HRYoNw;L%0TsnY^4kR_~V%@|LC2w9fhCc+Fid%8p@sj4jTN<FyaVD)uRSOzxEV)-68SEOip_>?5nqn4tpGzQu2H3S9?TZ5Y2XkE~AOBeGPGvDdUJcKf#EX1C#f(xB_>z-nKY<WJUvh5#*l=zZC1tM(nwZnReWdt>Y5UXlGHwuAO7;w!L!HY44`<wp9eX+31zM&5@euSM3)=)aO_>-*M!$gGpy<gR;n*YzKn+)PofZ>zd>uTR%iZ4G#Ng|-H(ecr(q_WI^dzij1xEpc~iq*YRKQ=YYcVZCL1rp*5oUxUAc-&){*?d9uTFU<c9em7;;yDikejn6#Bf2&dZ@8NE0|9j<U;<qkXcdhR>YX7^KspfC^AL92)lI!pGlk;yjy1Ulz^{*||{}`{?rM|PNxc>)UKL?xK{+GP|bH2Z+c-)*n+~m&x0ryUOckOdcrL%cpMjdX_XJw_#hnsaa9p2UXq>RXQ`KR2qj^Z^6a1S-#wZqN&JYUDUy=aE|G1JSCG?(;}Xx2F<jo(_}Q_Xs9u6y|#{lr`SQf+pR-}pz?rY@h<vZ5;XQKzKkHE*3Y#t)VGC%fFYP!+X>ehXgXN_<1!Zo{Uz;#J0W=6%rkl`_B6jC#Lp)J8Mv{jyP;yZmPM<t<uh(L*^mg4U>S#m64w_jKj%UujJ{E$%<Y_jzLvvF1X54Bu&1SK(a?wPX327H3c5HCOjX?pmmSvCD5(>@$8N|KA7wvW54|koe>i+`lJ!eX@hNQtD-ooRC$iwjNq_*gfXStEV<+xAppoj+iH)F#D-q-E~LIebW4mnjkeTynV}Swljj3D?G1mXK%n{ud|xc{Hr1T%I)EeSC6|b53Oq<zcEJ&+_G^kj91~!Q0-dCU9)8s+I26t*nT6VE7$jBuFu=vIEC(x>9NDSK{widGvt0vi|w~f?ox?;)#R4i?}P%T-%|g6*e_i?k;`VSzmyT{b?bw0Kt4`(#(bsgsdxRq!U4~^E6e$F5uXH^U8VU3cFIw?Mb8(pTGEq3(D;Ye3no){RAJ_P#BbV{`pc2r_q8hDhg-8iKexR6oPTJ&LVla~9#yY)jQQP;=)QN~qi(+I@0xK}ipEv{J>&0}`8SLoGS83e#~Agkd@qIe?`3m&VEXun$<BClY0LZfz5Lvoa{hxzz{}s5ja&1fw<=%$D!Bf?5sSFeyDmRB?tc-V={?uCYd^v!&AYClDBEZIy%9@mx^11kzNIV78)4Yojia7*uRzX@+Ikv@d8apbT(>4}>$7{y%Xj@lYut9PZlI`_)5b29*fX|1&oSeR`#x*yRay4(gPwiO)^FpmcQ-mY6ZoxZ>j&14Y(3Rw%(v0){idjY-CTh?W&RC2VDigr-nQLSmY#xLyP0>(JGOhyiseVn)%?NMXMZ?<&0PDJe7<EB=l{*r#Pa)Kqvl<D($nnb{1v*%ir+KWxYYJv_Vc}c)!f-Od6x6gD`eDJ?^?gTSMc_x*WcX>Fu&dA-Rm0R`z(B$g}1&)9A>}~3vb~qyrnCm&Z5qu&PSb(I{kL~sPj?hqt0jQ)_CXmL4Orc303eh(f5y@EA?szXdj?`K*C@{6ixtV6d8pvh(iLBkb*Rf!vsvi6imYm%t8j{APbA&z$&aUs-CCy{8|OuAPC!`8*GTe5qKUJAPYD6<~dwJhqFsH=ozLK9Ij$D)Icpb@-*eA`5R=7LDm<feULc>aXYBn!QY+y-O1lZ+BQ;dq-`VDuMyXTYr-|*nuwc;n~9r=n~8T3?;_qsxrK5I<rd1Vlv~ZYxfUGmZ4K0d!`Gk&9QH&lIMPmTJFcC$ow$RzgSdmZgSeBplep8I036PgdY;XKBm1b^N4$@^eZ*a`AGaU3AGe>lo4A{}o4A{H-M9m|1Goc}dnosqGp?RY98QVVpy$h4aO4@{XZYKT>&5kQ|9iQ&y|_N=`tW_YK3pFzgbU$9<c9Ded<Y-Lg>hl-Ynb~QW?zM=53`rT?4K}sVfISc<gW3=R6`BaLL6qmk$!wXz8}|*>&Fe?25<wo0o(vCLL8xO1Q)?Ya5nqRX203&f15pLvoCDg+UyORd|M8J{-SUKMqm`iAPxygLJHC_4ihj5Q!ouPFbf%&gDfn9j=w6080Qdu9U|`#ZjgA8c@DDY2JwUVL41_CMwx4rxkj05l(|NkXO#RX`BCN?HNO)u0;4bnaY#TCQjmsmn1D%`f@zq6S;)W~WML6>>{U5TKZnUVOgzMxL*_q$VQ_dNtDy#JAqx)QZHE&?HPk>YIC6~m81XU6$La4l{T-(qqa33gGvzf_;D-vRgeuVA2#mrQ#32DmNI@FLVFD&$3Z`KOGB5{OSOkY2;*fxGn1KwaUz3y6oy46aK1rNlE(zw6U>*tPkYEl8auVj3gcPJ<9425AreGRoU=}hk2U%DIM^4elDe6y|@*1uEPyv-t1tTyDaY#Z6(xATyn1m^qh8dWJ49r0m7Qum4Sd-IS_tV^m)3`JAd4@J;D9=)!r94a9S>m(AXNk|6@|u33p#mzQ3PxZQ;*f+Cq+tRkVG5>U2J|-vSy%)I*5n**&ryGl_&j^!JaaqG+|CnUAih9+f%pRPMamZ`U!;7Ax=X~Dh%XVp058HkejY!MpJz|b<30_SahGwIDKGH6EReUrGqb>a7MRZh{tE62c~{80Li`eQdx^PaS$CFoXIXcab!X)XcoOQM9vWa9Y=;pTg*YT31!<UoNtl9Z(0)G!&%+$(&w<aum*5(F4VGXTZosO1hMdpB=iv+RMfftj%)DRb?^oa|<*WR?#yYRDwriBX3SWooumU&8xxqSbQ2sw&&BXx""")]
D={}; pp=[]
for h,s in sh:
    d,ps=parse(h,s); D.update(d); pp+=ps
assert len(pp)==1066
start=monotonic(); ts={a:list(islice(templates(D[a]),81)) for a in sorted({i for p in pp for i in p})}
closed=set(); cnt=Counter(); nn=0; first={}; progress={}
jobs=sorted(pp,key=lambda q:(min(len(ts[i]) for i in q),q))
for limit in (10000,85000,500000):
    for idx,(a,b) in enumerate(jobs):
        if monotonic()-start>244: break
        if (a,b) in closed: continue
        for r,z in sorted({(a,b),(b,a)},key=lambda q:(len(ts[q[0]]),q)):
            if len(ts[r])>80: continue
            t0=progress.get((r,z),0)
            for i in range(t0,len(ts[r])):
                if monotonic()-start>244: break
                res,n,w=test(ts[r][i],D[z],limit)
                cnt[res]+=1; nn+=n
                if res:
                    if res==1 and (r,z) not in first:
                        first[r,z]=w
                        if len(first)<=2: print("Local placement, not a chirotope:",r,z,w,flush=True)
                    break
                progress[r,z]=i+1
            else:
                closed.add((a,b)); break
        if (idx+1)%200==0: print("Budget",limit,"prefix",idx+1,"excluded",len(closed),"elapsed",round(monotonic()-start,1),flush=True)
    if monotonic()-start>244 or len(closed)==len(jobs): break
rem=[p for p in pp if p not in closed]
print("All-template UNSAT by shard:",[sum(p in closed for p in pp[j:j+533]) for j in (0,533)],
      "remaining",len(rem),"branches",dict(cnt),"nodes",nn,"seconds",round(monotonic()-start,1))
def shard(D,arr):
    ids=sorted({i for p in arr for i in p}); ix={i:k for k,i in enumerate(ids)}; w=[len(ids)]
    for i in ids:
        G,A=D[i]; g=[x for x in G if x.bit_count()>1]; a=[x for x in A if x.bit_count()>2]
        w.extend([i,len(g),*g,len(a),*a])
    for a,b in arr: w.extend((ix[a],ix[b]))
    raw=struct.pack("<"+"H"*len(w),*w)
    print("RESIDUAL",len(arr),sha256(raw).hexdigest(),base64.b85encode(zlib.compress(raw,9)).decode(),flush=True)
shard(D,rem)
print("Local placement pairs",sorted(first))
tmp.cleanup()
```
