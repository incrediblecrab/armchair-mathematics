```python
from itertools import combinations as C, permutations, product, islice
from collections import Counter, defaultdict
from functools import lru_cache
from time import monotonic
from tempfile import TemporaryDirectory
from pathlib import Path
from hashlib import sha256
import ctypes as ct, struct, base64, zlib, subprocess, shutil
from pysat.solvers import Solver

# Exact-cover columns are the RED vertices as well as the BLUE wires.
# A choice selects an entire blue path, not just its individual owners.
def pts(x): return tuple(i for i in range(x.bit_length()) if x>>i&1)
def mask(it): return sum(1<<int(i) for i in it)

@lru_cache(None)
def aut(G,A):
    cells=defaultdict(list)
    for i in range(sum(g.bit_count() for g in G)):
        cells[next(g.bit_count() for g in G if g>>i&1),
              tuple(sorted(a.bit_count() for a in A if a>>i&1))].append(i)
    cells=list(cells.values()); ans=[]
    for pp in product(*(permutations(c) for c in cells)):
        g=list(range(sum(map(len,cells))))
        for c,q in zip(cells,pp):
            for i,j in zip(c,q): g[i]=j
        def image(x): return mask(g[i] for i in pts(x))
        if all(image(x) in G for x in G) and all(image(x) in A for x in A):
            ans.append(tuple(g))
    return ans

def templates(S):
    G,A=S; n=sum(g.bit_count() for g in G); M=len(A)
    cg={i:h for h,q in enumerate(G) for i in pts(q)}
    pl={(i,j):h for h,q in enumerate(A) for i in pts(q) for j in pts(q) if i!=j}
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
        pp=pts(q)
        for (i,j),v in order(len(pp)).items(): Y[pp[i],pp[j]]=v
    h=max(range(len(G)),key=lambda i:G[i].bit_count())
    f.extend((O[h,k],) for k in range(len(G)) if k!=h)
    autos=[g for g in aut(G,A) if all(G[h]>>g[i]&1 for i in pts(G[h]))]
    for i in range(n):
        for j in {g[i] for g in autos}-{i}:
            f.append(((-Y[i,j] if cg[i]==cg[j] else O[cg[i],cg[j]]),))
        autos=[g for g in autos if g[i]==i]
    side={}
    for e,q in enumerate(A):
        for k in range(n):
            if q>>k&1: continue
            v=side[e,k]=var()
            for i in pts(q):
                if cg[i]==cg[k]:
                    z=Y[i,k]; f.extend(((-v,z),(v,-z)))
                else:
                    z=O[cg[i],cg[k]]; w=T[pl[i,k],e]
                    f.extend(((-z,-v,w),(-z,v,-w),(z,-v,-w),(z,v,w)))
    keep={abs(v) for dic in (O,Y,side) for v in dic.values()}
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
                row.append(len(Q)); Q.append((1<<i,below)); Z.append(row)
            yield tuple(G[h] for h in gs),Q,Z
            s.add_clause([-v if v in m else v for v in sorted(keep)])

cpp=r'''
#include <algorithm>
#include <vector>
#include <cstdint>
using U=uint64_t;
using V=std::vector<U>;
inline int ix(U a){return __builtin_ctzll(a);}
inline int ct(U a){return __builtin_popcountll(a);}
struct Path {int s,sm,own,cost,r[9],edge[9];U edges;};
struct State{V d[9];U fs[32];int used,assign[9];};
struct Solver{
 int n,m,E,F,H,P,W,all,ng,blue[32],deg[9]{},rd[9]{},owner[64],below[64],par[9][9]{},sym[9][9]{},ij[9][9],unsafe;
 U red[9]{};
 std::vector<Path> paths;
 std::vector<V> compat,ec,ep;
 long long nodes=0,limit;
 int chosen[9],edgewit[32];
 V& table(int p,int i){return compat[p*(n+1)+i];}
 int dfs(State &s){
  if(++nodes>limit)return -1;
  int pick=-1,small=1<<29,col=-1;
  bool dirty=true;
  while(dirty){
   dirty=false;
   for(int f=0;f<F;f++){
    U v=s.fs[f];if(!v)return 0;
    for(int j=0;j<m;j++)if(blue[f]>>j&1 && s.assign[j]<0){
      U w=v;
      for(U h=v;h;h&=h-1){
       int e=ix(h);bool ok=false;
       for(int k=0;k<W&&!ok;k++)ok=bool(s.d[j][k]&ep[e][k]);
       if(!ok)w&=~(U(1)<<e);
      }
      v=w;if(!v)return 0;
    }
    if(v!=s.fs[f]){s.fs[f]=v;dirty=true;}
   }
   for(int i=0;i<n;i++){
    int only=-1,cost=0,blocked=0;
    for(int f=0;f<F;f++)if(s.fs[f]&red[i]){
      only=(only==-1?f:-2);
      if(!(s.fs[f]&~red[i])){
       if(blocked&blue[f])return 0;
       blocked|=blue[f];cost+=ct(blue[f]);
      }
    }
    if(cost+rd[i]>m || (unsafe&&only==-1))return 0;
    if(unsafe&&only>=0&&(s.fs[only]&~red[i])){s.fs[only]&=red[i];dirty=true;}
    for(int f=0;f<F;f++)if((s.fs[f]&red[i])&&(s.fs[f]&~red[i])&&
        ((blue[f]&blocked)||ct(blue[f])+cost+rd[i]>m)){
      s.fs[f]&=~red[i];dirty=true;
    }
   }
   for(int f=0;f<F;f++)if(ct(s.fs[f])<=8){
    for(int j=0;j<m;j++)if(blue[f]>>j&1 && s.assign[j]<0){
     for(int k=0;k<W;k++){
      U ok=0;for(U h=s.fs[f];h;h&=h-1)ok|=ep[ix(h)][k];
      U w=s.d[j][k]&ok;
      if(w!=s.d[j][k]){s.d[j][k]=w;dirty=true;}
     }
    }
   }
  }
  for(int j=0;j<m;j++)if(s.assign[j]<0){
   int sz=0;for(U a:s.d[j])sz+=ct(a);if(!sz)return 0;
   if(sz<small){small=sz;pick=j;}
  }
  for(int e=0;e<E;e++)if(!(s.used>>e&1)){
   int sz=0;
   for(int j=0;j<m&&sz<small;j++)if(s.assign[j]<0)
    for(int k=0;k<W;k++)sz+=ct(s.d[j][k]&ec[e][k]);
   if(!sz)return 0;
   if(sz<small){small=sz;col=e;}
  }
  if(pick<0){
   int f0=-1,bs=65;for(int f=0;f<F;f++)if(ct(s.fs[f])>1&&ct(s.fs[f])<bs){bs=ct(s.fs[f]);f0=f;}
   if(f0<0){
    std::copy(s.assign,s.assign+m,chosen);for(int f=0;f<F;f++)edgewit[f]=ix(s.fs[f]);return 1;
   }
   for(U h=s.fs[f0];h;h&=h-1){State z=s;z.fs[f0]=h&-h;int res=dfs(z);if(res)return res;}return 0;
  }
  for(int j=0;j<m;j++)if(s.assign[j]<0 && (col>=0||pick==j)){
   for(int k=0;k<W;k++)for(U h=s.d[j][k]&(col<0?~U(0):ec[col][k]);h;h&=h-1){
    int p=64*k+ix(h);auto &a=paths[p];State z=s;z.used|=a.own;z.assign[j]=p;
    bool ok=true;
    for(int f=0;f<F;f++)if(blue[f]>>j&1){z.fs[f]&=a.edges;if(!z.fs[f]){ok=false;break;}}
    if(!ok)continue;
    for(int i=0;i<m&&ok;i++)if(i!=j){
     int f=ij[i][j];
     if(z.assign[i]>=0){
      if(f>=0){
       int q=z.assign[i];U avail=0;
       for(U hh=z.fs[f];hh;hh&=hh-1){int e=ix(hh);if(table(p,owner[e])[q/64]>>(q%64)&1)avail|=U(1)<<e;}
       z.fs[f]=avail;if(!avail)ok=false;
      }
     }else{
      U nz=0;
      for(int l=0;l<W;l++){
       U poss=0;
       if(f<0)poss=table(p,n)[l];
       else for(U hh=z.fs[f];hh;hh&=hh-1)poss|=table(p,owner[ix(hh)])[l];
       if(sym[j][i])poss&=l<k?0:l>k?~U(0):((~U(0)<<(p%64)) & ~(U(1)<<(p%64)));
       if(sym[i][j])poss&=l>k?0:l<k?~U(0):((U(1)<<(p%64))-1);
       nz|=(z.d[i][l]&=poss);
      }
      if(!nz)ok=false;
     }
    }
    if(ok){int r=dfs(z);if(r)return r;}
   }
  }return 0;
 }
 int run(const int*x,int u,long long lim){
  unsafe=u;limit=lim;n=*x++;m=*x++;E=*x++;F=*x++;H=*x++;P=*x++;W=(P+63)/64;all=(1<<n)-1;
  for(int e=0;e<H;e++){owner[e]=*x++;below[e]=*x++;red[owner[e]]|=U(1)<<e;}
  for(int i=0;i<n;i++)rd[i]=*x++;
  for(int i=0;i<m;i++)for(int j=0;j<m;j++)ij[i][j]=-1;
  for(int f=0;f<F;f++){blue[f]=*x++;for(int i=0;i<m;i++)if(blue[f]>>i&1){
    deg[i]++;for(int j=0;j<m;j++)if(blue[f]>>j&1)ij[i][j]=f;}}
  for(int i=0;i<m;i++)for(int j=0;j<m;j++)sym[i][j]=*x++;
  compat.assign(P*(n+1),V(W));ec.assign(E,V(W));ep.assign(H,V(W));State s{};
  for(int i=0;i<m;i++){s.assign[i]=-1;s.d[i]=V(W);}
  for(int f=0;f<F;f++){s.fs[f]=0;for(int i=0;i<n;i++)if(rd[i]+ct(blue[f])<=m)s.fs[f]|=red[i];}
  for(int p=0;p<P;p++){
   Path a{};a.s=*x++;a.sm=*x++;a.own=*x++;a.cost=*x++;
   for(int i=0;i<n;i++){a.r[i]=*x++;a.edge[i]=*x++;if(a.edge[i]>=0){
    a.edges|=U(1)<<a.edge[i];ep[a.edge[i]][p/64]|=U(1)<<(p%64);}}
   for(int e=0;e<E;e++)if(a.own>>e&1)ec[e][p/64]|=U(1)<<(p%64);
   for(int j=0;j<m;j++)if(a.cost+deg[j]<=n)s.d[j][p/64]|=U(1)<<(p%64);
   paths.push_back(a);
  }
  for(int p=0;p<P;p++)for(int q=p;q<P;q++){
   auto&a=paths[p];auto&b=paths[q];if(a.own&b.own)continue;
   int gt=0,lt=0;for(int i=0;i<n;i++){gt|=(a.r[i]<b.r[i])<<i;lt|=(a.r[i]>b.r[i])<<i;}
   auto allow=[&](int i){table(p,i)[q/64]|=U(1)<<(q%64);table(q,i)[p/64]|=U(1)<<(p%64);};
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
def test(t,Z,limit,unsafe=True):
    RG,Q,rows=t; G,B=Z; n=len(rows); m=sum(g.bit_count() for g in G)
    M=sum(q.bit_count()>1 for q,b in Q); H=len(Q)-M
    assert H<=64 and n<=9 and m<=9 and M<31 and len(B)<32
    dg=[sum(q>>j&1 for q in B) for j in range(m)]
    cap=n-min(dg)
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
                for i in pts(q): rank[2*i:2*i+2]=pos[i,u],u-M if u>=M else -1
                dfs(state|q,own|(1<<u) if u<M else own,nc)
        dfs(0,0,0)
    sy=[[0]*m for j in range(m)]
    # In the all-unsafe problem each path owns a red vertex; two blue
    # paths are therefore distinct. Only then use strict path-index symmetry.
    if unsafe:
        a=aut(G,B)
        for i in range(m):
            for j in {g[i] for g in a}-{i}: sy[i][j]=1
            a=[g for g in a if g[i]==i]
    words=[n,m,M,len(B),H,len(pi)]
    for q,b in Q[M:]: words.extend((pts(q)[0],b))
    words.extend((len(row)-1)//2 for row in rows)
    words.extend(B); words.extend(x for row in sy for x in row); words.extend(x for row in pi for x in row)
    nn=LL(); w=(I*42)()
    res=fn((I*len(words))(*words),unsafe,limit,ct.byref(nn),w)
    return res,nn.value,len(pi),tuple(w[:m+len(B)]) if res==1 else None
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
print("Known real control retained in both color orders.",flush=True)
sh=[
("c9305a05b936ef5a351e0a897692508f2730bb346813e690b5f1d40c1952012a",r"""c-m#v%}*Og7{~EvcGs8$0>#)sc-_SYV=%>FFfVq>JDAsyoN}pz)U;BSzo7>xYH1WjL`|g}N!34~Rgb;2ROzXWluK2$J)}|(J><Y4tx(lg{m$$f+eFqU@%-l5*`4w1a9zeCmW1U@iA+S4ToT>-N99N_OH<HVZnkAWmSkUQq)uYeFTcr6bx*C5$D~LeA}^&y(u_%~t2di1Y2$k+NOiVFtsYmY>e?IRMLBvUk4G)3mxwq)dZzkKGGCD-qqeE3%m%3HC$UX(rc$&QWUr!P&|FoW4Mj^&SI*K=#lLpYK8ZP8m0{%l;JSC@C-pQ)%UA03nMosZT$TPvI>7Y@VpXKSnA&-2E7QM8Ba$FL3|8?wxuqVfaErtDT~fc=Pp^>b+9T4+>PU;fK97Tub^2Ae&9A*Lw^{Ei(jtTMjo9jun(MJ?XXJ$Y>C{%YNf%vPMrB<b#?{sD%kT0?t;cP%XA)wY^h|A;Bw^OwPqs-CW|d3H^|)S7%d~dl7I~=^O<R(Zo9v<np7PV+-fr5aosqBEnK9E}>gh}CJ##=SY_9P8bk86o?eVQL*RxyZ3f($jcK$td^&eUPDHPdDzDLC4J!mBPGiys!dYO;k{wu3YU8A&)+tO*~RU^&PCu{P7Tvn&5ZCt-OIuDa~R`j&f)64F9wWnj;GT%c%uCuOj$5bD(cP`eym$P}V`nZcj&zjtqQ?+lhUPccE&!f{1bN=%yRhb?Jwbkj}oW=ior~28cx*y!fQsw&`nGpxf4l7^#Am^VK)#=BkcJD&^(9~W`Kgl^}+>7~(Nry8k%3j|$GfT@8Sy!K{(@B30Ps|#mP4;rq2`c@Wm1^J4Te2wkxIQNByu&HReK&9OeaW0RF_Y<vQ*|d_IswAx)qc;5yhD4Jy;HvCL^c`!-@HC+cBIB!k&<ss`XA{I)#Y*g+$z|?C>MJ+3i|ym2B)Jx){43Jn+3faiu$a&(DOw>pBuZp^S0^H`CZ=c&(za`e|8kj9xe6Mvwwa*?@_9{=U3BHJfCB^=gYTjM!6)<RV}~G7;AEi`#)emM%DBko3r7enNhz?$qo64Ya;5o`u@1${b7_JjvanA|2*&$;Y1Q<AiR6RdnNK3QW(SnEd>iU9E1=?E$UE@1~fu{nh-%VqKKgdt!Tqlw4(!^=t4Jo;319#`jNsQhLFZEMv%cM#*oDXa+t&vrZIy&3b=+@%wZmSUQ1ZU3RY3X8rHFaO>ALXT-Ly44P55yGFO+mx;&f9v$)*HWh|FEk2-yFd90PkT6wIM$FJtGULNb^@%wq4&mQA=teeNF>oK0kcpmHEu?`;V;F(V^;z*zm14v;ILr7y7uVVxmjA9H~jAH^hOkxVtn86#E#T*u}h$U=cTawHn$ulN-wj|G%<i7kRf`bsks6`#>(SSxYA%bQ^5rh6K)`~V<MLRmsi7s@b2XQ3O4}CxV8A2Mv7(oW37(*5l$YBywn8pn9DBv1qF^739U>Pe|MG<RQ#|AdBg>CsC9%&%K"""),
("df0a00d97693c1b60ed4d65801759658231bd6fc70c9f56930b389a6af401d14",r"""c-mEyO-~b16o%h3cRKB~2rV;|k1}Y`Dj*9Zq?(isN)!wWWyO+2HvR|~8e<G0L>DG5#rOkiT)Odl=Pz)hdl!v~2^$liJFONMPv-VL?>YC}b8k=Tdg3&ub=_A%6`j?0ZP~tUCV?hcdu<HWYv)p@A&qKPVP8G6xisLrDwiuqwvc<S=-x5Ud9*d^n+>#LJ!G|`M+$QFv$pNfM(e#D4*O28e$4`%)<-MogzCDbJzcgpGfp)s?pl<q3wkGK&+OEq)37e+t%_vNYfCTCcZoEKtm^^4ia7qpd}LuUpxfR5bYJV|l4(RnufLX@Qq6M80OiQWmz}2bGe%0()P^3aY+cKiLtJZ|$*7j#8N}|k9P@0F6%yIdfx5QW3i$e|^s032pzjK7;Ck8$*?o@P0%p*2dcAweduR12uehii*0DQnrztux=Hll(udCX}d)N+Gb;uth?)6Rk(GFSfFq47%J$lD}xBZ>oRFu2t^&wZaVyvQL6*?BIxPFD=KfULEwGwiZJ9^A4qkOK{xVde6X|HcPs>J$cCC+k@zP9P{2~$e#%kz*koylj*teKlh+(7^#6rc<h7*_9os!)RjQm8`%W_SY*CZVAcHA>VdQKLj|2`xs8@x<scdW<(lA7alT`Th$~h6)VB2vng438YYm2Cp#U-3rQ3ff1-e4H8J94h^Q^|8f5PPeMcEFhws@@;6d|2&$061o-&0GCUc%8NQ6%4E+ywQD%4"""),
("7136c9c14a33c7945713170607c3aad0bcc30d9b43927f493da0f27338ad5567",r"""c-mc&KTE?<6vfYdNt&jusd-I`iVFU#wvL7@?ckpx2>A#OqTuF-P((z;O<cRWIqT@Gvx}2opo`$(;K@sCtHU9@-+A}s-Fxduv_c616kL4EYG|PXjV;(HBSHgT(lTrtr(<lLtcx><jM#gmuz)wQ3^~T<hJ_G|%u=Y*FUJZ6^jT5EELPCMTx`?t;*vS;fbQV}CF#q2EWBIzLvItCiEDg`5{FL4Z+Po2kwI=w_S?fhMVP@7Qk=B&wCvnK6Fa!ZqhZc3OYy`y>mO4c3kNtiFC5Zmr1Bt#ol$)gyG%UljMwMvV~l0w3KhBE%$bckra6ZcFFhMmST<AUwAlY^Px#II5>8%G7UfV?b_W!>u_8Pw<OW^Jqe4y}+?PvvREP<leP;N~@R{K=!)L}Md0-@F{{g*#UO-QiX);Zw$uwDwcOzs|@bCkrtUU|""")]
D={}; pairs=[]
rest={(14320,15362),(15360,5639),(11306,11296),(11306,13335),(4940,11296),(11306,13973),(13962,11296),(13962,11301),(13342,13341),(4940,4935),(4940,13973),(4940,15209),(13962,4935),(13342,13973),(13975,41165),(15213,13973),(11306,13966),(13975,13341),(4940,13966),(13962,13966),(13975,13973),(15459,5163),(5597,5163),(5597,5159),(5597,5162)}
for k,(h,s) in enumerate(sh):
    raw=zlib.decompress(base64.b85decode(s)); assert sha256(raw).hexdigest()==h
    words=iter(struct.unpack("<"+"H"*(len(raw)//2),raw)); ids=[]
    for _ in range(next(words)):
        a=next(words); ids.append(a)
        G=[next(words) for _ in range(next(words))]; A=[next(words) for _ in range(next(words))]
        G.extend(1<<i for i in pts(511^sum(G)))
        for i,j in C(range(9),2):
            q=(1<<i)|(1<<j)
            if not any(x&q==q for x in G+A): A.append(q)
        D[a]=tuple(sorted(G)),tuple(sorted(A))
    pairs.extend((ids[a],ids[b]) for a,b in zip(words,words) if k==0 or (ids[a],ids[b]) in rest)
assert len(pairs)==223
start=monotonic()
ts={i:list(islice(templates(D[i]),65)) for p in pairs for i in p if False}
for i in sorted({i for p in pairs for i in p}):
    ts[i]=list(islice(templates(D[i]),65))
jobs=sorted(pairs,key=lambda q:(q not in rest,min(len(ts[i]) for i in q),q))
closed=[]; remaining=[]; cnt=Counter(); nodes=0; peak=0
for a,b in jobs:
    if monotonic()-start>247: remaining.append((a,b)); continue
    for r,z in sorted(((a,b),(b,a)),key=lambda p:len(ts[p[0]])):
        if len(ts[r])>64: continue
        for t in ts[r]:
            if monotonic()-start>247: break
            ans,n,k,w=test(t,D[z],25000)
            cnt[ans]+=1; nodes+=n; peak=max(peak,k)
            if ans!=0: break
        else:
            closed.append((a,b)); break
    if (a,b) not in closed: remaining.append((a,b))
    if (len(closed)+len(remaining))%25==0:
        print("Prefix",len(closed)+len(remaining),"closed",len(closed),dict(cnt),"seconds",round(monotonic()-start,1),flush=True)
print("Closed among 25 from pencils 4,5:",[p for p in closed if p in rest])
print("Six-pencil exclusions",sum(p not in rest for p in closed),"outstanding IDs",[p for p in remaining if p not in rest])
print("Total all-template UNSAT",len(closed),"digest",sha256(repr(sorted(closed)).encode()).hexdigest(),
      "branches (-1 budget, 0 exhausted, 1 local survivor)",dict(cnt),"nodes",nodes,"max paths",peak,"seconds",round(monotonic()-start,1))
tmp.cleanup()
```
