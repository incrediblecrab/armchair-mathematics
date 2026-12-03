```python
from itertools import combinations as C, permutations, product
from collections import defaultdict, Counter
from functools import lru_cache
from time import monotonic
from tempfile import TemporaryDirectory
from pathlib import Path
from hashlib import sha256
import ctypes as ct, subprocess, shutil, base64, zlib, struct
from pysat.solvers import Solver

# Overlay two complete one-color sweeps. A vertex of either arrangement
# lies on an OPEN edge of the other arrangement. Two selected vertices
# must admit a common directed displacement in both face descriptions.
# Test all edge owners simultaneously by finite-domain arc consistency.
def bits(x): return tuple(i for i in range(x.bit_length()) if x>>i&1)
def mask(it): return sum(1<<int(i) for i in it)

@lru_cache(None)
def templates(S,cut):
    G,A=S; n=sum(g.bit_count() for g in G); M=len(A)
    cg={i:h for h,q in enumerate(G) for i in bits(q)}
    pl={(i,j):h for h,q in enumerate(A) for i in bits(q) for j in bits(q) if i!=j}
    cells=defaultdict(list)
    for i in range(n):
        cells[G[cg[i]].bit_count(),tuple(sorted(q.bit_count() for q in A if q>>i&1))].append(i)
    cells=list(cells.values()); autos=[]
    for pp in product(*(permutations(c) for c in cells)):
        g=list(range(n))
        for c,p in zip(cells,pp):
            for i,j in zip(c,p): g[i]=j
        def image(q): return mask(g[i] for i in bits(q))
        if all(image(q) in G for q in G) and all(image(q) in A for q in A): autos.append(g)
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
    if cut:
        h=max(range(len(G)),key=lambda i:G[i].bit_count())
        f.extend((O[h,k],) for k in range(len(G)) if k!=h)
        autos=[g for g in autos if all(G[h]>>g[i]&1 for i in bits(G[h]))]
    for i in range(n):
        for j in {g[i] for g in autos}-{i}:
            f.append(((-Y[i,j] if cg[i]==cg[j] else O[cg[i],cg[j]]),))
        autos=[g for g in autos if g[i]==i]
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
    keep={abs(v) for dic in (O,Y,side) for v in dic.values()}
    out=[]
    with Solver(name='g4',bootstrap_with=f) as s:
        while s.solve():
            m=set(s.get_model())
            gs=sorted(range(len(G)),key=lambda i:sum(O[j,i] in m for j in range(len(G)) if j!=i))
            slope=tuple(gs.index(cg[i]) for i in range(n))
            # (incident wires, wires strictly below face, order on each wire)
            faces=[(q,mask(i for i in range(n) if not q>>i&1 and side[e,i] not in m),[-1]*n)
                   for e,q in enumerate(A)]
            for i in range(n):
                es=sorted((e for e,q in enumerate(A) if q>>i&1),
                          key=lambda e:sum(T[d,e] in m for d in range(M) if d!=e))
                below=mask(k for k in range(n) if k!=i and
                           (Y[k,i] in m if cg[i]==cg[k] else O[cg[i],cg[k]] in m))
                for k in range(len(es)+1):
                    pos=[-1]*n; pos[i]=2*k
                    faces.append((1<<i,below,pos))
                    if k<len(es):
                        e=es[k]
                        assert below&~A[e]==faces[e][1]
                        faces[e][2][i]=2*k+1; below^=A[e]^(1<<i)
            words=[n,len(G),M,len(faces),*slope]
            for z,p,idx in faces: words.extend((z,p,*idx))
            out.append((ct.c_int*len(words))(*words))
            s.add_clause([-v if v in m else v for v in sorted(keep)])
    return tuple(out)

cpp=r'''
#include <algorithm>
#include <cstdint>
#include <cstring>
using U=uint64_t;
inline int bit(U x){return __builtin_ctzll(x);}
inline int pc(U x){return __builtin_popcountll(x);}
struct Dir{int l[2],h[2];};
struct Chart{
 int n,g,m,F,E,sl[10],z[85],p[85],pos[85][10],own[64],deg[10]{};
 U wire[10]{};
 Dir d[85][85]{};
 void read(const int*v){
  n=*v++;g=*v++;m=*v++;F=*v++;E=F-m;
  for(int i=0;i<n;i++)sl[i]=*v++;
  for(int a=0;a<F;a++){
   z[a]=*v++;p[a]=*v++;for(int i=0;i<n;i++)pos[a][i]=*v++;
   if(a<m){for(int i=0;i<n;i++)deg[i]+=(z[a]>>i)&1;}
   else{int k=own[a-m]=bit(z[a]);wire[k]|=U(1)<<(a-m);}
  }
  for(int a=0;a<F;a++)for(int b=0;b<F;b++){
   Dir &x=d[a][b]; int up=(p[b]&~p[a])|(z[b]&~(z[a]|p[a]));
   int dn=(p[a]&~p[b])|(z[a]&~(z[b]|p[b]));int common=z[a]&z[b];
   for(int k=0;k<2;k++){
    int lo=0,hi=2*g;
    for(int i=0;i<n;i++){
     int q=2*sl[i]+1;
     if(((k?dn:up)>>i)&1)lo=std::max(lo,q+1);
     if(((k?up:dn)>>i)&1)hi=std::min(hi,q-1);
     if(common>>i&1){
      lo=std::max(lo,q);hi=std::min(hi,q);
      if((!k && pos[b][i]<pos[a][i])||(k && pos[b][i]>pos[a][i]))hi=-1;
     }
    }
    x.l[k]=lo;x.h[k]=(pc(common)>1?-1:hi);
   }
  }
 }
};
struct Engine{
 Chart c[2]; int nvar,unsafe,lim,mode,nodes=0,wit[40]{};
 U support[40][40][64],init[40];
 int lb[2][22],ub[2][22];
 long long roots=0;
 int dfs(U *D){
  if(++nodes>lim)return -1;
  bool again=true;
  while(again){
   again=false;
   for(int i=0;i<nvar;i++){
    if(!D[i])return 0;
    for(int j=0;j<nvar;j++)if(i!=j){
     U w=D[i];for(U t=w;t;t&=t-1){int h=bit(t);if(!(support[i][j][h]&D[j]))w^=U(1)<<h;}
     if(!w)return 0;
     if(w!=D[i]){D[i]=w;again=true;}
    }
   }
   if(unsafe)for(int k=0;k<2;k++){
    int off=k?c[0].m:0;
    for(int j=0;j<c[1-k].n;j++){
     int hit=-1;U w=c[1-k].wire[j];
     for(int i=off;i<off+c[k].m;i++)if(D[i]&w){if(hit!=-1){hit=-2;break;}hit=i;}
     if(hit==-1)return 0;
     if(hit>=0&&(D[hit]&~w)){D[hit]&=w;again=true;}
    }
   }
  }
  int j=-1,sz=65;
  for(int i=0;i<nvar;i++){int k=pc(D[i]);if(k>1 && k<sz){sz=k;j=i;}}
  if(j<0){for(int i=0;i<nvar;i++)wit[i]=bit(D[i]);return 1;}
  for(U t=D[j];t;t&=t-1){
   U E[40];std::copy(D,D+nvar,E);E[j]=t&-t;
   int r=dfs(E);if(r)return r;
  }return 0;
 }
 bool possible(const Dir &r,const Dir &b){
  for(int k=0;k<2;k++)if(r.h[k]>=r.l[k] && b.h[k]>=b.l[k]){
   if(!mode)return true;
   if(lb[0][r.l[k]]<=ub[1][b.h[k]] && lb[1][b.l[k]]<=ub[0][r.h[k]])return true;
  }return false;
 }
 int test(){
  ++roots;
  for(int i=0;i<nvar;i++)for(int j=i+1;j<nvar;j++){
   int s=i>=c[0].m,t=j>=c[0].m;
   int a=i-(s?c[0].m:0),b=j-(t?c[0].m:0);
   U *ij=support[i][j],*ji=support[j][i];
   std::fill(ij,ij+c[1-s].E,0);std::fill(ji,ji+c[1-t].E,0);
   for(U xx=init[i];xx;xx&=xx-1){
    int u=bit(xx),f[2];f[s]=a;f[1-s]=c[1-s].m+u;
    for(U yy=init[j];yy;yy&=yy-1){
     int v=bit(yy),g[2];g[t]=b;g[1-t]=c[1-t].m+v;
     if(pc(c[0].z[f[0]]&c[0].z[g[0]])+pc(c[1].z[f[1]]&c[1].z[g[1]])>1)continue;
     if(possible(c[0].d[f[0]][g[0]],c[1].d[f[1]][g[1]])){
      ij[u]|=U(1)<<v;ji[v]|=U(1)<<u;
     }
    }
   }
  }
  U D[40];std::copy(init,init+nvar,D);return dfs(D);
 }
 int merge(int a,int b){
  if(a==c[0].g && b==c[1].g){
   int g=a+b;
   for(int k=0;k<2;k++)for(int j=0;j<=2*c[k].g;j+=2){
    lb[k][j]=j?lb[k][j-1]+1:0;ub[k][j]=j==2*c[k].g?2*g:ub[k][j+1]-1;
   }
   return test();
  }
  int q=2*(a+b)+1;
  if(a<c[0].g){lb[0][2*a+1]=ub[0][2*a+1]=q;int r=merge(a+1,b);if(r)return r;}
  if(a && b<c[1].g){lb[1][2*b+1]=ub[1][2*b+1]=q;int r=merge(a,b+1);if(r)return r;}
  return 0;
 }
 int main(const int*A,const int*B,int uu,int limit,int detail){
  c[0].read(A);c[1].read(B);unsafe=uu;lim=limit;nvar=c[0].m+c[1].m;
  if(nvar>40 || c[0].E>=64 || c[1].E>=64)return -3;
  for(int k=0,o=0;k<2;k++)for(int e=0;e<c[k].m;e++,o++){
   U w=0;
   for(int j=0;j<c[1-k].n;j++)if(pc(c[k].z[e])+c[1-k].deg[j]<=c[k].n)w|=c[1-k].wire[j];
   init[o]=w;
  }
  mode=0;int r=test();if(!detail||r!=1)return r;
  mode=1;return merge(0,0);
 }
};
extern "C" int run(const int*a,const int*b,int u,int l,int d,long long*st,int*w){
 Engine*e=new Engine();int s=e->main(a,b,u,l,d);
 st[0]=e->nodes;st[1]=e->roots;if(s==1)std::copy(e->wit,e->wit+e->nvar,w);delete e;return s;
}
'''
tmp=TemporaryDirectory(); path=Path(tmp.name)
(path/'dir.cpp').write_text(cpp)
subprocess.run([shutil.which("c++") or "g++","-O3","-std=c++14","-shared","-fPIC",str(path/'dir.cpp'),"-o",str(path/'dir.so')],check=True)
fn=ct.CDLL(str(path/'dir.so')).run
I=ct.c_int; LL=ct.c_longlong
fn.argtypes=[ct.POINTER(I),ct.POINTER(I),I,I,I,ct.POINTER(LL),ct.POINTER(I)]
def test(a,b,unsafe=True,budget=15000,detail=True):
    st=(LL*2)(); w=(I*40)()
    assert a[3]<85 and b[3]<85 and a[3]-a[2]<64 and b[3]-b[2]<64
    r=fn(a,b,int(unsafe),budget,int(detail),st,w)
    assert r in (-1,0,1)
    return r,st[0],st[1],tuple(w[:a[2]+b[2]]) if r==1 else None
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
    assert any(test(t,u,False,20000)[0]==1 for t,u in product(templates(S,True),templates(Z,False)))
print("Both rational controls pass the displacement/owner test.",flush=True)
shards=[
("df0a00d97693c1b60ed4d65801759658231bd6fc70c9f56930b389a6af401d14",r"""c-mEyO-~b16o%h3cRKB~2rV;|k1}Y`Dj*9Zq?(isN)!wWWyO+2HvR|~8e<G0L>DG5#rOkiT)Odl=Pz)hdl!v~2^$liJFONMPv-VL?>YC}b8k=Tdg3&ub=_A%6`j?0ZP~tUCV?hcdu<HWYv)p@A&qKPVP8G6xisLrDwiuqwvc<S=-x5Ud9*d^n+>#LJ!G|`M+$QFv$pNfM(e#D4*O28e$4`%)<-MogzCDbJzcgpGfp)s?pl<q3wkGK&+OEq)37e+t%_vNYfCTCcZoEKtm^^4ia7qpd}LuUpxfR5bYJV|l4(RnufLX@Qq6M80OiQWmz}2bGe%0()P^3aY+cKiLtJZ|$*7j#8N}|k9P@0F6%yIdfx5QW3i$e|^s032pzjK7;Ck8$*?o@P0%p*2dcAweduR12uehii*0DQnrztux=Hll(udCX}d)N+Gb;uth?)6Rk(GFSfFq47%J$lD}xBZ>oRFu2t^&wZaVyvQL6*?BIxPFD=KfULEwGwiZJ9^A4qkOK{xVde6X|HcPs>J$cCC+k@zP9P{2~$e#%kz*koylj*teKlh+(7^#6rc<h7*_9os!)RjQm8`%W_SY*CZVAcHA>VdQKLj|2`xs8@x<scdW<(lA7alT`Th$~h6)VB2vng438YYm2Cp#U-3rQ3ff1-e4H8J94h^Q^|8f5PPeMcEFhws@@;6d|2&$061o-&0GCUc%8NQ6%4E+ywQD%4"""),
("7136c9c14a33c7945713170607c3aad0bcc30d9b43927f493da0f27338ad5567",r"""c-mc&KTE?<6vfYdNt&jusd-I`iVFU#wvL7@?ckpx2>A#OqTuF-P((z;O<cRWIqT@Gvx}2opo`$(;K@sCtHU9@-+A}s-Fxduv_c616kL4EYG|PXjV;(HBSHgT(lTrtr(<lLtcx><jM#gmuz)wQ3^~T<hJ_G|%u=Y*FUJZ6^jT5EELPCMTx`?t;*vS;fbQV}CF#q2EWBIzLvItCiEDg`5{FL4Z+Po2kwI=w_S?fhMVP@7Qk=B&wCvnK6Fa!ZqhZc3OYy`y>mO4c3kNtiFC5Zmr1Bt#ol$)gyG%UljMwMvV~l0w3KhBE%$bckra6ZcFFhMmST<AUwAlY^Px#II5>8%G7UfV?b_W!>u_8Pw<OW^Jqe4y}+?PvvREP<leP;N~@R{K=!)L}Md0-@F{{g*#UO-QiX);Zw$uwDwcOzs|@bCkrtUU|""")]
D={}
for h,s in shards:
    raw=zlib.decompress(base64.b85decode(s)); assert sha256(raw).hexdigest()==h
    words=iter(struct.unpack("<"+"H"*(len(raw)//2),raw))
    for _ in range(next(words)):
        a=next(words); G=[next(words) for _ in range(next(words))]; A=[next(words) for _ in range(next(words))]
        G.extend(1<<i for i in bits(511^sum(G)))
        for i,j in C(range(9),2):
            q=(1<<i)|(1<<j)
            if not any(x&q==q for x in G+A): A.append(q)
        D[a]=tuple(sorted(G)),tuple(sorted(A))
pairs=[(7867,15362),(14320,15362),(15360,5639),(4940,15362),(7643,15362),(7867,15357),(14320,15357),(11306,11296),(11306,13335),(15360,13973),(4940,11296),(4940,11301),(4940,13335),(11306,4935),(11306,13973),(13962,11296),(13962,11301),(13342,13341),(15213,13341),(4940,4935),(4940,13973),(4940,15209),(13962,4935),(13342,13973),(13975,41165),(15213,13973),(11306,13966),(13975,13341),(4940,13966),(13962,13966),(13975,13973),(15459,5163),(5597,5163),(5597,5159),(5597,5162)]
start=monotonic(); jobs=[]
for a,b in pairs:
    r,z=min(((a,b),(b,a)),key=lambda q:len(templates(D[q[0]],True))*len(templates(D[q[1]],False)))
    T,U=templates(D[r],True),templates(D[z],False)
    jobs.append((len(T)*len(U),a,b,r,z,T,U))
closed=[]; unknown=[]; tally=Counter(); nodes=roots=0
for size,a,b,r,z,T,U in sorted(jobs):
    if monotonic()-start>244: unknown.append((a,b)); continue
    for t,u in product(T,U):
        if monotonic()-start>244: break
        res,n,h,w=test(t,u,budget=6000)
        tally[res]+=1; nodes+=n; roots+=h
        if res:
            if res==1 and tally[1]<=2: print("Edge-placement survivor",r,z,w,flush=True)
            break
    else:
        closed.append((a,b))
        print("All edge/slope branches UNSAT:",a,b,"template pairs",size,"elapsed",round(monotonic()-start,1),flush=True)
        continue
    unknown.append((a,b))
print("Exhausted",len(closed),closed)
print("Outstanding",len(unknown),unknown)
print("Template outcomes (-1=cutoff, 0=impossible, 1=local placement)",dict(tally),"roots",roots,"nodes",nodes,"seconds",round(monotonic()-start,1))
tmp.cleanup()
```
