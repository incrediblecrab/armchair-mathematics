```python
from itertools import combinations as C, permutations, product, islice
from collections import defaultdict, Counter
from functools import lru_cache
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import base64,zlib,struct,ctypes as ct,subprocess,shutil
from pysat.solvers import Solver

# Sweep along each exterior blue wire. Its intersections with k parallel
# blue wires have a COMMON order (up to reversal), and occur on k distinct
# open red edges in its gallery. For k=6 an exterior has at most seven open
# edges, since it must itself pass through a red vertex.
def bits(x): return tuple(i for i in range(x.bit_length()) if x>>i&1)
def mask(xs): return sum(1<<i for i in xs)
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

@lru_cache(1024)
def paths(t,cap,unsafe):
    RG,Q,rows=t; n=len(rows); M=sum(q.bit_count()>1 for q,b in Q)
    pos={(i,e):k for i,row in enumerate(rows) for k,e in enumerate(row)}
    pi=[]
    for s in range(1,len(RG)+1):
        above=sum(RG[s:]); lookup=defaultdict(list)
        for u,(q,b) in enumerate(Q): lookup[(above^b)&~q].append((u,q))
        rank=[-1]*n
        def dfs(state,own,cost,edges):
            if state==(1<<n)-1:
                if own or not unsafe: pi.append((s,sum(RG[:s]),own,cost,*rank,len(edges),*edges))
                return
            for u,q in lookup[state]:
                nc=cost+(q.bit_count() if u<M else 0)
                if nc>cap: continue
                for i in bits(q): rank[i]=pos[i,u]
                dfs(state|q,own|(1<<u) if u<M else own,nc,edges if u<M else edges+(u-M,))
        dfs(0,0,0,())
    return tuple(pi)

cpp=r'''
#include <algorithm>
#include <vector>
#include <cstdint>
#include <array>
using U=uint64_t;
inline int pc(U x){return __builtin_popcountll(x);}
inline int ix(U x){return __builtin_ctzll(x);}
struct P{int s,sm,own,cost,r[9],len,edge[9];U edges=0;};
struct Rel{U inc=0,dec=0;bool par=false;};
struct Eng{
 int n,m,K,E,F,H,N,unsafe,full,below[64],red[64],bf[32],deg[9]{},col[9],as[9],seq[9],anchor,ancp,sign,slot;
 std::vector<P> a;std::vector<Rel> rel;std::vector<int> fam,ext;
 std::vector<std::vector<int>> maps;
 std::vector<int> cand[9];long long limit,nodes=0,chains=0,complete=0;int status=0;
 Rel &R(int p,int q){return rel[p*N+q];}
 bool tick(){if(++nodes>limit)status=-1;return !status;}
 bool owners(int j,int used[],U *ds,int done,int covered){
  if(!tick())return false;
  if(j==F)return !unsafe||covered==(1<<n)-1;
  int f=-1,best=65;U av=0;
  for(int h=0;h<F;h++)if(!(done>>h&1)){
   U w=ds[h];
   for(U x=w;x;x&=x-1){int e=ix(x);if(used[red[e]]&bf[h])w^=U(1)<<e;}
   int z=pc(w);if(!z)return false;if(z<best){best=z;f=h;av=w;}
  }
  for(U x=av;x&&!status;x&=x-1){int i=red[ix(x)];used[i]^=bf[f];
   bool good=owners(j+1,used,ds,done|(1<<f),covered|(1<<i));used[i]^=bf[f];if(good)return true;}
  return false;
 }
 void finish(){
  ++complete;
  for(auto &mp:maps){
   if(!tick())return;
   for(int h=0;h<K;h++)as[mp[h]]=seq[h];
   bool ok=true;for(int j:fam)if(a[as[j]].cost+deg[j]>n){ok=false;break;}if(!ok)continue;
   U ds[32];for(int f=0;f<F;f++){
    U e=~U(0);int bm=bf[f];
    for(int i=0;i<m;i++)if(bm>>i&1){e&=a[as[i]].edges;
     for(int j=0;j<i;j++)if(bm>>j&1){auto &v=R(as[j],as[i]);e&=v.inc|v.dec;}}
    if(!e){ok=false;break;}ds[f]=e;
   }
   if(ok){int used[9]{};if(owners(0,used,ds,0,0)){status=1;return;}}
  }
 }
 bool crosses_family(int p){
  // inc = slope(family)>slope(p); p then meets high intercepts FIRST.
  for(int d=0;d<2;d++){
   int h=0;
   for(int k=0;k<a[p].len && h<K;k++){
    auto &v=R(p,seq[d?h:K-1-h]);
    if((d?v.dec:v.inc)>>a[p].edge[k]&1)++h;
   }
   if(h==K)return true;
  }return false;
 }
 void outsiders(int h,int used,int cost){
  if(!tick())return;
  if(h==(int)ext.size()){if(used==full)finish();return;}
  int j=ext[h],remcap=0;for(int l=h;l<(int)ext.size();l++)remcap+=n-deg[ext[l]];
  if(cost>remcap)return;
  for(int p=0;p<N&&!status;p++){auto&b=a[p];
   if(b.cost+deg[j]>n||(b.own&used)||cost-b.cost>remcap-(n-deg[j])||!crosses_family(p))continue;
   bool ok=true;for(int l=0;l<h;l++){
    int i=ext[l],q=as[i];auto&v=R(p,q);
    if(col[i]==col[j]?!(v.par||R(q,p).par):!(v.inc|v.dec)){ok=false;break;}
   }
   if(ok){as[j]=p;outsiders(h+1,used|b.own,cost-b.cost);}
  }
 }
 void chain(int h,int used,int cost){
  if(!tick())return;
  if(h==K){++chains;outsiders(1,used,cost);return;}
  for(int q:cand[h]){
   if(status)return;
   if(a[q].own&used)continue;
   if(h&&!R(seq[h-1],q).par)continue;
   seq[h]=q;chain(h+1,used|a[q].own,cost-a[q].cost);
  }
 }
 void run(const int*x,int uns,long long budget){
  unsafe=uns;limit=budget;n=*x++;m=*x++;K=*x++;E=*x++;F=*x++;H=*x++;N=*x++;
  if(n>9||m>9||E>=31||F>=31||H>64||N>3200){status=-2;return;}full=(1<<E)-1;
  int tot=*x++,ns=*x++;for(int i=0;i<H;i++){red[i]=*x++;below[i]=*x++;}
  for(int f=0;f<F;f++){bf[f]=*x++;for(int i=0;i<m;i++)deg[i]+=(bf[f]>>i)&1;}
  for(int j=0;j<m;j++){col[j]=*x++;if(col[j]==0)fam.push_back(j);else ext.push_back(j);}
  if(ext.empty()){status=-2;return;}
  std::sort(ext.begin(),ext.end(),[&](int i,int j){return deg[i]>deg[j];});anchor=ext[0];
  int nm=*x++;for(int j=0;j<nm;j++){maps.emplace_back(x,x+K);x+=K;}
  for(int j=0;j<N;j++){P p{};p.s=*x++;p.sm=*x++;p.own=*x++;p.cost=*x++;
   for(int i=0;i<n;i++)p.r[i]=*x++;
   p.len=*x++;for(int i=0;i<p.len;i++){p.edge[i]=*x++;p.edges|=U(1)<<p.edge[i];}a.push_back(p);}
  rel.resize(N*N);
  for(int i=0;i<N;i++)for(int j=i;j<N;j++){
   auto &p=a[i],&q=a[j];if(p.own&q.own)continue;
   int gt=0,lt=0;for(int l=0;l<n;l++){gt|=(p.r[l]<q.r[l])<<l;lt|=(p.r[l]>q.r[l])<<l;}
   if(p.s==q.s){R(i,j).par=!((gt&p.sm)|(lt&~p.sm));R(j,i).par=!((lt&p.sm)|(gt&~p.sm));}
   for(U w=p.edges&q.edges;w;w&=w-1){
    int e=ix(w),pat=p.sm^q.sm^below[e];U bit=U(1)<<e;
    if(p.s<=q.s&&!((gt&~pat)|(lt&pat))){R(i,j).inc|=bit;R(j,i).dec|=bit;}
    if(p.s>=q.s&&!((lt&~pat)|(gt&pat))){R(i,j).dec|=bit;R(j,i).inc|=bit;}
   }
  }
  int cap=0;for(int j:fam)cap=std::max(cap,n-deg[j]);
  for(int p=0;p<N&&!status;p++){
   auto &b=a[p];if(b.cost+deg[anchor]>n||b.len<K)continue;as[anchor]=p;
   for(int s=1;s<=ns&&!status;s++)for(int d=0;d<2&&!status;d++){
    if((d==0&&s<b.s)||(d==1&&s>b.s))continue;
    std::vector<int> elig[9];
    for(int q=0;q<N;q++)if(a[q].s==s&&a[q].cost<=cap){
     U w=d?R(p,q).dec:R(p,q).inc;
     for(int j=0;j<b.len;j++)if(w>>b.edge[j]&1)elig[j].push_back(q);
    }
    for(int v=0;v<(1<<b.len)&&!status;v++)if(pc(v)==K){
     int k=0;bool ok=true;for(int j=0;j<b.len;j++)if(v>>j&1){
      if(elig[j].empty()){ok=false;break;}cand[d?k:K-1-k]=elig[j];++k;}
     if(ok)chain(0,b.own,tot-b.cost);
    }
   }
  }
 }
};
extern "C" int run(const int*x,int uns,long long lim,long long*st){
 Eng e;e.run(x,uns,lim);st[0]=e.nodes;st[1]=e.chains;st[2]=e.complete;return e.status;
}
'''
tmp=TemporaryDirectory(); dr=Path(tmp.name)
(dr/"p.cpp").write_text(cpp)
subprocess.run([shutil.which("c++") or "g++","-std=c++14","-O3","-shared","-fPIC",str(dr/"p.cpp"),"-o",str(dr/"p.so")],check=True)
I=ct.c_int; LL=ct.c_longlong
fn=ct.CDLL(str(dr/"p.so")).run
fn.argtypes=[ct.POINTER(I),I,LL,ct.POINTER(LL)]
@lru_cache(None)
def bdata(S):
    G,B=S; pencil=max(G,key=int.bit_count); g=(pencil,)+tuple(x for x in G if x!=pencil)
    fam=bits(pencil); n=sum(x.bit_count() for x in G)
    # Quotient family label permutations only by automorphisms fixing
    # every exterior wire. Two rows with equal blue-incidence data differ
    # by such a relabeling; we also keep the original representative.
    seen=set(); maps=[]
    for q in permutations(fam):
        perm=dict(zip(q,fam))
        key=tuple(sorted(mask(perm.get(i,i) for i in bits(x)) for x in B))
        if key not in seen: maps.append(q); seen.add(key)
    return (len(fam),min(sum(x>>j&1 for x in B) for j in range(n)),
            (*B,*(next(h for h,x in enumerate(g) if x>>j&1) for j in range(n)),
             len(maps),*(i for q in maps for i in q)))
def test(t,S,unsafe=True,budget=1500000):
    rg,Q,rows=t;n=len(rows);m=sum(q.bit_count() for q in S[0]);M=sum(q.bit_count()>1 for q,b in Q)
    K,d,data=bdata(S);pp=paths(t,n-d,unsafe)
    words=[n,m,K,M,len(S[1]),len(Q)-M,len(pp),sum(q.bit_count() for q,b in Q[:M]),len(rg)]
    words.extend(x for q,b in Q[M:] for x in (bits(q)[0],b))
    words.extend(data);words.extend(x for p in pp for x in p)
    st=(LL*3)()
    return fn((I*len(words))(*words),unsafe,budget,st),tuple(st)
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
    assert any(test(t,Z,False)[0]==1 for t in templates(S))
print("Known real control retained, both color orders.",flush=True)
sh=[
("c9305a05b936ef5a351e0a897692508f2730bb346813e690b5f1d40c1952012a",r"""c-m#v%}*Og7{~EvcGs8$0>#)sc-_SYV=%>FFfVq>JDAsyoN}pz)U;BSzo7>xYH1WjL`|g}N!34~Rgb;2ROzXWluK2$J)}|(J><Y4tx(lg{m$$f+eFqU@%-l5*`4w1a9zeCmW1U@iA+S4ToT>-N99N_OH<HVZnkAWmSkUQq)uYeFTcr6bx*C5$D~LeA}^&y(u_%~t2di1Y2$k+NOiVFtsYmY>e?IRMLBvUk4G)3mxwq)dZzkKGGCD-qqeE3%m%3HC$UX(rc$&QWUr!P&|FoW4Mj^&SI*K=#lLpYK8ZP8m0{%l;JSC@C-pQ)%UA03nMosZT$TPvI>7Y@VpXKSnA&-2E7QM8Ba$FL3|8?wxuqVfaErtDT~fc=Pp^>b+9T4+>PU;fK97Tub^2Ae&9A*Lw^{Ei(jtTMjo9jun(MJ?XXJ$Y>C{%YNf%vPMrB<b#?{sD%kT0?t;cP%XA)wY^h|A;Bw^OwPqs-CW|d3H^|)S7%d~dl7I~=^O<R(Zo9v<np7PV+-fr5aosqBEnK9E}>gh}CJ##=SY_9P8bk86o?eVQL*RxyZ3f($jcK$td^&eUPDHPdDzDLC4J!mBPGiys!dYO;k{wu3YU8A&)+tO*~RU^&PCu{P7Tvn&5ZCt-OIuDa~R`j&f)64F9wWnj;GT%c%uCuOj$5bD(cP`eym$P}V`nZcj&zjtqQ?+lhUPccE&!f{1bN=%yRhb?Jwbkj}oW=ior~28cx*y!fQsw&`nGpxf4l7^#Am^VK)#=BkcJD&^(9~W`Kgl^}+>7~(Nry8k%3j|$GfT@8Sy!K{(@B30Ps|#mP4;rq2`c@Wm1^J4Te2wkxIQNByu&HReK&9OeaW0RF_Y<vQ*|d_IswAx)qc;5yhD4Jy;HvCL^c`!-@HC+cBIB!k&<ss`XA{I)#Y*g+$z|?C>MJ+3i|ym2B)Jx){43Jn+3faiu$a&(DOw>pBuZp^S0^H`CZ=c&(za`e|8kj9xe6Mvwwa*?@_9{=U3BHJfCB^=gYTjM!6)<RV}~G7;AEi`#)emM%DBko3r7enNhz?$qo64Ya;5o`u@1${b7_JjvanA|2*&$;Y1Q<AiR6RdnNK3QW(SnEd>iU9E1=?E$UE@1~fu{nh-%VqKKgdt!Tqlw4(!^=t4Jo;319#`jNsQhLFZEMv%cM#*oDXa+t&vrZIy&3b=+@%wZmSUQ1ZU3RY3X8rHFaO>ALXT-Ly44P55yGFO+mx;&f9v$)*HWh|FEk2-yFd90PkT6wIM$FJtGULNb^@%wq4&mQA=teeNF>oK0kcpmHEu?`;V;F(V^;z*zm14v;ILr7y7uVVxmjA9H~jAH^hOkxVtn86#E#T*u}h$U=cTawHn$ulN-wj|G%<i7kRf`bsks6`#>(SSxYA%bQ^5rh6K)`~V<MLRmsi7s@b2XQ3O4}CxV8A2Mv7(oW37(*5l$YBywn8pn9DBv1qF^739U>Pe|MG<RQ#|AdBg>CsC9%&%K"""),
("7136c9c14a33c7945713170607c3aad0bcc30d9b43927f493da0f27338ad5567",r"""c-mc&KTE?<6vfYdNt&jusd-I`iVFU#wvL7@?ckpx2>A#OqTuF-P((z;O<cRWIqT@Gvx}2opo`$(;K@sCtHU9@-+A}s-Fxduv_c616kL4EYG|PXjV;(HBSHgT(lTrtr(<lLtcx><jM#gmuz)wQ3^~T<hJ_G|%u=Y*FUJZ6^jT5EELPCMTx`?t;*vS;fbQV}CF#q2EWBIzLvItCiEDg`5{FL4Z+Po2kwI=w_S?fhMVP@7Qk=B&wCvnK6Fa!ZqhZc3OYy`y>mO4c3kNtiFC5Zmr1Bt#ol$)gyG%UljMwMvV~l0w3KhBE%$bckra6ZcFFhMmST<AUwAlY^Px#II5>8%G7UfV?b_W!>u_8Pw<OW^Jqe4y}+?PvvREP<leP;N~@R{K=!)L}Md0-@F{{g*#UO-QiX);Zw$uwDwcOzs|@bCkrtUU|""")]
D={}
for h,s in sh:
    raw=zlib.decompress(base64.b85decode(s));assert sha256(raw).hexdigest()==h
    words=iter(struct.unpack("<"+"H"*(len(raw)//2),raw))
    for _ in range(next(words)):
        a=next(words);G=[next(words) for _ in range(next(words))];A=[next(words) for _ in range(next(words))]
        G.extend(1<<i for i in bits(511^sum(G)))
        for i,j in C(range(9),2):
            q=(1<<i)|(1<<j)
            if not any(x&q==q for x in G+A): A.append(q)
        D[a]=tuple(sorted(G)),tuple(sorted(A))
pairs=[(13975,41165),(4658,5164),(4658,13302),(5164,15537),(5164,8000),(5164,25523),(5164,5650),(5164,7867),(5164,8259),(5164,11333),(5164,14320),(5164,15435),(5164,27449),(5164,41165),(9039,41165),(5164,13302),(9040,13302),(13302,9034),(13302,9037),(13302,9038),(13302,13302),(5164,13949),(9040,4940),(5164,5582),(5164,5585),(5164,13960),(5164,13966),(5164,13968),(5164,13969),(5164,15453),(5164,5570),(5164,5590),(5164,5595),(5164,13971),(5164,9040),(9040,5155),(9040,5158),(9040,5160),(9040,5161),(9040,9034),(9040,9037),(9040,9038),(9040,9040),(9040,13300),(9040,13301),(9040,41164),(5164,5163),(5164,4661),(5164,5159),(5164,5160),(5164,5162),(5164,5164),(5164,9034),(5164,9037),(5164,9038),(5164,13301),(5164,41164),(9039,13301),(9039,4661)]
start=monotonic()
k=lambda i:max(x.bit_count() for x in D[i][0])
jobs={}
for a,b in pairs:
    jobs[a,b]=[(r,z) for r,z in sorted({(a,b),(b,a)}) if k(z)>=5]
ts={r:list(islice(templates(D[r]),1601)) for qs in jobs.values() for r in ()}
for i in sorted({r for qs in jobs.values() for r,z in qs}):
    ts[i]=list(islice(templates(D[i]),1601))
print("Red template counts; 1601 is truncated:",sorted((i,len(t)) for i,t in ts.items()),flush=True)
closed=set(); ct0=Counter(); totals=[0,0,0]; prog=Counter()
for budget in (80000,1500000,9000000):
    for (a,b),qs in sorted(jobs.items(),key=lambda item:min(len(ts[r]) for r,z in item[1])):
        if monotonic()-start>242: break
        if (a,b) in closed: continue
        for r,z in sorted(qs,key=lambda q:len(ts[q[0]])):
            if len(ts[r])>1600: continue
            for i in range(prog[r,z],len(ts[r])):
                if monotonic()-start>242: break
                res,stats=test(ts[r][i],D[z],budget=budget)
                ct0[res]+=1
                totals=[x+y for x,y in zip(totals,stats)]
                if res: break
                prog[r,z]=i+1
            else:
                closed.add((a,b));break
        if len(closed)%10==1 and (a,b) in closed:
            print("Closed",len(closed),"last",a,b,"elapsed",round(monotonic()-start,1),flush=True)
    if monotonic()-start>242 or len(closed)==len(jobs):break
rem=[p for p in pairs if p not in closed]
print("All-template UNSAT",len(closed),"of",len(pairs),"remaining",rem)
print("Branch outcomes",dict(ct0),"nodes, anchored chains, unlabelled overlays",totals,"seconds",round(monotonic()-start,1))
for i in sorted({i for p in rem for i in p}):
    G,A=D[i];print("Type",i,"nontrivial p-groups",tuple(q for q in G if q.bit_count()>1),
                     "long off-lines",tuple(q for q in A if q.bit_count()>2))
tmp.cleanup()
```
