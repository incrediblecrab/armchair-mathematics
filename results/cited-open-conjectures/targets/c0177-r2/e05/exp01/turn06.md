```python
import base64, zlib, struct, itertools as it, math, tempfile, subprocess
from collections import Counter
from functools import cache
from pathlib import Path
import networkx as nx
from pysat.solvers import Glucose3

gen85 = r"""c-oa$ZExE)5dNND!K9cWR<c*MUIv7whhQtRkHhxSa|2moY|0j;=*6?^_`mNtQj+Z~EifQasMGOy_uO;G%hfw=;!Tq%Hi<UNywvq7n_is>%QD)Z3*xA%R9Rn$syfm6Ysp40&P7>NoWEA;!o*g^bzV-dno64`Gf}3hB8nA*9nlK!rS)afm`X2=N`mlq+I{;hi%6FfZR!BO5aY>;*z0sz#t)^co6@ky$3>$zwKk7MUc`B0YA@sBXm@P#@9&7~uTJ@0qMo!-?DPGvzk52!ID5*=)85B-@3e$wpoLwt!GL+5matE+oChHnv>Hfy4nuxb)nyac?13Gw7`bBP2f^-HbU2DDw#{|Io;JGh=u<;6vMoPEvu6H9hRtNM713<lt{eEr9G;WUQ>K!osyrU&rm7FUSPAQ~HHVX$i4l$Oa~IGyAj_QTC$E{14&QP$QdzM<N*)(cy!M)4%SDTiq65iNRcv&9=_38vN#py%x^K6&t6jU=(yBGJBU3$$YF9)iIZug;q8IFCCi)cYUt~1X^Ul;Brhr|G>u-MnSH~YB$;Y2=r-^X5Y6GYFp@TyM4n2W_&;TTXMX9?0%RG1S>7E=`LF!-hon2WCT5+2NvY+PKxJ?$66reaY%|+@~DHq8si*|@3<#U<Q2COb3_%$-QK@b)K_Apoqw#f4hi<-J!t)i`xPtm4Q#GHi!QpaEuEkGf}&k!%2pXew<h^=$UQ{~;W*m}0+FyGT6g;F|Mixeo3{FIhj#<O%TNOlR@+Cm1_!~kGmpP;teecE0`Wj!0uCERM+MvB~uQL@VsQF&1F`AbV}yPZynYaByIBIcZBceI7awJ)=48xg7D@OmOcVhSp@QBK_X`7GDNP&`kycpeUUJbU)zdKk_T(DVFs&I%cSeGCkPezTSDBR@{{#~<0B02yCdY1=`js0eaqa#sp0R+|me6|2^|C{!}C+X(VFSlg33;#-3tjQzz?Yblo_<B+>&1@frP7S9Txy@|Qm&I;lmI*dh=Nc*h>S=7^jfTlfjUg7D$COd6v;l(vE>gA=H5SRFYp0W~Plq`fL8<?pC6af@ZMy`;E_lzm9khw2|K_#WL@Evc+2iUO165hVYArScVC!M3yzb8-q0x#_WC)_M#mas_eHwXz{Sy-mwVBn>b4=*pBWMUUE%X#WByC;I58G?~%>W4yuF*RX~ec%kK_WZ^ELyc$4SS)?Zs&xK^#Da2OBj=&@9zV94y}p*0L0ikNe)-+fTP}G3^njqH0m$|Tn5Ju;8@AY^jKMq;tKlZvtCCgvtEvKUEzk0@Sm`PoB9~FABgC*!h(?`}l!%D?xV?3$BTj>^KBsJ1=1ozFtJmxSBQ2h%{=0Le5odPb$<p%YpOxMyj~IfBiVA5DO1B*y4IfF_OS$8VQblWlO{1czR_<~^O7>rNoQs{@yKLL0MGcY`fxVJw3q|cg&v`t9sN-=*4D>dXjO}jcy<<?^xjiW9HI;NRsuZ%3h_*VppfnxbAdy9F2an2S9K@@reE%NHEpPAYIxi%Bnufnbb*?@7HVfzcF1!`}Rg8gWazCB2WZ{KBbMe5|W3e8Oj2yor?bw2hPjs8f@TV`HjR;r70&NpjM&p-9-^s~tFWE5@30H*i<wwgIU~Hyi*F|jDYo!V~8_c~2wnA3yAm^>%gEZE>>CHQSuK36nt~mD1#M+7ONO|}Xtbbt316DzF6!w#%EW458vh}*)Z0b~-I2-8YeWOqJ4Z|?Bl1pcHhRI<r72WUdy$mXPM{T(gV>NQq2Td5kzJG-p7psvSG<LzB3xWV~Ip2<5+x<^y<36-8h1P$ze%$pTww^jiJ4Xx-L=MK?xpwI3*Smg=!N>pfCQ9RPB7>CbVR|h;@h&J|!%TV^*zwqQa5I(R2mU&^+djD4{}o()iSk9P|0{~uzV|n8*`Kh(m#~Mb4C*%`>^lDj1*hbPAlhIRV}XBT(B)KuCB>4L3pXFU0%GnWv``Qbmh=oGNMPF*^{9A69cMB=%@g)8%(JxfG-c!5>as?@2j)33PSb5Wy}QP_>Uw3yuVuzFc_!#boog?fPPYThSiO4=19X5BsD(rnBRgo~B5i!6?)gHr^_!DTry}hTS_IGh<;7{7B)rA61>t;C!3l^r{#7_rw6>n#P}~Ns8<xFY4t;4g+m1nBiV{&hc{e{KHv#(ACF$H1)v2%_nwuc9<M>JRm1HNI{H?sv_cJRvsfA7yO<j36H@v%Ho?0#Zr>e>_fLCl0RjQ(M95b;UBcWN88n``@Ws(qxk3dn^_7&pO+usI}1+F1GCj)D#Wq3#Gp6Bgtb@ea!D+Ki"""
old85 = r"""c-oy*J8r`;3?<_qGBmzTkxdtB;oiVKL4B1@8RM*-a*3>gw;)4mmDI<fWod8)5Tc)6UPy`*mIct#Ety8R4G0g~?_?71uLz2EH6m!@Fs20u!T9=2aEEYs2Y3+e-Z_fE72)d3`fTRBwuZI+9B^SN+}PQk^Ex&pQ|5;5g1qS<DTnvJ&!jjKpX`)WSxLG-@+*di81IOi!wbNLaywBCzPUD}&e1Tgwq&0OuWz&y9!6to!_hd`sgJFQMBu%|TM^MDlW8i^<s6YAT>T_u9N+ln4EH;P{q9LSxu1l%`j|(`N&AIWd2E&!I+Dfkez1L{eP1=UhcGV;>}w+~T;jbJT`X_O*Cx+=JIS`2S}%nMh8a$uolV9MgTy%*KMcGU!;s~%A&C8Jh)W-f?SExvN!67c{He8CfE4a0U-l6exunl-YKY&I83y?t8JTjejBkXQOuk+woOtv4)pGDt4?+x=K2{5vkdk_fWKtWz7=5k%0oDHptp"""
def unpack(s): return zlib.decompress(base64.b85decode(s))
gen = unpack(gen85).decode()
for x,y in [
    ("int diam=0;","int diam=0,autos=0;"),
    ("if(aut)d.init();","if(aut){d.init();autos=1;}"),
    ("else if(aut&&s==best){","else if(aut&&s==best){autos++;"),
    ("int large=0,allarc","long long mass=0,fac=1;for(int i=2;i<=n;i++)fac*=i; int large=0,allarc"),
    ("if(c.diam<4)continue;","assert(c.autos && fac%c.autos==0);mass+=fac/c.autos;if(c.diam<4)continue;"),
    ('fprintf(stderr,"%d bases','fprintf(stderr,"mass %lld ",mass);fprintf(stderr,"%d bases')]:
    assert x in gen
    gen=gen.replace(x,y)
old=list(struct.iter_unpack("<3B17I",unpack(old85)))
rad=(1,1,2,3)
P=[p for p in it.product(*(range(s+1) for s in rad)) if p.count(0)==1]
C=[sum(1<<j for j,q in enumerate(P) if all(x+y>=s for x,y,s in zip(p,q,rad))) for p in P]
header=" ".join(map(str,C))+"\n"+"\n".join(" ".join(map(str,(-1-k,u,v,*t))) for k,u,v,*t in old)+"\n"

# Independent labelled count. Choose all neighbours of one specified vertex
# of largest residual degree, with binomial multiplicities for their labels.
@cache
def count(h):
    if not any(h): return 1
    r=max(j+1 for j,t in enumerate(h) if t)
    h=list(h); h[r-1]-=1
    ans=0
    for q in it.product(*(range(min(t,r)+1) for t in h)):
        if sum(q)!=r: continue
        nh=tuple(h[i]-q[i]+(q[i+1] if i<2 else 0) for i in range(3))
        ans+=math.prod(math.comb(t,b) for t,b in zip(h,q))*count(nh)
    return ans
total=[count((0,0,n)) for n in range(17)]
conn=[0]*17
for n in range(1,17):
    conn[n]=total[n]-sum(math.comb(n-1,k-1)*conn[k]*total[n-k] for k in range(1,n))

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <cstring>
#include <map>
#include <vector>
using namespace std;
using U=unsigned;
using R=array<U,17>;
using W=vector<int>;
using Book=map<R,W>;
using Entry=pair<R,W>;
int low(U x){return __builtin_ctz(x);}
int pc(U x){return __builtin_popcount(x);}
U a[16],b2[16],b3[16],full;
int n,u,v;
U expd(U m){U r=0;for(;m;m&=m-1)r|=a[low(m)];return r;}
struct Hit{U m;int l,r;};
void hits(vector<Hit>& h,U m,U avail,U*ban,bool B){
 auto d=[&](int i){return (m>>i&1)?0:(a[i]&m)?1:(!B||(b2[i]&m))?2:3;};
 h.push_back({m,d(u),d(v)});
 while(avail){int i=low(avail);avail&=avail-1;hits(h,m|(1u<<i),avail&~ban[i],ban,B);}
}
unsigned char memo[65536];
int residual(U m){
 auto&ans=memo[m];if(ans)return ans;
 U left=m;ans=2;
 while(left){
  U f=(left>>u&1)?1u<<u:left&-left;
  U part[2]={f,0};int k=0;
  while(f){U nb=expd(f)&left;if(nb&part[k])return ans=1;
   k^=1;f=nb&~part[k];part[k]|=f;}
  if(left>>u&1){if(part[0]>>v&1)ans=3;if(part[1]>>v&1)ans=4;}
  left&=~(part[0]|part[1]);
 }
 return ans;
}
int profile(int A,int B){return !A?11+B:!B?14+A:3*(A-1)+B-1;}
R exact(){
 full=(1u<<n)-1;
 for(int i=0;i<n;i++){b2[i]=a[i]|expd(a[i])|(1u<<i);b3[i]=b2[i]|expd(b2[i]);}
 vector<Hit>A,B;hits(A,0,full,b2,false);hits(B,0,full,b3,true);
 R r{};memset(memo,0,full+1);
 for(auto x:A)for(auto y:B){
  if(x.m&y.m)continue;
  int p=profile(x.l,y.l),q=profile(x.r,y.r);
  U s=1u<<q,o=q<6?s<<6:s;
  if((r[p]&(s|o))==(s|o))continue;
  int k=residual(full^(x.m|y.m));if(k==1)continue;
  if(p<6&&q<6){if(k!=4){r[p]|=s;r[p+6]|=o;}if(k!=3){r[p]|=o;r[p+6]|=s;}}
  else {r[p]|=s|o;if(p<6)r[p+6]|=s|o;}
 }
 return r;
}
R prod(const R&a,const R&b){
 R t{};for(int i=0;i<17;i++)for(U s=a[i];s;s&=s-1)t[i]|=b[low(s)];return t;
}
U diag(const R&t){U m=0;for(int i=0;i<17;i++)m|=t[i]&(1u<<i);return m;}
bool le(const R&a,const R&b){for(int i=0;i<17;i++)if(a[i]&~b[i])return false;return true;}
int weight(const R&t){int v=0;for(U x:t)v+=pc(x);return v;}
vector<Entry> minima(const Book&b){
 array<vector<Book::const_iterator>,290> levels;
 for(auto i=b.begin();i!=b.end();++i)levels[weight(i->first)].push_back(i);
 vector<Entry> ret;
 for(auto&bucket:levels)for(auto i:bucket){
  bool dominated=false;for(auto&j:ret)if(le(j.first,i->first)){dominated=true;break;}
  if(!dominated)ret.push_back(*i);
 }
 return ret;
}
void word(const char* label,const W&w){printf("%s",label);for(int i:w)printf(" %d",i);puts("");}
int main(){
 R C;for(auto&x:C)assert(scanf("%u",&x)==1);
 using Rep=array<int,3>;
 map<R,Rep> physical;
 for(int i=0;i<22;i++){
  Rep h;R t;for(auto&x:h)assert(scanf("%d",&x)==1);
  for(auto&x:t)assert(scanf("%u",&x)==1);physical.emplace(t,h);
 }
 int id=-1,arcs=0;map<R,int> fresh;
 while(scanf("%d",&n)==1){
  ++id;for(int i=0;i<n;i++)assert(scanf("%u",a+i)==1);
  int cnt;assert(scanf("%d",&cnt)==1);
  while(cnt--){int p;assert(scanf("%d",&p)==1);u=p/16;v=p%16;
   a[u]^=1u<<v;a[v]^=1u<<u;R t=prod(exact(),C);a[u]^=1u<<v;a[v]^=1u<<u;
   physical.emplace(t,Rep{id,u,v});fresh[t]++;arcs++;
  }
 }
 Book all;int zeroTypes=0,zeroNewArcs=0;
 for(auto&[t,p]:physical){all.emplace(t,W{});if(!diag(t)){zeroTypes++;zeroNewArcs+=fresh.count(t)?fresh.at(t):0;}}
 auto G=minima(all);assert(G.size()==478);
 printf("Distinct_transfers_combined %zu fresh_distinct %zu fresh_arcs %d length1_zero_types %d length1_zero_fresh_arcs %d\n",
        physical.size(),fresh.size(),arcs,zeroTypes,zeroNewArcs);
 for(int i=0;i<(int)G.size();i++){
  auto&t=G[i].first;auto p=physical.at(t);
  printf("GEN %d %d %d %d",i,p[0],p[1],p[2]);for(U x:t)printf(" %u",x);puts("");
  if(!diag(t))word("ZERO_ONE",W{i});
 }
 Book layer;int pairMin=18;U pairCommon=(1u<<17)-1;W tight;
 for(int i=0;i<(int)G.size();i++)for(int j=0;j<(int)G.size();j++){
  R t=prod(G[i].first,G[j].first);U d=diag(t);pairCommon&=d;
  if(pc(d)<pairMin){pairMin=pc(d);tight={i,j};}
  layer.try_emplace(t,W{i,j});
 }
 printf("Pair_distinct %zu min_diagonal %d common_diagonal_mask %u\n",layer.size(),pairMin,pairCommon);
 word("TIGHT_PAIR",tight);
 auto front=minima(layer);layer.clear();
 for(int depth=2;;depth++){
  U common=(1u<<17)-1;int dmin=18;W w;
  for(auto&[t,s]:front){U d=diag(t);common&=d;if(pc(d)<dmin){dmin=pc(d);w=s;}}
  printf("Lengths_2_through %d minimal_products %zu min_diagonal %d common_mask %u\n",depth,front.size(),dmin,common);
  if(!dmin){word("CANDIDATE",w);break;}
  // Keep old minima. Anything containing one can never be necessary,
  // since Boolean right multiplication preserves entrywise inclusion.
  Book next(front.begin(),front.end());
  for(auto&[t,w0]:front)for(int j=0;j<(int)G.size();j++){
   R b=prod(t,G[j].first);bool covered=false;
   for(auto&[q,ww]:front)if(le(q,b)){covered=true;break;}
   if(!covered&&next.count(b)==0){W s=w0;s.push_back(j);next.emplace(b,s);}
  }
  if(next.size()==front.size()){puts("FIXED_POINT");word("TIGHT_ALL",w);break;}
  front=minima(next);
 }
}
'''
with tempfile.TemporaryDirectory() as tmp:
    path=Path(tmp)
    for name,code in (("gen",gen),("closure",src)):
        f=path/(name+".cpp");f.write_text(code)
        subprocess.run(["g++","-std=c++17","-O3","-o",str(path/name),str(f)],check=True)
    r=subprocess.run([str(path/"gen")],capture_output=True,check=True,text=True)
    for line in r.stderr.splitlines():
        _,mass,n,*_=line.split()
        assert int(mass)==conn[int(n)]
    print("Independent labelled completeness check:",conn[4::2],flush=True)
    data=r.stdout.splitlines()
    out=subprocess.check_output([str(path/"closure")],input=header+r.stdout,text=True).splitlines()

def base(i):
    if i==-1: return nx.petersen_graph()
    if i==-2:
        g=nx.cycle_graph(16)
        g.add_edges_from([(0,2),(4,6),(8,10),(12,14),(1,3),(5,9),(7,15),(11,13)])
        return g
    assert i>=0
    n,*a=map(int,data[i].split());g=nx.Graph()
    g.add_nodes_from(range(n))
    g.add_edges_from((u,v) for u,v in it.combinations(range(n),2) if a[u]>>v&1)
    return g

generators=[]
examples={}
for s in out:
    if s.startswith("GEN "):
        j,i,u,v,*t=map(int,s.split()[1:]);assert j==len(generators)
        generators.append((i,u,v,t))
    else:
        print(s)
        if s.split()[0] in ("TIGHT_PAIR","TIGHT_ALL","CANDIDATE","ZERO_ONE"):
            examples.setdefault(s.split()[0],[]).append(list(map(int,s.split()[1:])))

def clauses(g):
    n=len(g); d=dict(nx.all_pairs_shortest_path_length(g))
    x=lambda i,c:4*i+c+1
    cnf=[]
    for i in g:
        cnf.append([x(i,c) for c in range(4)])
        cnf.extend([-x(i,c),-x(i,e)] for c,e in it.combinations(range(4),2))
        for j,k in d[i].items():
            if i<j:cnf.extend([-x(i,c),-x(j,c)] for c in range(4) if k<=rad[c])
    return cnf,d

# Independent SAT recomputation of every minimal generator, using exact
# distances at the first port and compatibility inequalities at the second.
for i,u,v,t in generators:
    g=base(i);g.remove_edge(u,v);n=len(g)
    cnf,d=clauses(g)
    ass=[]
    last=4*n
    for h in (u,v):
        b={}
        for c,r in enumerate(rad):
            for k in range(r):
                last+=1
                near=[4*j+c+1 for j,l in d[h].items() if l<=k]
                cnf.append([-last]+near)
                cnf.extend([-s,last] for s in near)
                b[c,k]=last
        if h==u:
            ass.append([[s for c,l in enumerate(p) for s in
                         (([-b[c,l-1]] if l else [])+([b[c,l]] if l<rad[c] else []))] for p in P])
        else:
            ass.append([[-b[c,rad[c]-l-1] for c,l in enumerate(p) if l<rad[c]] for p in P])
    with Glucose3(bootstrap_with=cnf) as solver:
        for j,row in enumerate(t):
            for k in range(17):
                assert bool(row>>k&1)==solver.solve(assumptions=ass[0][j]+ass[1][k]),(i,u,v,j,k)
print("SAT-confirmed minimal transfers:",len(generators))

for label,words in examples.items():
    for word in words[:1]:
        g=nx.Graph();ports=[]
        for j in word:
            i,u,v,_=generators[j];h=base(i);h.remove_edge(u,v)
            off=len(g);g=nx.disjoint_union(g,h);ports.append((off+u,off+v))
        for j,(_,v) in enumerate(ports):g.add_edge(v,ports[(j+1)%len(word)][0])
        assert nx.is_connected(g) and all(t==3 for _,t in g.degree())
        cnf,d=clauses(g)
        with Glucose3(bootstrap_with=cnf) as solver:
            ok=solver.solve()
            print(label,"intact ring graph6",nx.to_graph6_bytes(g,header=False).decode().strip(),"SAT",ok)
            if ok:
                model=set(solver.get_model())
                col=[next(c for c in range(4) if 4*k+c+1 in model) for k in range(len(g))]
                md=[min((d[k][j] for k,j in it.combinations(range(len(g)),2) if col[k]==col[j]==c),default=math.inf) for c in range(4)]
                assert all(x>y for x,y in zip(md,rad))
                print("colouring","".join(map(str,col)),"minimum distances",md)
            if label=="CANDIDATE":
                print("CANDIDATE EDGE LIST:",sorted(tuple(sorted(e)) for e in g.edges()))
                assert not ok
```
