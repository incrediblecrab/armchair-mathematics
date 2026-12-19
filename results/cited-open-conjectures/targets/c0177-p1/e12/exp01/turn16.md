```python
from pathlib import Path
from itertools import combinations, permutations
from functools import lru_cache
import ctypes as C
import tempfile, subprocess, time, base64, zlib
import networkx as nx
from pysat.solvers import Solver
from pysat.formula import IDPool

# Regenerate the census and its 410 exterior-language minima. A covered
# minimum may be replaced by any dominating piece with the exterior fixed.
gen=zlib.decompress(base64.b85decode(r"""c-n<l+j65g5PkPokl7jv6|%>8oZU%;*vEW<=fy=*TofDQ2p1AF*u?Yg+buzGQcmrQ+`4tQ&N<y?@>e0VeUl3(Obe~PDV=A&Kifu=Mip}7$mB(+Ly`#xc38i-;*C_rMhaLdq;?LOw{lw2)j~J5be^8lrr7I3J{_t<Ry9(4En#PKbYFdPG}9-0O6j`EwDZtS9K0a;oF#Rg9K#h|%%h|`vx)PoDso47xZhG7kEBbK5;a7+;YZiK@sf2LN72y@2w`Zy@}LRBBiP5@ZXuZUlz;F9#~&|_KaR)oL|s+dBUvSt?w+gK+$|u>B9yG~eNsGo07$YfV#4`?^e-(~l2(u(F;PXPt2#U+MIFL*3>-y{P=nj6`!%~3ZCKmE+Ab{E&Srq&qi6@uuV;rwZJ*L4E4{9uyE9>ZN;RZ%9ytBU`=G0cAqTjYC9;y9Ny&L|H}t2I5ugP_GDf<zs`idL><i7Glf4qmZmk@359fY5IkQuZQ^@JY)2^qdzzFH`i>x$Z5CcTe2n1*4r0ZqOfoOZZ<eHVNba@F^(=}kbnI&rwQb}T05n!`)r{!Dl_C7@bT5=h}D9eH6e5Q(%@JN*P2I;{1ogBQJF#8tJpI~V%l9HY6r5m$B`ZcS96Q2e&6-x8FyAQ;mNe2HHlE_dJQQ*3R9pZg*;)QiIEHe}I6wXQ46QMpt*vu^X-O8z9;S&w?Fd3h*o2_>-sjc*PO!++9Cbd_S(Tt)W08=jxWvS3STc2X8gup`V)2W4egZmvjkWXsaFxt?+3)xG<9^P_v#I|hf@-3XV=z2q@DTyC@b4z04{_)aRZ|hFC1SMm<U6NyN<0^TR54wNlDFgBGjOCCzO!8SFO>f9&sn`_KBmT(`sD4Zl>H%VI)xM!11n>)QoQao%K6>Q!RfRBxN>==(`XxLy!epR0Px{(<h@7lR*TFwAJyd&v2AkLxQzRai5Ym(o(>IbvSI)Yn$N2tgy?5Q524@Q60>+>pzr(nI@k}-|;U#`c6aR?nHeoU$Rilg;_QeZmw(p{%JwS*xRMnh<SGu6LG`OQbZt3m(jxOha&(A%hw&yOH47u^ZB<gJ9G_tC5QH%UZ2_0I{BBvBbl!AH6q0xNp#@>UoK_NUh`#twiZIVm_U?j7;mR}cEC%Cnl*>1`*-lY_;Jf>%M79bf1mT=*0uVJKt$APJgkeL!deooNszXo#|-y;VyCKvU;0fa8XTPq5JQ91VY_z-t%9ZZ9meBfz2!yZjKcp~32^Jl=J7JZ*>X1NDP2t!s{T3e&W6~M*BA0s%Mdz<QX5kqGLH<}Mf(8PMAY5&`DC<m+x9TR#SCyxf(mY{|)x~45**67pFG#QN48p&w1)=2*^!{sL#GRzKig2LX6fs#vamt7qJ=X`0f!@F?xeNS6{`gew&;g9QDo^M<skS1}cQOnY`rVKTG(Uq^o>a3X8fK<$dg4W5*Jfpdp?_xHR-}V$8FGSEooO>BI5~SuG+P#qt9Oa{CE{HgfwOI07R)$=DTd>lH&xwnd8-~hJr0#AY4Hn@cHc`Y{vQfzRviqGCG6pXFgqD7<i|xR1>F;{;5_VHH{D<qxuS?G7BboBbw+WJM)lpdIh5wzxuq0n4czf@a^I&=1-QqKM^T7xxcz)**K00+6ezD!q`2sBnX83D6Lob3b6f)nl{=*TXdGEI2>#c8_0Df#(`41X;lv)""")).decode()
prof=zlib.decompress(base64.b85decode(r"""c-n1MTW{hz5Ps)Zqz{ea#!wu3+c*wVU-tD#t3E~Eqg+cM7aBX1F3{h8W*ng9XeDs$@yvMUo6qA>ugd1tdKO8kRjz}(A8Z!#k<wkCYU|goY_yfqm?r$dN53qkW1TxF)MPiZ%EHkB^GKKLzH6+VzI~v~b@cTExt+mGU(dkosCIu=^XQc7F=M!QlFd+ZN2ee=jPQWGNuA+z9Ah&kWOvk018<(*Jh)CgX5?n(CS&HOLU?n=+{9;hZp;TaWwteLw#LDS8ULK!cuzlWwk~_T`EdUn4VtZvW->w`WaLRc+O%b6l})J~Ou1+~<F6D`UK+S~>AK`3UV?ZT%=i*y2oQ+g#Zrjr9FFo~!shJJXH<*w_WhbY^0?P+WDu5OKvxrh1*2HXsFcxEia2ER(tW>i5EIZHGn$aGCjOXRs4^*%|EW>{=A?Q6WS_0HYE|Fm&a<U1^MPDEUWS<0cub&X3Vi-Gv6F1&pU+1971$Cr0U9|g@>N=e6+IH_pEzCZUaXqOT^D}@;DpY?47qhuDDyOjuzp&v9FJH-E%=L7^i_4V8O9gtO+$JYT1i}0y91~+36{;fe~>%mm2u>xZKJgH(@tWQo6=`_b*f9fj=ZU)D>0>*-0P$fs5WT~s+V;hHcX`<(eg?dKj5L1V&%FVghnNfU_*vsX*05p04phs5@2t|O68q)fCDqa(LI*lim>v&G0v4k(0y#&+jcS>^E$~La1u)jV<Hh*ghM#24+4mqT*SM8co$Ho#kV@ug7G>4Xn6fa%Z*svJh@ft)Pw_e3mMf?94EF@18wBq+28^5SIBE4{VBmTE`fPHqO!v}09O$ZjH~1)y$%lV0x{zqsEtg$qR!|I(=o%vKF*fTcY!$zelHg80A+}&<>}%=pi>OgyT6xvSb$9(hEM0UXV&b&AfL2tWr2B<r#jEz8owAwFhb68^(JZ)06+owzX?&FdQ~li;a)A?_yJs*X0Qept06fGuHc`>4c&nEwhNHrq22bTL0;1Q3%rXqVfq^g-WO$+J8{t2_SJwzEF)l%ly*%>3^dDNA+WPq;D562)#Bd-j&pW3%??P6!39KvS@i-Y_80~Z|KFnLL*N~)_dUhE&r>yk20f7!qdwyPY^}St0B_2)J?IwvdxEK=nL7Hzc8(y?RFR`-b`oWZ9MeX&+o=ya=T+vz_6`tFC$*hTOo?^b^f|}6SM9sO-u}e>J?_&gFSLLS3V6|?D%T1wy?_gEI(Gpenp(Fj0qrC|1A=CVNFi`$k8z~EDCp*7k#F+m(xyOzMhWCaL2Nh_xzQ-wLEU-pZwT4JK}B4toF`o#ugvujpz`VT`wij7=@pJ>ieJ+2MZt5hur@e5n8)#|U6H{7=AE|nT7W%WtKp8Xf$C&`oU*T}XL<p`2Nw1kfHi<L1-2cO!EU^VvYVvErxAUf_zmoHqlgu>Lyn)oVL{Lo#4M1dFV+^QcS+!;FboEVs1=4wXnWh=Vu)iY`Os<bJ>`F6KE55oJX90IY<wmC>^z_O&NdA30@!Rm^%<dq9vxIL`Qf#}H(mosR0BLP05HVd)~^=`C=IW|f2V@d*Z""")).decode()
src=r'''
namespace mix16 {
using W=uint64_t;
struct T{G g;int v;B sig;array<B,6> lang;};
vector<T> ts;B comp[4913],shortcut[8];int pm[6][4913],ord[6][3];
const int Q=48*48*48,WC=39;
using K=bitset<Q>;K masks[3][4];W hits[Q][WC]{};int cnt[Q],wt[3]={2304,48,1};
int code(int x,int y,int z){return 2304*x+48*y+z;}
K rights(const B&s){
 K r;for(int z=s._Find_first();z<4913;z=s._Find_next(z)){
 int t[3],j=0;bool ok=true;for(int w:{289,17,1}){auto x=state(z/w%17);if(x.c==3){ok=false;break;}
 t[j++]=12*(x.c==2?0:1<<x.c)+4*x.a+x.b;}
 if(ok)r.set(code(t[0],t[1],t[2]));}
 for(int j=0;j<3;j++){int w=wt[j];
 for(int i=0;i<2;i++)r|=(r&masks[j][0])>>(4*w);
 for(int i=0;i<3;i++)r|=(r&masks[j][1])>>w;
 r|=(r&masks[j][2])<<(12*w);r|=(r&masks[j][3])<<(24*w);}
 return r;
}
extern "C" int prepare(){
 int p[]={0,1,2},k=0;
 do{copy(p,p+3,ord[k]);for(int i=0;i<4913;i++){int t[]={i/289,i/17%17,i%17};
 pm[k][i]=idx(t[p[0]],t[p[1]],t[p[2]]);}k++;}while(next_permutation(p,p+3));
 for(int i=0;i<Q;i++)for(int j=0;j<3;j++){int t=i/wt[j]%48;
 masks[j][0][i]=t/4%3>0;masks[j][1][i]=t%4>0;masks[j][2][i]=!(t/12&1);masks[j][3][i]=!(t/12&2);}
 for(int i=0;i<4913;i++){
 S x[]={state(i/289),state(i/17%17),state(i%17)};
 for(int a=0;a<8;a++){bool ok=true;for(int j=0;j<3;j++)if((a>>j&1)&&!x[(j+1)%3].b&&!x[(j+2)%3].b)ok=false;
 if(ok)shortcut[a].set(i);}
 for(int j=0;j<4913;j++){bool ok=true;int l=0;
 for(int w:{289,17,1}){auto y=state(j/w%17),u=x[l++];if((u.c<2&&u.c==y.c)||u.a+y.a<2||u.b+y.b<3){ok=false;break;}}
 if(ok)comp[i].set(j);}}
 census(16);vector<G>gs;for(int n=4;n<=16;n+=2)for(auto&g:cub[n])gs.push_back(g);
 G a,b;a.n=14;a.a={28,76,515,1027,4129,2128,8226,3584,14336,1156,648,416,8464,4416};gs.push_back(a);
 b.n=18;b.a={50,131077,74,16404,65545,8257,32804,26624,45056,99328,133632,132224,82176,416,4232,832,4624,3074};gs.push_back(b);
 int total=0;for(auto&g:gs)for(int v=0;v<g.n;v++){
 Piece h(g,v);if(!h.connected())continue;total++;
 B s=h.profiles(),l;int a=0;for(int j=0;j<3;j++)if(h.g.a[h.p[(j+1)%3]]>>h.p[(j+2)%3]&1)a|=1<<j;
 for(int i=s._Find_first();i<4913;i=s._Find_next(i))l|=comp[i];l&=shortcut[a];
 bool done=false;for(auto&t:ts){for(auto&f:t.lang)if((f&~l).none()){done=true;break;}if(done)break;}if(done)continue;
 T t{g,v,s,{}};for(int i=l._Find_first();i<4913;i=l._Find_next(i))for(int j=0;j<6;j++)t.lang[j].set(pm[j][i]);
 ts.erase(remove_if(ts.begin(),ts.end(),[&](const T&u){for(auto&f:t.lang)if((f&~u.lang[0]).none())return true;return false;}),ts.end());
 ts.push_back(move(t));}
 assert(total==72924&&ts.size()==410);
 for(int i=0;i<(int)ts.size();i++){auto r=rights(ts[i].sig);
 for(int q=r._Find_first();q<Q;q=r._Find_next(q)){
 int t[]={q/2304,q/48%48,q%48};for(int k=0;k<6;k++){auto&p=ord[k];int h=code(t[p[0]],t[p[1]],t[p[2]]),z=6*i+k;
 hits[h][z/64]|=1ull<<(z%64);cnt[h]++;}}}
 return 6*ts.size();
}
extern "C" const void* column(int q){return hits[q];}
extern "C" void describe(int z,int*out){auto&t=ts.at(z/6);out[0]=t.g.n;out[1]=t.v;out[2]=z%6;for(int j=0;j<t.g.n;j++)out[3+j]=t.g.a[j];}
struct Edge{int u,i,v,j,ell;};
using Row=array<int,10>;
struct Context{Row r;int col;};
vector<Context> exts;vector<Edge> edges;int ksites,tar[10],meetT[48][48],outcol;
vector<array<int,2>> splits[3];Row winner;double best;int exploredNodes;
int meet1(int a,int b){return 12*((a/12)&(b/12))+4*max(a/4%3,b/4%3)+max(a%4,b%4);}
extern "C" void topology(int k,int nr,const int*rr,int ne,const int*ee){
 ksites=k;exts.clear();edges.clear();for(int i=0;i<nr;i++){Context c{};copy(rr,rr+k,c.r.begin());rr+=k;c.col=*rr++;exts.push_back(c);}
 for(int i=0;i<ne;i++){edges.push_back({ee[0],ee[1],ee[2],ee[3],ee[4]});ee+=5;}
 for(int i=0;i<48;i++)for(int j=0;j<48;j++)meetT[i][j]=meet1(i,j);
 splits[1].clear();splits[2]={{41,37},{37,41}};
 for(int m=0;m<4;m++)for(int c=0;c<=2;c++)for(int d=1;d<=2;d++)splits[1].push_back({12*m+4*c+d,12*(m^3)+4*(2-c)+3-d});
}
bool accept(int v,int q){int t=tar[v];return hits[q][t/64]>>(t%64)&1;}
int change(int q,int i,int t){int u=q/wt[i]%48;return q+(meetT[u][t]-u)*wt[i];}
void traverse(int h,Row&r,double score,int c){
 if(score<=best+1e-10||(best>=0&&exploredNodes>4000))return;
 exploredNodes++;if(h==int(edges.size())){winner=r;best=score;outcol=c;return;}
 auto [u,i,v,j,len]=edges[h];int a=r[u],b=r[v];
 struct D{double s;int x,y;};D cand[24];int n=0;
 for(auto l:splits[len]){
 int x=change(a,i,l[0]),y=change(b,j,l[1]);if(!accept(u,x)||!accept(v,y))continue;
 double ns=score+log(double(cnt[x])/cnt[a])+log(double(cnt[y])/cnt[b]);if(ns<=best+1e-10)continue;
 bool same=false;for(int g=0;g<n;g++)if(cand[g].x==x&&cand[g].y==y){same=true;break;}
 if(!same)cand[n++]={ns,x,y};}
 sort(cand,cand+n,[](auto x,auto y){return x.s>y.s;});
 for(int g=0;g<n;g++){auto d=cand[g];r[u]=d.x;r[v]=d.y;traverse(h+1,r,d.s,c);}
 r[u]=a;r[v]=b;
}
extern "C" int witness(const int*layout,int*out){
 copy(layout,layout+ksites,tar);best=-1;exploredNodes=0;
 vector<pair<double,int>> ctx;
 for(int i=0;i<int(exts.size());i++){auto&r=exts[i].r;double sc=0;bool ok=true;for(int j=0;j<ksites;j++){if(!accept(j,r[j])){ok=false;break;}sc+=log(double(cnt[r[j]]));}
 if(ok)ctx.emplace_back(sc,i);}
 sort(ctx.rbegin(),ctx.rend());
 for(auto [sc,i]:ctx){if(sc<=best+1e-10||(best>=0&&exploredNodes>4000))break;Row r=exts[i].r;traverse(0,r,sc,exts[i].col);}
 if(best<0)return 0;copy(winner.begin(),winner.begin()+ksites,out);out[ksites]=outcol;return 1;
}
}
'''
P=nx.petersen_graph()
N=[sorted(P[i]) for i in P]
I=C.c_int
def arr(xs):
    xs=list(xs);return (I*len(xs))(*xs)
def setup(S):
    bare=sorted(set(P)-set(S))
    def end(x,y):return (x,N[x].index(y)) if x in S else (x,0)
    G=nx.Graph()
    for x,y in P.edges:G.add_edge(end(x,y),end(y,x))
    for x in S:G.add_edges_from(combinations([(x,i) for i in range(3)],2))
    ds=dict(nx.all_pairs_shortest_path_length(G))
    rows={}
    for c in range(4**len(bare)):
        col=[c>>(2*i)&3 for i in range(len(bare))]
        if any(col[i]==col[j] and ds[x,0][y,0]<=(1,1,2,3)[col[i]]
               for i,x in enumerate(bare) for j,y in enumerate(bare[:i])):continue
        row=[]
        for x in S:
            q=0
            for j in range(3):
                m,a,b=3,0,1
                for y,s in zip(bare,col):
                    d=ds[x,j][y,0]
                    if s<2 and d==1:m&=~(1<<s)
                    if s==2:a=max(a,3-d)
                    if s==3:b=max(b,4-d)
                q=48*q+12*m+4*a+b
            row.append(q)
        rows[tuple(row)]=c
    ed=[]
    for i,x in enumerate(S):
        for j,y in enumerate(S[:i]):
            if y in N[x]:ed.append((i,N[x].index(y),j,N[y].index(x),1))
            for z in (set(N[x])&set(N[y]))-set(S):
                ed.append((i,N[x].index(z),j,N[y].index(z),2))
    ed.sort(key=lambda t:-t[-1])
    lib.topology(len(S),len(rows),arr(t for r,c in rows.items() for t in (*r,c)),
                 len(ed),arr(t for r in ed for t in r))
    return bare,ds,ed

def verify(S,top,qs,c):
    bare,ds,edges=top
    col=[c>>(2*i)&3 for i in range(len(bare))]
    assert all(col[i]!=col[j] or ds[x,0][y,0]>(1,1,2,3)[col[i]]
               for i,x in enumerate(bare) for j,y in enumerate(bare[:i]))
    def port(i,j):
        t=qs[i]//(48**(2-j))%48
        return t//12,t//4%3,t%4
    for i,x in enumerate(S):
        for j in range(3):
            m,a,b=port(i,j);assert b>=1
            for y,s in zip(bare,col):
                ell=ds[x,j][y,0]
                assert (ell!=1 or not(m>>s&1)) if s<2 else (ell+(a if s==2 else b)>(2 if s==2 else 3))
    for i,l,j,r,d in edges:
        m,a,b=port(i,l);n,c,e=port(j,r)
        assert not(d==1 and m&n) and a+c+d>2 and b+e+d>3

def fullcheck(S,hole):
    perms=list(permutations(range(3)));G=nx.Graph();ends={}
    for v in P:
        if v not in S:G.add_node((v,0));ends[v]=[(v,0)]*3;continue
        buf=(I*24)();lib.describe(hole[S.index(v)],buf)
        n,dele,pi=buf[:3];adj=buf[3:3+n]
        p=[j for j in range(n) if adj[dele]>>j&1];ends[v]=[(v,p[j]) for j in perms[pi]]
        for j in range(n):
            if j==dele:continue
            G.add_node((v,j))
            for i in range(j):
                if i!=dele and adj[j]>>i&1:G.add_edge((v,i),(v,j))
    for x,y in P.edges:G.add_edge(ends[x][N[x].index(y)],ends[y][N[y].index(x)])
    G=nx.convert_node_labels_to_integers(G,ordering="sorted")
    assert nx.is_connected(G) and all(d==3 for _,d in G.degree())
    f=[]
    for x in G:
        a=[4*x+i+1 for i in range(4)];f.append(a);f.extend([-u,-v] for u,v in combinations(a,2))
    for x,d in nx.all_pairs_shortest_path_length(G,cutoff=3):
        for y,ell in d.items():
            if x<y:f.extend([-4*x-i-1,-4*y-i-1] for i,r in enumerate((1,1,2,3)) if ell<=r)
    with Solver(name="g4",bootstrap_with=f) as s:ok=s.solve()
    print("full-distance SAT",ok,"graph6",nx.to_graph6_bytes(G,header=False).strip(),flush=True)
    if not ok:
        print("candidate edges",sorted(tuple(sorted(e)) for e in G.edges()),flush=True)
        with Solver(name="m22",bootstrap_with=f) as s:assert not s.solve()
        raise SystemExit

start=time.monotonic()
with tempfile.TemporaryDirectory(dir=".") as d:
    p=Path(d).resolve();(p/"mix.cpp").write_text(gen+prof+src)
    subprocess.run(["g++","-std=c++17","-O3","-shared","-fPIC","mix.cpp","-o","mix.so"],cwd=p,check=True)
    lib=C.CDLL(str(p/"mix.so"));lib.column.restype=C.c_void_p
    n=lib.prepare();assert n==2460;full=(1<<n)-1
    print("oriented minima",n,"preparation seconds",round(time.monotonic()-start,1),flush=True)
    @lru_cache(None)
    def bits(q):return int.from_bytes(C.string_at(lib.column(q),(n+7)//8),"little")&full
    auto=list(nx.algorithms.isomorphism.GraphMatcher(P,P).isomorphisms_iter())
    seen=set()
    for k in range(4,11):
        for S in combinations(range(10),k):
            if S in seen:continue
            seen.update(tuple(sorted(h[v] for v in S)) for h in auto)
            if time.monotonic()-start>273:print("frontier",S,flush=True);raise SystemExit
            sym=[h for h in auto if {h[x] for x in S}==set(S)]
            top=setup(S);t0=time.monotonic();num=0;boxes=set();ids=IDPool()
            with Solver(name="g4") as adv:
                # A BDD over 12 selection bits encodes each exact incidence
                # column. Extra indices denote type zero, not extra pieces.
                tr=ids.id("true");adv.add_clause([tr])
                var=[[ids.id((j,b)) for b in range(12)] for j in range(k)]
                @lru_cache(None)
                def bdd(j,level,s):
                    length=1<<level
                    if s==0:return -tr
                    if s==(1<<length)-1:return tr
                    half=length//2
                    low=bdd(j,level-1,s&((1<<half)-1));high=bdd(j,level-1,s>>half)
                    if low==high:return low
                    q=ids.id(("node",j,level,low,high));v=var[j][level-1]
                    adv.add_clause([-q,v,low]);adv.add_clause([-q,-v,high])
                    return q
                while True:
                    if not adv.solve():
                        print("CERTIFIED",S,"all",437544**k,"witnesses",num,"rectangles",len(boxes),
                              "seconds",round(time.monotonic()-t0,1),flush=True);break
                    pos=set(adv.get_model());hole=[]
                    for vs in var:
                        x=sum((v in pos)<<b for b,v in enumerate(vs));hole.append(x if x<n else 0)
                    out=(I*(k+1))()
                    if not lib.witness(arr(hole),out):
                        print("restricted failure",S,hole,flush=True);fullcheck(S,hole);break
                    qs=list(out)[:-1];verify(S,top,qs,out[k]);num+=1
                    assert all(bits(q)>>h&1 for q,h in zip(qs,hole))
                    for h in sym:
                        row=[0]*k
                        for j,x in enumerate(S):
                            t=[qs[j]//w%48 for w in (2304,48,1)]
                            row[S.index(h[x])]=sum(t[a]*(48**(2-N[h[x]].index(h[y]))) for a,y in enumerate(N[x]))
                        key=tuple(row)
                        if key in boxes:continue
                        boxes.add(key);clause=[]
                        for j,q in enumerate(row):
                            reject=full^bits(q)
                            if reject&1:reject|=((1<<4096)-1)^full
                            clause.append(bdd(j,12,reject))
                        adv.add_clause(clause)
                    if time.monotonic()-start>276 or time.monotonic()-t0>27:
                        print("partial",S,"witnesses",num,"rectangles",len(boxes),flush=True);break
                bdd.cache_clear()
```
