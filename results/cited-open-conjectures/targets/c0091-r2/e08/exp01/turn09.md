```python
from pathlib import Path
import tempfile, subprocess, base64, zlib
blob = """c-q~UUu;v?9mkJv48}FC6DdX6NWe1@AhuD|K^#HwrJE-9vZ;IMR+R+SK6KMs;vh`~k#KM5AFX>Dd)ULIp>^p4+cY(OS@W=UafYa+ZW%AN)F`<%ln0}d_(n>Jtr`35_dDmFbMC#qP6Dd-FoVK}Uw-HN`<>tUoj)eT{b}3UMcNpxR73gO{Q%<+Dgr63&;-4$1Kyk8+IEOMb|S=lv%2xmY=}7&&o2xwaBI=14HvmJYZ^CgZl&k)cGW?X+LSv;Tuyh9$Su;1fz$mCQY!IK_nsrqeElr~k&CqN*znF=<hM*MVt`97M5vk8FY33pd=vtOKHWHWE3$}~)(zc{psTQA9y3eJfCJ;-IR3o8^oA88Bi(6zL@(z62b?-|ZHHjFlP3M}<XoH-r&sQ6Jr!!(-buz^S^Jn=zt!K_C2IzFXXjeu1!`BVFF|G%I!5g};47b3E`Y<K?ryTW5P3KB#_fJUF$_?Y8qfwjL$6V8t)+|i#(H2_TSOnp+0~wISw29lL#7(ibKPXdT&<t7Zyz7*L5KSH?NXH^{UI&Y0O7M`{B9_d>*3|YVLjxvHi;J&Be_!_$1csH!^$V4t7rcT_)D74o7F@faHKn*KUYmuxkGWZmaTDQ=>XdASE$kWy}sDvBzZd!?Yz}PR(I#=xhfQ@N7amro#VK=yCM*W2^2-;Ru^IpE%7HGZ`F_Xm%nZ07-ss*Cjnn=duw{^FH<9zXUWKeJx8Dka&xm}`=5{OHZt4u^I%=vcjWow&=0e0*v0<x4ZsVF`}B*)8Deu?)crWPl<qO~e|^BM#|?c6k$2xx-tjf`vJaup8ZX?n>q7<bg{ogj+?y>x)k~F&^(m`RAhlwij@8R`Yo5@v?-hT%uuPw|0Qoc#VaDgFogMOEZ2|IK23?D+)~~IcnqID6wQxemPFI&}S1nm6z-Mk<$K|$XEi(Qyw(=D4&dv`iW7Vm80TgzZDr0qq7ZxQ_dfzrcVcrol?NJK?LmPvxX~_^aAhdmBtg>8ptS=XBfnyxmG^+~h4weLh0$+KHG^j+{5?K?p!oj~C(T&W9C+D9I@wNEOjg~-IArI1-ReB5+z8jjc?-zeSvkT8X8!FD+fOU&yXA$p19qwhVXG6|fEHtA|@0r#hLpUdEfVcxjiwtSKB2navh|3Z?^Yl=N?{2#`=)sxnO3|!kX>KS4YYe+PX3h>l>iN8ZtBLq?zOX|fv3ch}A-e{{Z2A#e-~D8C`fP0;b*BZgL!shWD+28q$gD9%7l&k$EfE*%Oao@jto2h=AUL?to>5q|Fkh$xO;iDE#p(L!RH<h1)ZtJNILh(0Hi-jl7{hUesOv&jR1e}BkL%?Rtjm14Bg1(>zIn?WVPO}btA7o+Mzc8VH%cK0$A+#-E8uHwxf_@6MjEqMaar7G-i=ViC0t{U4-_sr8}e!hHst+Fcds=H3@c{!8U>{08Z~PrhCG^S`O$=ZQL(PFl9*VBtJr7tOLnQj9Re{=FI8<sEcGR7I}Q@-C|05}S|Ao}hH!#op9w2R(TGw^Ijo2LA@F#9b`~ZS5lCr7S<_D%nSXODf0r<;b7##;G42cRhvEF(Y-r@czO-@to$Cd(GRzkoF=&D&)E(T82+`&pYZG30uung&m%nAnVJ9t&#xSSwx`n<HAqU-HH;xz<h<MEitHQ_g5{Cov9S1W;dP!LssymBYpDc5X=th58T8}ZrYY~#nt9%{bG{4_Mwc0*`tf&DPaqdD^sC98X5Np(BP5%#3o)4^}Ot=7ThE7+vLT4BHP&PPPSNQ=w#||5b%%N^^#G99+ZE}=ib4tvIE7YiE&&(A<gP*V3hIum&C_^BYDrS9(779|VP~g+VQyHzLii4|EBKkV$WadY^Qe@TPRtFnAvx=~Ku;#}!+&Eb(t!0iks9Ck8wIR@CGj@gvyuUum@)cCg9u}`no9|Cm3iCp&3P{hc!MCI`MXd8uBRaz*mQ4%LUc;I(q|<*lr<W@X(=(=CM!a(!zV6J}+&cX`ljFUG_huX%e=sc&90acNXjN<8Sr#bYymRPsq!MdIcEnSa4wb`f<@?2Bk>SmkEej@ug}Ryb;wRhzk+#4*_Jb*`HHOYw_^?4G(uY7N9eC4<d~KCO6HZfD07QJq8g-6vI~wd&3^`0Y4`h*<tuj+$ezYsB!7JP<&=z~hQrpRbyTw^~8N!FFb%j(SrGDR<7o7_m@jp~zO(6|LN1?8)O^AC4AL)3bQ;BJ8WscJVq1UOh24abt%j+P!e5xXv!aP4#oN3k^>mwnoylK`QvB-=>2vJwj>cTew8?>Z+gRmjaJ`d7BbiST(YY;j;DJ$88@|@fR%4gjdfejjj^#20M#-DBM=fD8N6|yTwsVS_4bmET*(oQtyoBT!ZuX-Ek;88$_&t5V;zV2ZRn}^{i=|da_AI+bpv~FXVM2r#=-j(}GF72@*?#k`?huLIpC#jddC&ZFkm$Yi*P0^kpsnnp`bS0V$g+pY2ugsSreo$e*66==}N|M%yrM`2=3~;#hqbH<Ta$KRxB`HgiOvz!XB+KCsq$~XPr>3k~inKyLOiT58ba^x_HSR%QV6?)}ZSEXA2n+D3DN|QsDItcqUx@h~HjTYO)=!<HwnMr*JjkQ%J+xocLDP0BJf@b=*c84_+O?EsdK7$OP-*SUfeNOo!>~wF)AqKC#y?upRkL9=w_brM@-<ZwW7DX)aWe{!@k&bH3FQE2`i8M2lYNL+l1eQ3a7jAIs@@c$$*Kn`C<pDlSRtZya_pQ)y=r(41qWT$)aeuLk0t*|uJm5}lOdMSy>6-V0n3skhY@oa;%&pTyPefccH(w=Gua;YICMG+Ns`>lcXxYul1~Wn?MdUrl|*tPe1+(fhMZ7}4ZDmu+3i_l(K~~9o=t??$yX=kEJ*UO$d_TTwW+Ad)cFAGo=L-ZwDI#nm0IN6enJgPx*Eob_9jd-HK|f3hdrkTahmJ!37L-nsBj#D`e8C~cYo8{1kmff(A7URTA%j(ZV|&?pL|g&FeJ^J>>;s90cSB0B@^K;a^OWn)wfHYJE{KW!!eu!U(Hts^u5?>zmXs-Q|Kb87n`@K&zg}ZqDaR<;uUN64(ks(*IkuVixrFqT)5XYOcT~jM(q}@d%e>hPw-5DuH(RWcV9pbF0rJxBLFvh&3I9BWu|FI*H4|O)Hf00=tg%IpK;hT<CL~*{gQYT`ZmhJEf$7u3i1uGW&*GLK2`NTPY%RgKH{EyyL-7)n%Wm+qw=XflOYg?6)NAO3Nv05ow^I3w}?+Y<=<qN5na|`)Vx-%OSBy-L`H@<pnMMmC?wt6zv*4Vb^Cl(zl_6}Sn^>mcfJ;T6*}v7MP=5(ku-HwDsUDDlx}Ko;0gt8>6EWwnkOF|%{?Lc9Y!Pji569-(Kau3OknS{N3muM*FTE2hc2q8cREz3x(*QH-2oyU;-uq3?w~0=AjFsg@t!5^e%*k~_IhjP9HeAmg9#-A9ON@J?0%8LwYWn$WSXC>E(f9<f^=KIptX$_z<sP_HotC~@hA^^e<O-%Y5~?wDD05$2YF$Kl|wL+jjS%z9(is}c*6Ix8BouT%tMK3tc~1aT52Hh`*D*(_z_Ykt;AY>QwwkiZOZDc!*c>d<U7r}!8O|z=x{n{LU@z8Zk%m?Oa(ttQqAvFC&|_gj?1kcE^c(?dq5rW2i47RP`yYGD&K<}<m;Qf=Zm=ygCB-4i&$GE))9%uqjC5fiO07@qp?UV4u4{iXmm>q%#mmZ{5BC~rZ`w*(L^*BOT_ULizgBt(P$(VjU`|Z*wHH%k0x*^=z^sK{1Y%5ED$6SPsH#K$e<Ja0v!?J7y^Y8Kph<zu>(d!1c(zu=NOBKKe-+f$T9UqBEcmR32=^c^$t{E67Wm-H_nH#OyIu|mboXQOpE;&oB`QPoSb8PvY094){(#rW0*gW4?$S=`~z|@dG<jyluzIcxD_R0SWOH8A{{ZAm6#RAh|5ou{gVG4T@t+LF_xzYiGKeDx?_%Z"""
data=zlib.decompress(base64.b85decode(blob))
N=457
assert len(data)==23*N
def num(k,i):
    return int.from_bytes(data[(k*N+i)*11:(k*N+i+1)*11],"little")
rows=[(num(0,i),num(0,i)^num(1,i),data[22*N+i]) for i in range(N)]
assert len({a for a,b,n in rows})==347 and len(set((a,b) for a,b,n in rows))==N

src=r'''
#include <bits/stdc++.h>
using namespace std;
using L=uint64_t;using M=__uint128_t;using P=array<M,2>;
int bit(M x){return L(x)?__builtin_ctzll(L(x)):64+__builtin_ctzll(L(x>>64));}
int pc(M x){return __builtin_popcountll(L(x))+__builtin_popcountll(L(x>>64));}
M get(string s){M v=0;for(char c:s)v=v*16+(c<'a'?c-'0':c-'a'+10);return v;}
string hx(M x){string s;do{s+="0123456789abcdef"[int(x&15)];x>>=4;}while(x);reverse(s.begin(),s.end());return s;}
M all=(M(1)<<87)-1, four=0,rule[2][87][87][87];int w[12],ns=0,id[46656],per[6][87],rv[87];
array<int,6>st[87];
int code(int a,int b,int c,int d,int e,int f){
 int u[12]{},k=0,v=0;for(int x:{a,b,c,d,e,f}){if(!u[x])u[x]=++k;v=v*6+u[x]-1;}return v;
}
void gen(int i,int n,int ext=-1){
 if(i==6&&ext<0){copy(w,w+6,st[ns].begin());if(n<=4)four|=M(1)<<ns;
  id[code(w[0],w[1],w[2],w[3],w[4],w[5])]=ns++;return;}
 if(i==12){int a=id[code(w[0],w[1],w[11],w[10],w[6],w[7])],
  b=id[code(w[2],w[3],w[7],w[6],w[8],w[9])],c=id[code(w[4],w[5],w[9],w[8],w[10],w[11])];
  rule[1][ext][a][b]|=M(1)<<c;if(n<=4)rule[0][ext][a][b]|=M(1)<<c;return;}
 for(int j=0;j<=n;j++)if(!(i%2&&w[i-1]==j)){w[i]=j;gen(i+1,max(n,j+1),ext);}
}
void init(){
 gen(0,0);assert(ns==87&&pc(four)==74);
 for(int i=0;i<87;i++){auto s=st[i];copy(s.begin(),s.end(),w);gen(6,1+*max_element(w,w+6),i);
  rv[i]=id[code(s[1],s[0],s[3],s[2],s[5],s[4])];}
 array<int,3>p{0,1,2};int t=0;do{
  for(int i=0;i<87;i++){auto s=st[i];per[t][i]=id[code(s[2*p[0]],s[2*p[0]+1],s[2*p[1]],s[2*p[1]+1],s[2*p[2]],s[2*p[2]+1])];}
  t++;}while(next_permutation(p.begin(),p.end()));
}
M perm(M a,const int*p){M b=0;for(;a;a&=a-1)b|=M(1)<<p[bit(a)];return b;}
P tf(P p,int t){return {perm(p[0],per[t]),perm(p[1],per[t])};}
pair<P,int> can(P p){pair<P,int> best{p,0};for(int t=1;t<6;t++)best=min(best,make_pair(tf(p,t),t));return best;}
struct Rec{int n,id;string rule;};
map<P,Rec> inventory;
struct Leaf{P p;int n,id,t;};vector<Leaf> leaf;
struct Node{int size,rep,c[2]{-1,-1},aID[2][2];P low,high;};vector<Node> tree;
struct R{M b,c;};
struct Cache{M built=0;array<vector<R>,87>rows;};
map<M,int> ids[2];vector<M> values[2];vector<unique_ptr<Cache>> cached[2];
int maskid(int k,M a){
 auto [it,ok]=ids[k].emplace(a,values[k].size());
 if(ok){values[k].push_back(a);cached[k].emplace_back(nullptr);}
 return it->second;
}
bool permits(int k,int e,int aid,M b,M c){
 M a=values[k][aid];if(!a||!b||!c)return false;
 auto& ptr=cached[k][aid];if(!ptr)ptr=make_unique<Cache>();auto&v=ptr->rows[e];
 if(!(ptr->built>>e&1)){
  M rows[87]{};for(M h=a;h;h&=h-1){auto z=rule[k][e][bit(h)];for(int j=0;j<87;j++)rows[j]|=z[j];}
  for(int j=0;j<87;j++)if(rows[j]){
   auto it=find_if(v.begin(),v.end(),[&](R r){return r.c==rows[j];});
   if(it==v.end())v.push_back({M(1)<<j,rows[j]});else it->b|=M(1)<<j;
  }
  sort(v.begin(),v.end(),[](R x,R y){return pc(x.b)*pc(x.c)>pc(y.b)*pc(y.c);});
  ptr->built|=M(1)<<e;
 }
 for(auto r:v)if((b&r.b)&&(c&r.c))return true;return false;
}
int build(vector<int> g){
 int cur=tree.size();Node v{};v.size=g.size();v.rep=g[0];v.low={all,all};v.high={0,0};
 for(int h:g){if(leaf[h].n<leaf[v.rep].n)v.rep=h;for(int k=0;k<2;k++){v.low[k]&=leaf[h].p[k];v.high[k]|=leaf[h].p[k];}}
 for(int k=0;k<2;k++){v.aID[k][0]=maskid(k,v.low[k]);v.aID[k][1]=maskid(k,v.high[k]);}
 tree.push_back(v);
 if(g.size()>1){
  int best=-1,split=-1;
  for(int k=0;k<2;k++)for(M q=v.high[k]^v.low[k];q;q&=q-1){int e=bit(q);P mi[2]={{all,all},{all,all}},ma[2]={{0,0},{0,0}};int n[2]{};
   for(int h:g){auto p=leaf[h].p;int d=int(p[k]>>e&1);n[d]++;for(int z=0;z<2;z++){mi[d][z]&=p[z];ma[d][z]|=p[z];}}
   int sc=0;for(int d=0;d<2;d++)for(int z=0;z<2;z++)sc+=n[d]*(2*pc(mi[d][z]&~v.low[z])+pc(v.high[z]&~ma[d][z]));
   if(sc>best){best=sc;split=k*87+e;}
  }
  assert(split>=0);vector<int> s[2];for(int h:g)s[int(leaf[h].p[split/87]>>(split%87)&1)].push_back(h);
  for(int d=0;d<2;d++){int l=build(move(s[d]));tree[cur].c[d]=l;}
 }return cur;
}
struct Product{int n=INT_MAX;array<int,3> rep;};
map<P,Product> products;
L visits,blocks,covered;
void rectangle(int i,int j,int h,P live,P yes){
 visits++;const auto&a=tree[i],&b=tree[j],&c=tree[h];
 for(int k=0;k<2;k++)for(M z=live[k];z;z&=z-1){int e=bit(z);M flag=M(1)<<e;
  if(permits(k,e,a.aID[k][0],b.low[k],c.low[k])){yes[k]|=flag;live[k]^=flag;}
  else if(!permits(k,e,a.aID[k][1],b.high[k],c.high[k]))live[k]^=flag;
 }
 if(!(live[0]|live[1])){
  blocks++;covered+=L(a.size)*b.size*c.size;int n=leaf[a.rep].n+leaf[b.rep].n+leaf[c.rep].n;
  auto &o=products[yes];if(n<o.n)o={n,{a.rep,b.rep,c.rep}};return;
 }
 if(a.size>=b.size&&a.size>=c.size){assert(a.size>1);for(int u:a.c)rectangle(u,j,h,live,yes);}
 else if(b.size>=c.size){assert(b.size>1);for(int u:b.c)rectangle(i,u,h,live,yes);}
 else{assert(c.size>1);for(int u:c.c)rectangle(i,j,u,live,yes);}
}
int main(){
 init();int n;cin>>n;for(int i=0;i<n;i++){string a,b;int sz;cin>>a>>b>>sz;P p{get(a),get(b)};assert(can(p).first==p);
  inventory[p]={sz,i,"S"};}
 const int seedsize=n;
 for(int round=1;round<=10;round++){
  auto start=chrono::steady_clock::now();leaf.clear();tree.clear();products.clear();visits=blocks=covered=0;
  for(auto [p,v]:inventory){assert(p[0]||!p[1]);if(!p[0])continue;set<P>seen;
   for(int t=0;t<6;t++){P s=tf(p,t);if(seen.insert(s).second)leaf.push_back({s,v.n,v.id,t});}}
  vector<int> g(leaf.size());iota(g.begin(),g.end(),0);build(g);
  cout<<"round "<<round<<" nonempty input orientations "<<g.size()<<" tree built"<<endl;
  rectangle(0,0,0,{four,all},{0,0});
  assert(covered==L(g.size())*g.size()*g.size());
  map<P,Rec> next;
  for(auto [p,v]:products){auto [s,t]=can(p);ostringstream ss;ss<<"T "<<t;
   for(int h:v.rep)ss<<" "<<leaf[h].id<<":"<<leaf[h].t;
   if(!next.count(s)||next[s].n>v.n)next[s]={v.n,-1,ss.str()};}
  int changed=0;for(auto&[s,v]:next){
   if(!inventory.count(s)||inventory[s].n>v.n){
    v.id=inventory.count(s)?inventory[s].id:int(inventory.size());inventory[s]=v;changed++;
    cout<<"realizer "<<v.id<<" order "<<v.n<<" "<<hx(s[0])<<" "<<hx(s[1])<<" "<<v.rule<<endl;}}
  cout<<"products excluding empty: ordered triples "<<covered<<" exact rectangles "<<blocks
      <<" ordered pair types "<<products.size()<<" canonical "<<next.size()<<" changes "<<changed
      <<" cumulative "<<inventory.size()<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
  if(!changed){
   map<int,int>hist;for(auto[s,v]:next)hist[v.n]++;cout<<"least triangle-only orders (including alternate seed realizers):";
   for(auto [n,c]:hist)cout<<" "<<n<<":"<<c;cout<<endl;break;
  }assert(round<10);
 }
 vector<P> types;for(auto[p,r]:inventory)if(p[0])types.push_back(p);
 int bad=0,gap=0;for(int i=0;i<(int)types.size();i++)for(int j=0;j<=i;j++)for(int t=0;t<6;t++){
  P b=tf(types[j],t);if(!(types[i][0]&perm(b[0],rv))){bad++;if(types[i][1]&perm(b[1],rv))gap++;}
 }
 cout<<"Exact final nonempty relation-pair/bijections tested "<<3LL*types.size()*(types.size()+1)
     <<" four-disjoint "<<bad<<" unrestricted-only "<<gap<<" types added "<<int(inventory.size())-seedsize<<endl;
}
'''
with tempfile.TemporaryDirectory() as d:
    p=Path(d);(p/"close.cpp").write_text(src)
    subprocess.run(["g++","-std=c++17","-O3","-mpopcnt","close.cpp","-o","close"],cwd=p,check=True)
    inp=f"{len(rows)}\n"+"\n".join(f"{a:x} {b:x} {n}" for a,b,n in rows)
    try:
        r=subprocess.run(["./close"],cwd=p,input=inp.encode(),capture_output=True,timeout=275)
        print(r.stdout.decode(),r.stderr.decode(),r.returncode)
    except subprocess.TimeoutExpired as e:
        print((e.stdout or b'').decode(),"timeout")
```
