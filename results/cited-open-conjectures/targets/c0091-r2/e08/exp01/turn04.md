```python
from pathlib import Path
import tempfile, subprocess, zlib, base64
w=Path(tempfile.mkdtemp())
def unpack(s): return zlib.decompress(base64.b85decode(s)).decode()
gen=unpack("""c-nncOLL<*5Wf3YXlkn{6e}K+cpix?ZzY$x`0A63q<9Eh#t{TThL||NeY=IQXJ)f|ftJ+$_3Kk>^q11fzDXsS$Er4;O`Rs=@npLgHAd+T(b1DMWt2z)C){nWM5B$`XqobUV<{S?>#wuNnvXyrW#X?$OS?+eO{K}>W8A2Ht@LAAlu6O(+HWa8qUOH%56z@LSf$aDJgL@SqEh=H+Qs5}%G(PuZR70A_u03vX^_a7{1V@+mP_7iTz%^`Zf5Cpb`!_J^>q*gGDZ#OsD1DeDnJjWu9~DKKe`cFk!T%!4@Gxm^4Uq8EJ-rRBl1$Hlt>?gZyA1HX&0^A@IeI4eE!O#^{bOxzy{lGWVTjaQ}BQrVhT7UD=NFKV5#PskH?C3E0S4T#f-@KlGGwVUGj6Q_R`N#K^rsx!xa7qvLer*`^=v`@q8JeN-Ux^RQ8#MT$?u$^K>krC$X1dz5oZf^~Kk3*JIet=*4v~PI)G@@!kywgRIv|)+!V=-;M>gpzdv50k^oYwMh16Nbk>-)ObugC?vr2q2l2V<Q*LD;8110bt01WE~HlT&E~)3$Kwdf9T&x(q?z%PLL2CjcgF_l-bt&AB+_gJfjwb?0rC@yE>7sJwAE_GWx#TAa|87pss?($)UA))){T`|FTjO>C<n-Lp3^QDC2xhobv_pXjVl@D7%2K4dOn~RWo-l^v>`{?emsHS!PzT1!wt%Tc>BG0_brDg(`}86<2L;w7d8vWng0!(TYmU=6Qtx~p}c_peLq1?-oE#LOD8Onk4~WWeU={h_q3t319w@pH<F*zL;WK6JZ!`ryT|Yt*7&y~+cMZ?Z+`5Xr%dr-^DJfTw^SN?gJN9>Ob9O`hJ_{gkW&MX`fCAf^1QnVGU=1JpI9ydyRc6?AvFChtUg^(1Geo#j2hdk^g>K&hle1Co^57bAjGF(lm3z3knT_wq@it~rk8fGyvU?3s`-xvk!>02)Yaj%?Uj{$VW-j1=%PwxCDX^JsGKjE(}VNHg2YXdOJLC%GifSEwy3EKue?Px+Bt<XQr47Nb7?-9IG0zpm;<Lupa<~4w<#!_!ii$iOypC!hj-vHj*{G0%(9LC8x=)VH|ijLdU9~S_{v^<oP-49UPmkrg*4!r+jYWHyWaIo9r7dfZ5LHl^lFouEjqAcpnGH>B_Q`wio3^SkB^<L*HaiTaGS!nw|aeL<?E0_C*YL<*8U(HxYe79^Z}4s0Z@AZD#SF_!GaBG<d8-_pYa^ha9ZR1^A)StdFWJaLtcdI*?KdvZ-A!mLT8mU+tZ!?rGn}03yws*G8+c{U8^)?8t!Co@!Pc=60}FO+e~l{Ysz0HWn;E|n*hQ!f^wA4CmZ(=9FJ!nBcYBX9HixW-fqtPgc*fz4>M9~`-FXTHSJ_Ujehvh4&{EPtMddqh|R=Kdw6i*oFDkX69*{uDf<nB;eaeVP)g4jb^~$jz$|{sRQTsR_u#k-!zoI(a5iO`aC+XQ6VUqfoH|8(@&Ga2xp#_ZJo7{bkg)d#!P@sUg9ZX#y7LCicW2MtkR1FDPHBYiZ=d|R(69-se*n&93%~""")
rel=unpack("""c-nndO>>(_5WV|Xu&Ih_#vn&v87mq_zHRmp<(3mQRt*SS2n?7R6l_WP?b|(oEGOBma*gJ*`@QbhjV~IN7LV4FuU1W3XxE#qG`mo`ZendMrON)1YO`1AYqHW-StYg9WlbnqS}l#sLg{^-=%y~Lr?e$sNlWQ{KU*yPDW&XqH0IFBrZvy@{Zg@YxmPy-Fmb)>>5YFo`z)h)ojiO90SReG?hO?T?C>c&{@A2>0_Itr?2=j~L|sM6V_FdEsH>z{6N*O$iDJhKFkr<gk##L!0$4cyLeV|$uEUw&`=gWbiL>Jq_5gIu?Kxg}Ab+jHSWq0eZD(x9cbC46%dyLjy@wrm*d;MUA~^T3u#{#N8cWwIocjKaFPOEow2Z>(<g+iFhbGU#CtlHY=z1cY-3oTGE7P_0qpa8JJz~e$GGk`IrJVaP0qa0cQNfkI!rTzb;4};Pl%k6RUlNxF!P_a!szz;Ak&H8V*oO*eSSS8~D-L+ZV%w$|2a<mDMk5ubV^?q<Q^;GG3Ldi#D1ftF=Sj9Cb7I>yneK?BMXCwich?}&6K6u1R4S=8IU(YFc1ziX^~U#lQSB#=>v+d5K7a@GF~F<mczC3zjV+vSgV`<H0^a?(A%C$uWi`cU2R=*T(hlJ(9d1SFT~=ZG$rCm~mh`>`p+Q2lfJ5GgcL#e%ZQH=B6JL?EdIc5m)M%;GvLMw-f>kd;WHh+mfa^_wd1o7hXtEeygZMTdUEkS!a{cbtyYY`FzzMuc0)NU9eDh8XEGo;~Dl-nnnSdkfJ;`fB(ztoy$znmg%ao3;ot9@n{L|El%;e*gDc}#GXuF9G>3u=@yl~zg4lqWCLklAXR}V5*3ChHR3uQ)8${R80>rIFdq~irBy_SUnSWi&s(&$#x{nCm6U>8H#0o?MhFuhx?q9)CCTC8IIn&$*J>D-^%e>mvdi5zhWl^6{WhOC`xGXk`I`}(_VYET9`ESy4x?o5PJ0g8;f`7O@Z1<r92_Y<ihOYnym`>nXlpP(0ZD+vA4!X>b}u#DvEBqndQnx{{wNUJN@qNBVy>or^MvF!o{JRWza6^}z{q&X47k*AdltLU`ygkT%KxpaNIx}4fXLYD62+#gqCIgY5wlR<XiU82tF+=QX5wBp1K0)z-*JQESJ$pVN*Dp&?W!mA_xb6{Rz@rM}z`29`Xz2RQR1<?18;^7f;c)tg#6Rh)LSp1Z8d58>9v~G_2a~#KRXS?NjNpOQQ^a>gt?7{+gwalafI};S<)buCd>a@0p)d}X0n7z6wi1~V1Uq+86XWz{DYVua_ZxEaBR-Qa)PKetC!8eE&y*JZW>a5Em>Dzc!8ZG@^jzw3Fm=WA;_}F!#L}~anIso$=9k86`Bc2ZgcSta&#<q&N>t0qddAyS0PK?kkb{MPk_1${r{mD;r<y9Pdgp@tA=MjG%tY*Bo0>+=|U`fR`&p7w)Tz?L~?%nl#(rE~#tKtRXrF(-~#jN2w?D24lq#J0I>>NhZnSJxzNyaG3wgtyWoqI#!m#6>7;5$g_7w~LA3A`kHOh9^_u#6bb+(~fvA15OMorId+h1M_`_Z+=93|$=h`A|FCzJLeNui}>=SKI((1Kdgsf?-2x8{d^+Lvf#@#65rqMg9kbfB}UKpTN_<IjDMudWMGdFXF%;8~""")
uf=r'''
struct State{
 U eq[21],neq[21]{};
 State(){for(int i=0;i<21;i++)eq[i]=1u<<i;}
 void diff(int a,int b){
  if(neq[a]>>b&1)return;
  U A=eq[a],B=eq[b];assert(!(A&B));
  for(U q=A;q;q&=q-1)neq[lo(q)]|=B;
  for(U q=B;q;q&=q-1)neq[lo(q)]|=A;
 }
 void merge(int a,int b){
  U A=eq[a],B=eq[b];if(A==B)return;assert(!(neq[a]&B));
  U S=A|B,D=neq[a]|neq[b];
  for(U q=S;q;q&=q-1){int i=lo(q);eq[i]=S;neq[i]=D;}
  for(U q=D;q;q&=q-1)neq[lo(q)]|=S;
 }
};
struct Inf{
 int tri[18][3],term[6],n=0;State base;
 Inf(const G&g,int N,int z){
  int k=0;
  for(int i=0;i<N;i++)if(i!=z){
   int j=0;
   for(U q=g.a[i];q;q&=q-1){int y=lo(q);
    if(y==z){term[2*k]=i;term[2*k+1]=y=N+k;k++;}
    base.diff(i,y);tri[n][j++]=y;}
   n++;
  }
 }
 bool dfs(State s,U rem){
  while(rem){
   bool mod=false;int best=-1,ways=4,opts=0;
   for(U q=rem;q;q&=q-1){
    int i=lo(q),*t=tri[i],m=0,p=-1;
    for(int j=0;j<3;j++){
     int a=t[j],b=t[(j+1)%3];
     if(s.eq[a]>>b&1){p=j;break;}
     if(!(s.neq[a]>>b&1))m|=1<<j;
    }
    if(p>=0){
     int a=t[p],c=t[(p+2)%3];if(s.eq[a]>>c&1)return false;
     s.diff(a,c);rem^=1u<<i;mod=true;continue;
    }
    if(!m)return false;
    int w=pc(m);
    if(w==1){int j=lo(m);s.merge(t[j],t[(j+1)%3]);s.diff(t[j],t[(j+2)%3]);rem^=1u<<i;mod=true;}
    else if(w<ways){best=i;ways=w;opts=m;}
   }
   if(mod)continue;
   int *t=tri[best];rem^=1u<<best;
   for(;opts;opts&=opts-1){int j=lo(opts);State b=s;b.merge(t[j],t[(j+1)%3]);b.diff(t[j],t[(j+2)%3]);if(dfs(b,rem))return true;}
   return false;
  }
  return true;
 }
 bool solve(int boundary){
  State s=base;
  if(boundary>=0){auto &v=st[boundary];
   for(int i=0;i<6;i++)for(int j=0;j<i;j++){
    int a=term[i],b=term[j];
    if(v[i]==v[j]){if(s.neq[a]>>b&1)return false;s.merge(a,b);}
    else{if(s.eq[a]>>b&1)return false;s.diff(a,b);}
   }}
  return dfs(s,(1u<<n)-1);
 }
};
'''
main=r'''
struct Job{int id,z,type,orientation;};
int main(){
 init();const M ALL=(M(1)<<87)-1;
 vector<vector<G>> levels(8);auto&first=levels[0];first.resize(1);
 for(int i=0;i<4;i++)for(int j=0;j<i;j++)first[0].e(i,j);first[0].hash(4);first[0].cls(4);
 unordered_map<M,pair<int,int>,MaskHash> cache;map<M,int> index;vector<M> types;vector<long long> count;
 vector<vector<Job>> jobs(8);
 for(int l=0;l<8;l++){
  int n=2*l+4;if(l)levels[l]=expand(levels[l-1],n);
  for(int id=0;id<(int)levels[l].size();id++){auto&g=levels[l][id];for(U q=reps(g,n);q;q&=q-1){
   int z=lo(q);M a=Four().run(g,n,z);
   if(!cache.count(a)){M b=a;int orient=0;for(int t=2;t<12;t+=2){M x=transform(a,t);if(x<b){b=x;orient=t;}}
    if(!index.count(b)){index[b]=types.size();types.push_back(b);count.push_back(0);}
    cache[a]={index[b],orient};}
   auto[k,t]=cache[a];count[k]++;jobs[l].push_back({id,z,k,t});
  }}
 }
 int K=types.size();vector<bool> critical(K);vector<M> upper=types;
 vector<array<int,3>> bad;long long labelled=0;
 for(int i=0;i<K;i++)if(types[i])for(int j=0;j<=i;j++)if(types[j])for(int t=1;t<12;t+=2){
  if(types[i]&transform(types[j],t))continue;bad.push_back({i,j,t});critical[i]=critical[j]=true;
  labelled+=i==j?count[i]*(count[i]+1)/2:count[i]*count[j];}
 cout<<"types "<<K<<" nonempty-disjoint type/bijections "<<bad.size()<<" actual unordered shore pairs with bijections "<<labelled<<endl;
 for(int i=0;i<K;i++)if(critical[i])cout<<"critical "<<i<<" "<<hx(types[i])<<" count "<<count[i]<<endl;
 vector<vector<int>> stabil(K);for(int i=0;i<K;i++)for(int t=0;t<12;t+=2)if(transform(types[i],t)==types[i])stabil[i].push_back(t);
 int anyempty=0;long long calls=0,empties=0;
 for(int l=0;l<8;l++){
  int n=4+2*l;for(auto j:jobs[l]){
   int k=j.type;if(types[k]&&!critical[k])continue;
   Inf inf(levels[l][j.id],n,j.z);
   if(!types[k]){empties++;if(inf.solve(-1)){anyempty++;cout<<"empty4 feasible-any "<<n<<" "<<j.id<<" "<<j.z<<endl;}continue;}
   for(int b=0;b<87;b++){
    int canon=tr[j.orientation][b];if((upper[k]>>canon)&1)continue;
    calls++;if(inf.solve(b)){
     for(int t:stabil[k])upper[k]|=M(1)<<tr[t][canon];
    }
   }
  }
  cout<<"level "<<n<<" cumulative boundary queries "<<calls<<" empty checks "<<empties<<" feasible "<<anyempty<<endl;
 }
 int gaps=0;
 for(auto [i,j,t]:bad)if(upper[i]&transform(upper[j],t)){gaps++;cout<<"gap "<<i<<" "<<j<<" "<<t<<endl;}
 for(int i=0;i<K;i++)if(critical[i])cout<<"union "<<hx(types[i])<<" "<<hx(upper[i])<<endl;
 cout<<"nonempty gaps "<<gaps<<endl;
 // For future triangle closure, retain undominated oriented lower/upper bounds.
 using P=pair<M,M>;vector<P> all;
 for(int i=0;i<K;i++)if(types[i])for(int t=0;t<12;t+=2)
  all.push_back({transform(types[i],t),critical[i]?transform(upper[i],t):ALL});
 sort(all.begin(),all.end());all.erase(unique(all.begin(),all.end()),all.end());
 set<P> mins;
 for(auto [a,b]:all){
  bool dom=false;for(auto [c,d]:all)if((a!=c||b!=d)&&!(c&~a)&&!(b&~d)){dom=true;break;}
  if(!dom){P m{a,b};for(int t=2;t<12;t+=2)m=min(m,P{transform(a,t),transform(b,t)});mins.insert(m);}
 }
 cout<<"inductive bounding pairs (lower4 upperINF), modulo ports "<<mins.size()<<endl;
 for(auto [a,b]:mins)cout<<hx(a)<<":"<<hx(b)<<" ";cout<<endl;
}
'''
(w/"s.cpp").write_text(gen+rel+uf+main)
subprocess.run(["g++","-O3","-std=c++17","-march=native","s.cpp","-o","s"],cwd=w,check=True)
try:
    r=subprocess.run(["./s"],cwd=w,capture_output=True,timeout=275)
    print(r.stdout.decode(),r.stderr.decode(),r.returncode)
except subprocess.TimeoutExpired as e:
    print((e.stdout or b'').decode(), "timeout")
```
