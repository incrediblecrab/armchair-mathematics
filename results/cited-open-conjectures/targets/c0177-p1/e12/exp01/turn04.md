```python
from pathlib import Path
import base64, zlib, tempfile, subprocess

def unpack(s):
    return zlib.decompress(base64.b85decode(s.encode())).decode()

gen = unpack(r"""c-n<l+j65g5PkPokl7jv6|%>8oZU%;*vEW<=fy=*TofDQ2p1AF*u?Yg+buzGQcmrQ+`4tQ&N<y?@>e0VeUl3(Obe~PDV=A&Kifu=Mip}7$mB(+Ly`#xc38i-;*C_rMhaLdq;?LOw{lw2)j~J5be^8lrr7I3J{_t<Ry9(4En#PKbYFdPG}9-0O6j`EwDZtS9K0a;oF#Rg9K#h|%%h|`vx)PoDso47xZhG7kEBbK5;a7+;YZiK@sf2LN72y@2w`Zy@}LRBBiP5@ZXuZUlz;F9#~&|_KaR)oL|s+dBUvSt?w+gK+$|u>B9yG~eNsGo07$YfV#4`?^e-(~l2(u(F;PXPt2#U+MIFL*3>-y{P=nj6`!%~3ZCKmE+Ab{E&Srq&qi6@uuV;rwZJ*L4E4{9uyE9>ZN;RZ%9ytBU`=G0cAqTjYC9;y9Ny&L|H}t2I5ugP_GDf<zs`idL><i7Glf4qmZmk@359fY5IkQuZQ^@JY)2^qdzzFH`i>x$Z5CcTe2n1*4r0ZqOfoOZZ<eHVNba@F^(=}kbnI&rwQb}T05n!`)r{!Dl_C7@bT5=h}D9eH6e5Q(%@JN*P2I;{1ogBQJF#8tJpI~V%l9HY6r5m$B`ZcS96Q2e&6-x8FyAQ;mNe2HHlE_dJQQ*3R9pZg*;)QiIEHe}I6wXQ46QMpt*vu^X-O8z9;S&w?Fd3h*o2_>-sjc*PO!++9Cbd_S(Tt)W08=jxWvS3STc2X8gup`V)2W4egZmvjkWXsaFxt?+3)xG<9^P_v#I|hf@-3XV=z2q@DTyC@b4z04{_)aRZ|hFC1SMm<U6NyN<0^TR54wNlDFgBGjOCCzO!8SFO>f9&sn`_KBmT(`sD4Zl>H%VI)xM!11n>)QoQao%K6>Q!RfRBxN>==(`XxLy!epR0Px{(<h@7lR*TFwAJyd&v2AkLxQzRai5Ym(o(>IbvSI)Yn$N2tgy?5Q524@Q60>+>pzr(nI@k}-|;U#`c6aR?nHeoU$Rilg;_QeZmw(p{%JwS*xRMnh<SGu6LG`OQbZt3m(jxOha&(A%hw&yOH47u^ZB<gJ9G_tC5QH%UZ2_0I{BBvBbl!AH6q0xNp#@>UoK_NUh`#twiZIVm_U?j7;mR}cEC%Cnl*>1`*-lY_;Jf>%M79bf1mT=*0uVJKt$APJgkeL!deooNszXo#|-y;VyCKvU;0fa8XTPq5JQ91VY_z-t%9ZZ9meBfz2!yZjKcp~32^Jl=J7JZ*>X1NDP2t!s{T3e&W6~M*BA0s%Mdz<QX5kqGLH<}Mf(8PMAY5&`DC<m+x9TR#SCyxf(mY{|)x~45**67pFG#QN48p&w1)=2*^!{sL#GRzKig2LX6fs#vamt7qJ=X`0f!@F?xeNS6{`gew&;g9QDo^M<skS1}cQOnY`rVKTG(Uq^o>a3X8fK<$dg4W5*Jfpdp?_xHR-}V$8FGSEooO>BI5~SuG+P#qt9Oa{CE{HgfwOI07R)$=DTd>lH&xwnd8-~hJr0#AY4Hn@cHc`Y{vQfzRviqGCG6pXFgqD7<i|xR1>F;{;5_VHH{D<qxuS?G7BboBbw+WJM)lpdIh5wzxuq0n4czf@a^I&=1-QqKM^T7xxcz)**K00+6ezD!q`2sBnX83D6Lob3b6f)nl{=*TXdGEI2>#c8_0Df#(`41X;lv)""")
prof = unpack(r"""c-n1MTW{hz5Ps)Zqz{ea#!wu3+c*wVU-tD#t3E~Eqg+cM7aBX1F3{h8W*ng9XeDs$@yvMUo6qA>ugd1tdKO8kRjz}(A8Z!#k<wkCYU|goY_yfqm?r$dN53qkW1TxF)MPiZ%EHkB^GKKLzH6+VzI~v~b@cTExt+mGU(dkosCIu=^XQc7F=M!QlFd+ZN2ee=jPQWGNuA+z9Ah&kWOvk018<(*Jh)CgX5?n(CS&HOLU?n=+{9;hZp;TaWwteLw#LDS8ULK!cuzlWwk~_T`EdUn4VtZvW->w`WaLRc+O%b6l})J~Ou1+~<F6D`UK+S~>AK`3UV?ZT%=i*y2oQ+g#Zrjr9FFo~!shJJXH<*w_WhbY^0?P+WDu5OKvxrh1*2HXsFcxEia2ER(tW>i5EIZHGn$aGCjOXRs4^*%|EW>{=A?Q6WS_0HYE|Fm&a<U1^MPDEUWS<0cub&X3Vi-Gv6F1&pU+1971$Cr0U9|g@>N=e6+IH_pEzCZUaXqOT^D}@;DpY?47qhuDDyOjuzp&v9FJH-E%=L7^i_4V8O9gtO+$JYT1i}0y91~+36{;fe~>%mm2u>xZKJgH(@tWQo6=`_b*f9fj=ZU)D>0>*-0P$fs5WT~s+V;hHcX`<(eg?dKj5L1V&%FVghnNfU_*vsX*05p04phs5@2t|O68q)fCDqa(LI*lim>v&G0v4k(0y#&+jcS>^E$~La1u)jV<Hh*ghM#24+4mqT*SM8co$Ho#kV@ug7G>4Xn6fa%Z*svJh@ft)Pw_e3mMf?94EF@18wBq+28^5SIBE4{VBmTE`fPHqO!v}09O$ZjH~1)y$%lV0x{zqsEtg$qR!|I(=o%vKF*fTcY!$zelHg80A+}&<>}%=pi>OgyT6xvSb$9(hEM0UXV&b&AfL2tWr2B<r#jEz8owAwFhb68^(JZ)06+owzX?&FdQ~li;a)A?_yJs*X0Qept06fGuHc`>4c&nEwhNHrq22bTL0;1Q3%rXqVfq^g-WO$+J8{t2_SJwzEF)l%ly*%>3^dDNA+WPq;D562)#Bd-j&pW3%??P6!39KvS@i-Y_80~Z|KFnLL*N~)_dUhE&r>yk20f7!qdwyPY^}St0B_2)J?IwvdxEK=nL7Hzc8(y?RFR`-b`oWZ9MeX&+o=ya=T+vz_6`tFC$*hTOo?^b^f|}6SM9sO-u}e>J?_&gFSLLS3V6|?D%T1wy?_gEI(Gpenp(Fj0qrC|1A=CVNFi`$k8z~EDCp*7k#F+m(xyOzMhWCaL2Nh_xzQ-wLEU-pZwT4JK}B4toF`o#ugvujpz`VT`wij7=@pJ>ieJ+2MZt5hur@e5n8)#|U6H{7=AE|nT7W%WtKp8Xf$C&`oU*T}XL<p`2Nw1kfHi<L1-2cO!EU^VvYVvErxAUf_zmoHqlgu>Lyn)oVL{Lo#4M1dFV+^QcS+!;FboEVs1=4wXnWh=Vu)iY`Os<bJ>`F6KE55oJX90IY<wmC>^z_O&NdA30@!Rm^%<dq9vxIL`Qf#}H(mosR0BLP05HVd)~^=`C=IW|f2V@d*Z""")

main = r'''
int pm[6][4913], am[6][8];
struct Type{
 G base; int v,adj; B cl;
 array<vector<int>,6> maximal;
};
vector<Type> lib;
bool harder(const Type&t,const B&cl,int adj){
 for(int k=0;k<6;k++)if(!(adj&~am[k][t.adj])){
  bool yes=true;
  for(int i:t.maximal[k])if(!cl[i]){yes=false;break;}
  if(yes)return true;
 }
 return false;
}
void insert(const G&g,int v,Piece&h){
 B cl=closure(h.profiles());
 int adj=0;
 for(int j=0;j<3;j++)if(h.g.a[h.p[(j+1)%3]]>>h.p[(j+2)%3]&1)adj|=1<<j;
 for(const Type&t:lib)if(harder(t,cl,adj))return;
 B mx=cl;
 for(int i=0;i<4913;i++)if(cl[i])for(int j=0;j<3;j++)for(int k:nxt[j][i])if(k>=0)mx.reset(k);
 Type t{g,v,adj,cl,{}};
 for(int k=0;k<6;k++){
  for(int i=0;i<4913;i++)if(mx[i])t.maximal[k].push_back(pm[k][i]);
  sort(t.maximal[k].begin(),t.maximal[k].end(),[](int a,int b){
   // Test demanding clearance constraints first.
   auto weight=[](int x){int s=0;for(int w:{1,17,289}){auto d=state(x/w%17);s+=d.a+d.b;}return s;};
   return weight(a)>weight(b);
  });
 }
 lib.erase(remove_if(lib.begin(),lib.end(),[&](const Type&u){return harder(t,u.cl,u.adj);}),lib.end());
 lib.push_back(move(t));
}
int main(){
 init();int p[]={0,1,2},k=0;
 do{
 for(int i=0;i<4913;i++){int t[]={i/289,i/17%17,i%17};pm[k][i]=idx(t[p[0]],t[p[1]],t[p[2]]);}
 for(int a=0;a<8;a++)for(int j=0;j<3;j++)am[k][a]|=((a>>p[j])&1)<<j;
 k++;
 }while(next_permutation(p,p+3));
 census(16);vector<G>ctrl;
 for(int i=0;i<2;i++){G g;cin>>g.n;for(int j=0;j<g.n;j++)cin>>g.a[j];ctrl.push_back(g);}
 auto process=[&](const vector<G>&gs,int tag){
  int cnt=0;for(auto&g:gs)for(int v=0;v<g.n;v++){
   Piece h(g,v);if(h.connected()){insert(g,v,h);cnt++;}}
  cout<<"group "<<tag<<" connected "<<cnt<<" cumulative minimal permutation orbits "<<lib.size()<<endl;
 };
 process(ctrl,0);
 for(int n=4;n<=16;n+=2)process(cub[n],n);
 ofstream out("minimal.txt");
 for(auto&t:lib){
  out<<t.base.n<<" "<<t.v;
  for(int j=0;j<t.base.n;j++)out<<" "<<t.base.a[j];
  out<<"\n";
 }
}
'''
with tempfile.TemporaryDirectory(dir=".") as d:
    p = Path(d)
    (p/"go.cpp").write_text(gen+prof+main)
    subprocess.run(["g++","-std=c++17","-O3","go.cpp","-o","go"],cwd=p,check=True)
    subprocess.run(["./go"],cwd=p,input="""14 28 76 515 1027 4129 2128 8226 3584 14336 1156 648 416 8464 4416
18 50 131077 74 16404 65545 8257 32804 26624 45056 99328 133632 132224 82176 416 4232 832 4624 3074
""",text=True,check=True,timeout=277)
    rows = (p/"minimal.txt").read_bytes()
    blob = base64.b85encode(zlib.compress(rows,9)).decode()
    print("minimal library compressed length",len(blob))
    if len(blob)<19000:
        print("MINLIB",blob)
    else:
        print("first 10 minimal representatives",rows.splitlines()[:10])
```
