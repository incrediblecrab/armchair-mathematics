```python
from pathlib import Path
import tempfile, subprocess, base64, zlib

def unpack(s):
    return zlib.decompress(base64.b85decode(s.encode()))

gen=unpack(r"""c-n<l+j65g5PkPokl7jv6|%>8oZU%;*vEW<=fy=*TofDQ2p1AF*u?Yg+buzGQcmrQ+`4tQ&N<y?@>e0VeUl3(Obe~PDV=A&Kifu=Mip}7$mB(+Ly`#xc38i-;*C_rMhaLdq;?LOw{lw2)j~J5be^8lrr7I3J{_t<Ry9(4En#PKbYFdPG}9-0O6j`EwDZtS9K0a;oF#Rg9K#h|%%h|`vx)PoDso47xZhG7kEBbK5;a7+;YZiK@sf2LN72y@2w`Zy@}LRBBiP5@ZXuZUlz;F9#~&|_KaR)oL|s+dBUvSt?w+gK+$|u>B9yG~eNsGo07$YfV#4`?^e-(~l2(u(F;PXPt2#U+MIFL*3>-y{P=nj6`!%~3ZCKmE+Ab{E&Srq&qi6@uuV;rwZJ*L4E4{9uyE9>ZN;RZ%9ytBU`=G0cAqTjYC9;y9Ny&L|H}t2I5ugP_GDf<zs`idL><i7Glf4qmZmk@359fY5IkQuZQ^@JY)2^qdzzFH`i>x$Z5CcTe2n1*4r0ZqOfoOZZ<eHVNba@F^(=}kbnI&rwQb}T05n!`)r{!Dl_C7@bT5=h}D9eH6e5Q(%@JN*P2I;{1ogBQJF#8tJpI~V%l9HY6r5m$B`ZcS96Q2e&6-x8FyAQ;mNe2HHlE_dJQQ*3R9pZg*;)QiIEHe}I6wXQ46QMpt*vu^X-O8z9;S&w?Fd3h*o2_>-sjc*PO!++9Cbd_S(Tt)W08=jxWvS3STc2X8gup`V)2W4egZmvjkWXsaFxt?+3)xG<9^P_v#I|hf@-3XV=z2q@DTyC@b4z04{_)aRZ|hFC1SMm<U6NyN<0^TR54wNlDFgBGjOCCzO!8SFO>f9&sn`_KBmT(`sD4Zl>H%VI)xM!11n>)QoQao%K6>Q!RfRBxN>==(`XxLy!epR0Px{(<h@7lR*TFwAJyd&v2AkLxQzRai5Ym(o(>IbvSI)Yn$N2tgy?5Q524@Q60>+>pzr(nI@k}-|;U#`c6aR?nHeoU$Rilg;_QeZmw(p{%JwS*xRMnh<SGu6LG`OQbZt3m(jxOha&(A%hw&yOH47u^ZB<gJ9G_tC5QH%UZ2_0I{BBvBbl!AH6q0xNp#@>UoK_NUh`#twiZIVm_U?j7;mR}cEC%Cnl*>1`*-lY_;Jf>%M79bf1mT=*0uVJKt$APJgkeL!deooNszXo#|-y;VyCKvU;0fa8XTPq5JQ91VY_z-t%9ZZ9meBfz2!yZjKcp~32^Jl=J7JZ*>X1NDP2t!s{T3e&W6~M*BA0s%Mdz<QX5kqGLH<}Mf(8PMAY5&`DC<m+x9TR#SCyxf(mY{|)x~45**67pFG#QN48p&w1)=2*^!{sL#GRzKig2LX6fs#vamt7qJ=X`0f!@F?xeNS6{`gew&;g9QDo^M<skS1}cQOnY`rVKTG(Uq^o>a3X8fK<$dg4W5*Jfpdp?_xHR-}V$8FGSEooO>BI5~SuG+P#qt9Oa{CE{HgfwOI07R)$=DTd>lH&xwnd8-~hJr0#AY4Hn@cHc`Y{vQfzRviqGCG6pXFgqD7<i|xR1>F;{;5_VHH{D<qxuS?G7BboBbw+WJM)lpdIh5wzxuq0n4czf@a^I&=1-QqKM^T7xxcz)**K00+6ezD!q`2sBnX83D6Lob3b6f)nl{=*TXdGEI2>#c8_0Df#(`41X;lv)""")
prof=unpack(r"""c-n1MTW{hz5Ps)Zqz{ea#!wu3+c*wVU-tD#t3E~Eqg+cM7aBX1F3{h8W*ng9XeDs$@yvMUo6qA>ugd1tdKO8kRjz}(A8Z!#k<wkCYU|goY_yfqm?r$dN53qkW1TxF)MPiZ%EHkB^GKKLzH6+VzI~v~b@cTExt+mGU(dkosCIu=^XQc7F=M!QlFd+ZN2ee=jPQWGNuA+z9Ah&kWOvk018<(*Jh)CgX5?n(CS&HOLU?n=+{9;hZp;TaWwteLw#LDS8ULK!cuzlWwk~_T`EdUn4VtZvW->w`WaLRc+O%b6l})J~Ou1+~<F6D`UK+S~>AK`3UV?ZT%=i*y2oQ+g#Zrjr9FFo~!shJJXH<*w_WhbY^0?P+WDu5OKvxrh1*2HXsFcxEia2ER(tW>i5EIZHGn$aGCjOXRs4^*%|EW>{=A?Q6WS_0HYE|Fm&a<U1^MPDEUWS<0cub&X3Vi-Gv6F1&pU+1971$Cr0U9|g@>N=e6+IH_pEzCZUaXqOT^D}@;DpY?47qhuDDyOjuzp&v9FJH-E%=L7^i_4V8O9gtO+$JYT1i}0y91~+36{;fe~>%mm2u>xZKJgH(@tWQo6=`_b*f9fj=ZU)D>0>*-0P$fs5WT~s+V;hHcX`<(eg?dKj5L1V&%FVghnNfU_*vsX*05p04phs5@2t|O68q)fCDqa(LI*lim>v&G0v4k(0y#&+jcS>^E$~La1u)jV<Hh*ghM#24+4mqT*SM8co$Ho#kV@ug7G>4Xn6fa%Z*svJh@ft)Pw_e3mMf?94EF@18wBq+28^5SIBE4{VBmTE`fPHqO!v}09O$ZjH~1)y$%lV0x{zqsEtg$qR!|I(=o%vKF*fTcY!$zelHg80A+}&<>}%=pi>OgyT6xvSb$9(hEM0UXV&b&AfL2tWr2B<r#jEz8owAwFhb68^(JZ)06+owzX?&FdQ~li;a)A?_yJs*X0Qept06fGuHc`>4c&nEwhNHrq22bTL0;1Q3%rXqVfq^g-WO$+J8{t2_SJwzEF)l%ly*%>3^dDNA+WPq;D562)#Bd-j&pW3%??P6!39KvS@i-Y_80~Z|KFnLL*N~)_dUhE&r>yk20f7!qdwyPY^}St0B_2)J?IwvdxEK=nL7Hzc8(y?RFR`-b`oWZ9MeX&+o=ya=T+vz_6`tFC$*hTOo?^b^f|}6SM9sO-u}e>J?_&gFSLLS3V6|?D%T1wy?_gEI(Gpenp(Fj0qrC|1A=CVNFi`$k8z~EDCp*7k#F+m(xyOzMhWCaL2Nh_xzQ-wLEU-pZwT4JK}B4toF`o#ugvujpz`VT`wij7=@pJ>ieJ+2MZt5hur@e5n8)#|U6H{7=AE|nT7W%WtKp8Xf$C&`oU*T}XL<p`2Nw1kfHi<L1-2cO!EU^VvYVvErxAUf_zmoHqlgu>Lyn)oVL{Lo#4M1dFV+^QcS+!;FboEVs1=4wXnWh=Vu)iY`Os<bJ>`F6KE55oJX90IY<wmC>^z_O&NdA30@!Rm^%<dq9vxIL`Qf#}H(mosR0BLP05HVd)~^=`C=IW|f2V@d*Z""")

# A template need not reproduce port colours. It suffices that every exterior
# which accepts the old template accepts its replacement, with exterior colours
# unchanged. Exterior distances are measured after removing the entire piece.
main=r'''
using W=uint64_t;
struct Lang{
 array<W,77>w{};
 void set(int i){w[i/64]|=1ull<<(i%64);}
 bool has(int i)const{return w[i/64]>>(i%64)&1;}
 int size()const{int n=0;for(auto x:w)n+=__builtin_popcountll(x);return n;}
 bool subset(const Lang&b)const{for(int j=0;j<77;j++)if(w[j]&~b.w[j])return false;return true;}
 void merge(const Lang&b){for(int j=0;j<77;j++)w[j]|=b.w[j];}
 void meet(const Lang&b){for(int j=0;j<77;j++)w[j]&=b.w[j];}
};
Lang compat[4913],shortcut[9];int pm[6][4913];bool nod[4913],low[4913];
void prep(){
 int p[]={0,1,2},k=0;
 do{for(int i=0;i<4913;i++){int t[]={i/289,i/17%17,i%17};pm[k][i]=idx(t[p[0]],t[p[1]],t[p[2]]);}k++;}
 while(next_permutation(p,p+3));
 for(int i=0;i<4913;i++){
 S x[]={state(i/289),state(i/17%17),state(i%17)};
 nod[i]=true;low[i]=true;
 for(auto s:x){if(s.c==3)nod[i]=false;if(s.c>=2)low[i]=false;}
 for(int j=0;j<4913;j++){
 bool ok=true;int k=0;
 for(int w:{289,17,1}){auto y=state(j/w%17),a=x[k++];
 if((a.c<2&&a.c==y.c)||a.a+y.a<2||a.b+y.b<3){ok=false;break;}}
 if(ok)compat[i].set(j);}
 for(int a=0;a<9;a++){
 bool ok=true;for(int j=0;j<3;j++){
 S u=x[(j+1)%3],v=x[(j+2)%3];
 if(a==8){if(u.a+v.a<1||u.b+v.b<2)ok=false;}
 else if((a>>j&1)&&u.b+v.b==0)ok=false;}
 if(ok)shortcut[a].set(i);
 }}
}
Lang make(const B&s,int adj,int mode){
 Lang r;for(int i=s._Find_first();i<4913;i=s._Find_next(i))
 if(mode==0||(mode==1?nod[i]:low[i]))r.merge(compat[i]);r.meet(shortcut[adj]);return r;
}
Lang reorder(const Lang&h,int k){Lang x;for(int i=0;i<4913;i++)if(h.has(i))x.set(pm[k][i]);return x;}
struct T{G g;int v;array<Lang,6> perm;};
struct Item{int gi,v,a;B s;};
int main(){
 prep();census(16);vector<G>gs;
 for(int n=4;n<=16;n+=2)for(auto&g:cub[n])gs.push_back(g);
 for(int j=0;j<2;j++){G g;cin>>g.n;for(int i=0;i<g.n;i++)cin>>g.a[i];gs.push_back(g);}
 B bs;
 for(int c=0;c<4;c++){int t=enc(c,c==2?0:2,c==3?0:3);bs.set(idx(t,t,t));}
 Lang bare=make(bs,8,0);cout<<"bare contexts "<<bare.size()<<endl;
 vector<T> lib;vector<Item> items;
 for(int gi=0;gi<(int)gs.size();gi++){
 auto&g=gs[gi];
 for(int v=0;v<g.n;v++){
 Piece h(g,v);if(!h.connected())continue;
 int adj=0;for(int j=0;j<3;j++)if(h.g.a[h.p[(j+1)%3]]>>h.p[(j+2)%3]&1)adj|=1<<j;
 B s=h.profiles();Lang r=make(s,adj,0);items.push_back({gi,v,adj,s});
 bool covered=false;
 for(auto&t:lib){for(auto&l:t.perm)if(l.subset(r)){covered=true;break;}if(covered)break;}
 if(covered)continue;
 T t{g,v,{}};for(int j=0;j<6;j++)t.perm[j]=reorder(r,j);
 lib.erase(remove_if(lib.begin(),lib.end(),[&](const T&u){for(auto&l:t.perm)if(l.subset(u.perm[0]))return true;return false;}),lib.end());
 lib.push_back(move(t));}
 if(gi+1==gs.size()||gs[gi+1].n!=g.n)cout<<"through order "<<g.n<<" minimal exterior-language orbits "<<lib.size()<<endl;
 }
 ofstream f("mins");for(auto&t:lib){f<<t.g.n<<" "<<t.v;for(int i=0;i<t.g.n;i++)f<<" "<<t.g.a[i];f<<"\n";}
 // Test a small selectable menu of templates. All three ports of a template
 // can optionally be forbidden D. A realized template colouring need only
 // meet this restriction until that particular site is replaced.
 for(int mode=0;mode<=2;mode++){
 struct Entry{int gi,v,perm;Lang l;};vector<Entry> menu;
 for(auto&i:items){if(gs[i.gi].n>8)break;Lang l=make(i.s,i.a,mode);if(!l.size())continue;
 for(int k=0;k<6;k++){Lang q=reorder(l,k);bool same=false;for(auto&t:menu)if(t.l.w==q.w){same=true;break;}
 if(!same)menu.push_back({i.gi,i.v,k,q});}}
 vector<int> left(items.size());iota(left.begin(),left.end(),0);
 vector<Lang> caps;caps.reserve(items.size());for(auto&i:items)caps.push_back(make(i.s,i.a,0));
 vector<int> chosen;
 while(!left.empty()){
 int best=0,which=-2;
 for(int k=-1;k<(int)menu.size();k++){
 auto&l=k<0?bare:menu[k].l;int cnt=0;
 for(int i:left)cnt+=l.subset(caps[i]);
 if(cnt>best){best=cnt;which=k;}}
 if(!best)break;
 chosen.push_back(which);auto&l=which<0?bare:menu[which].l;
 left.erase(remove_if(left.begin(),left.end(),[&](int i){return l.subset(caps[i]);}),left.end());
 cout<<"mode "<<mode<<" choose ";
 if(which<0)cout<<"bare";else{auto&e=menu[which];auto&g=gs[e.gi];cout<<"del="<<e.v<<" perm="<<e.perm<<" rows=";
 for(int j=0;j<g.n;j++)cout<<g.a[j]<<",";}
 cout<<" contexts="<<l.size()<<" new="<<best<<" left="<<left.size()<<endl;
 }
 cout<<"mode "<<mode<<" menu "<<menu.size()<<" greedy size "<<chosen.size()<<" uncovered sorted-port deletions "<<left.size()<<endl;
 for(int j=0;j<min(4,(int)left.size());j++){auto&i=items[left[j]];auto&g=gs[i.gi];cout<<"uncovered base del="<<i.v<<" rows";
 for(int u=0;u<g.n;u++)cout<<" "<<g.a[u];cout<<endl;}
 }
}
'''
with tempfile.TemporaryDirectory(dir=".") as d:
    p=Path(d)
    (p/"go.cpp").write_bytes(gen+prof+main.encode())
    subprocess.run(["g++","-O3","-std=c++17","go.cpp","-o","go"],cwd=p,check=True)
    subprocess.run(["./go"],cwd=p,input="""14 28 76 515 1027 4129 2128 8226 3584 14336 1156 648 416 8464 4416
18 50 131077 74 16404 65545 8257 32804 26624 45056 99328 133632 132224 82176 416 4232 832 4624 3074
""",text=True,check=True,timeout=275)
    rows=(p/"mins").read_bytes()
    blob=base64.b85encode(zlib.compress(rows,9)).decode()
    print("minimum library blob length",len(blob))
    if len(blob)<11000:print("MIN",blob)
```
