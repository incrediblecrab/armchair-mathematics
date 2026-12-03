```python
from pathlib import Path
import tempfile, subprocess, base64, zlib

def unpack(s):
    return zlib.decompress(base64.b85decode(s.encode()))

gen=unpack(r"""c-n<l+j65g5PkPokl7jv6|%>8oZU%;*vEW<=fy=*TofDQ2p1AF*u?Yg+buzGQcmrQ+`4tQ&N<y?@>e0VeUl3(Obe~PDV=A&Kifu=Mip}7$mB(+Ly`#xc38i-;*C_rMhaLdq;?LOw{lw2)j~J5be^8lrr7I3J{_t<Ry9(4En#PKbYFdPG}9-0O6j`EwDZtS9K0a;oF#Rg9K#h|%%h|`vx)PoDso47xZhG7kEBbK5;a7+;YZiK@sf2LN72y@2w`Zy@}LRBBiP5@ZXuZUlz;F9#~&|_KaR)oL|s+dBUvSt?w+gK+$|u>B9yG~eNsGo07$YfV#4`?^e-(~l2(u(F;PXPt2#U+MIFL*3>-y{P=nj6`!%~3ZCKmE+Ab{E&Srq&qi6@uuV;rwZJ*L4E4{9uyE9>ZN;RZ%9ytBU`=G0cAqTjYC9;y9Ny&L|H}t2I5ugP_GDf<zs`idL><i7Glf4qmZmk@359fY5IkQuZQ^@JY)2^qdzzFH`i>x$Z5CcTe2n1*4r0ZqOfoOZZ<eHVNba@F^(=}kbnI&rwQb}T05n!`)r{!Dl_C7@bT5=h}D9eH6e5Q(%@JN*P2I;{1ogBQJF#8tJpI~V%l9HY6r5m$B`ZcS96Q2e&6-x8FyAQ;mNe2HHlE_dJQQ*3R9pZg*;)QiIEHe}I6wXQ46QMpt*vu^X-O8z9;S&w?Fd3h*o2_>-sjc*PO!++9Cbd_S(Tt)W08=jxWvS3STc2X8gup`V)2W4egZmvjkWXsaFxt?+3)xG<9^P_v#I|hf@-3XV=z2q@DTyC@b4z04{_)aRZ|hFC1SMm<U6NyN<0^TR54wNlDFgBGjOCCzO!8SFO>f9&sn`_KBmT(`sD4Zl>H%VI)xM!11n>)QoQao%K6>Q!RfRBxN>==(`XxLy!epR0Px{(<h@7lR*TFwAJyd&v2AkLxQzRai5Ym(o(>IbvSI)Yn$N2tgy?5Q524@Q60>+>pzr(nI@k}-|;U#`c6aR?nHeoU$Rilg;_QeZmw(p{%JwS*xRMnh<SGu6LG`OQbZt3m(jxOha&(A%hw&yOH47u^ZB<gJ9G_tC5QH%UZ2_0I{BBvBbl!AH6q0xNp#@>UoK_NUh`#twiZIVm_U?j7;mR}cEC%Cnl*>1`*-lY_;Jf>%M79bf1mT=*0uVJKt$APJgkeL!deooNszXo#|-y;VyCKvU;0fa8XTPq5JQ91VY_z-t%9ZZ9meBfz2!yZjKcp~32^Jl=J7JZ*>X1NDP2t!s{T3e&W6~M*BA0s%Mdz<QX5kqGLH<}Mf(8PMAY5&`DC<m+x9TR#SCyxf(mY{|)x~45**67pFG#QN48p&w1)=2*^!{sL#GRzKig2LX6fs#vamt7qJ=X`0f!@F?xeNS6{`gew&;g9QDo^M<skS1}cQOnY`rVKTG(Uq^o>a3X8fK<$dg4W5*Jfpdp?_xHR-}V$8FGSEooO>BI5~SuG+P#qt9Oa{CE{HgfwOI07R)$=DTd>lH&xwnd8-~hJr0#AY4Hn@cHc`Y{vQfzRviqGCG6pXFgqD7<i|xR1>F;{;5_VHH{D<qxuS?G7BboBbw+WJM)lpdIh5wzxuq0n4czf@a^I&=1-QqKM^T7xxcz)**K00+6ezD!q`2sBnX83D6Lob3b6f)nl{=*TXdGEI2>#c8_0Df#(`41X;lv)""")
prof=unpack(r"""c-n1MTW{hz5Ps)Zqz{ea#!wu3+c*wVU-tD#t3E~Eqg+cM7aBX1F3{h8W*ng9XeDs$@yvMUo6qA>ugd1tdKO8kRjz}(A8Z!#k<wkCYU|goY_yfqm?r$dN53qkW1TxF)MPiZ%EHkB^GKKLzH6+VzI~v~b@cTExt+mGU(dkosCIu=^XQc7F=M!QlFd+ZN2ee=jPQWGNuA+z9Ah&kWOvk018<(*Jh)CgX5?n(CS&HOLU?n=+{9;hZp;TaWwteLw#LDS8ULK!cuzlWwk~_T`EdUn4VtZvW->w`WaLRc+O%b6l})J~Ou1+~<F6D`UK+S~>AK`3UV?ZT%=i*y2oQ+g#Zrjr9FFo~!shJJXH<*w_WhbY^0?P+WDu5OKvxrh1*2HXsFcxEia2ER(tW>i5EIZHGn$aGCjOXRs4^*%|EW>{=A?Q6WS_0HYE|Fm&a<U1^MPDEUWS<0cub&X3Vi-Gv6F1&pU+1971$Cr0U9|g@>N=e6+IH_pEzCZUaXqOT^D}@;DpY?47qhuDDyOjuzp&v9FJH-E%=L7^i_4V8O9gtO+$JYT1i}0y91~+36{;fe~>%mm2u>xZKJgH(@tWQo6=`_b*f9fj=ZU)D>0>*-0P$fs5WT~s+V;hHcX`<(eg?dKj5L1V&%FVghnNfU_*vsX*05p04phs5@2t|O68q)fCDqa(LI*lim>v&G0v4k(0y#&+jcS>^E$~La1u)jV<Hh*ghM#24+4mqT*SM8co$Ho#kV@ug7G>4Xn6fa%Z*svJh@ft)Pw_e3mMf?94EF@18wBq+28^5SIBE4{VBmTE`fPHqO!v}09O$ZjH~1)y$%lV0x{zqsEtg$qR!|I(=o%vKF*fTcY!$zelHg80A+}&<>}%=pi>OgyT6xvSb$9(hEM0UXV&b&AfL2tWr2B<r#jEz8owAwFhb68^(JZ)06+owzX?&FdQ~li;a)A?_yJs*X0Qept06fGuHc`>4c&nEwhNHrq22bTL0;1Q3%rXqVfq^g-WO$+J8{t2_SJwzEF)l%ly*%>3^dDNA+WPq;D562)#Bd-j&pW3%??P6!39KvS@i-Y_80~Z|KFnLL*N~)_dUhE&r>yk20f7!qdwyPY^}St0B_2)J?IwvdxEK=nL7Hzc8(y?RFR`-b`oWZ9MeX&+o=ya=T+vz_6`tFC$*hTOo?^b^f|}6SM9sO-u}e>J?_&gFSLLS3V6|?D%T1wy?_gEI(Gpenp(Fj0qrC|1A=CVNFi`$k8z~EDCp*7k#F+m(xyOzMhWCaL2Nh_xzQ-wLEU-pZwT4JK}B4toF`o#ugvujpz`VT`wij7=@pJ>ieJ+2MZt5hur@e5n8)#|U6H{7=AE|nT7W%WtKp8Xf$C&`oU*T}XL<p`2Nw1kfHi<L1-2cO!EU^VvYVvErxAUf_zmoHqlgu>Lyn)oVL{Lo#4M1dFV+^QcS+!;FboEVs1=4wXnWh=Vu)iY`Os<bJ>`F6KE55oJX90IY<wmC>^z_O&NdA30@!Rm^%<dq9vxIL`Qf#}H(mosR0BLP05HVd)~^=`C=IW|f2V@d*Z""")

# Cut the quotient along its five spokes. A sufficient condition for joining
# the pentagons is opposite low signs at every spoke, C absent there, and D
# absent there and at all their neighbours. Do not prescribe the signs yet:
# compute the full relation between incoming/outgoing cycle-edge contracts
# conditional on the spoke sign. With all incidence ports D-free, the only
# extra cross-two-join constraint is C--bare--C.
main=r'''
using M=array<U,24>;
struct Data{M m;int gi,v,k;};
U allow[17]{},opp[17]{};int swapid[24];vector<Data> mins;
bool sub(const M&a,const M&b){for(int i=0;i<24;i++)if(a[i]&~b[i])return false;return true;}
void rect(M&m,U l,U r){for(;l;l&=l-1)m[lo(l)]|=r;}
int id(int mask,int c,int d){return mask*6+c*2+d-1;}
void prep(){
 for(int m=0;m<4;m++)for(int c=0;c<=2;c++)for(int d=1;d<=2;d++){
 int j=id(m,c,d),h=id(m^3,2-c,3-d);
 swapid[j]=id(((m&1)<<1)|((m&2)>>1),c,d);
 for(int t=0;t<17;t++){auto x=state(t);if(x.c==3||x.a<c||x.b<d)continue;
 if(x.c<2&&!(m>>x.c&1))continue;allow[t]|=1u<<j;opp[t]|=1u<<h;}
 }}
int main(){
 prep();census(16);vector<G>gs;
 for(int n=4;n<=16;n+=2)for(auto&g:cub[n])gs.push_back(g);
 for(int i=0;i<2;i++){G g;cin>>g.n;for(int j=0;j<g.n;j++)cin>>g.a[j];gs.push_back(g);}
 int order[6][3],p[]={0,1,2},k=0;
 do{copy(p,p+3,order[k++]);}while(next_permutation(p,p+3));
 int zero=0,n=0;map<int,int>zeroBase;
 ofstream dat("oriented",ios::binary);
 // Store just an inclusively minimal basis. If the empty relation occurs,
 // record it separately rather than letting it discard all nonempty cases.
 for(int gi=0;gi<(int)gs.size();gi++){
 auto&g=gs[gi];for(int v=0;v<g.n;v++){
 Piece h(g,v);if(!h.connected())continue;
 B s=h.profiles();array<M,6> mat{};
 for(int i=s._Find_first();i<4913;i=s._Find_next(i)){
 int z[]={i/289,i/17%17,i%17};if(!allow[z[0]]||!allow[z[1]]||!allow[z[2]])continue;
 for(int k=0;k<6;k++){auto&p=order[k];auto spoke=state(z[p[2]]);
 if(spoke.c==0&&spoke.b>=2)rect(mat[k],allow[z[p[0]]],opp[z[p[1]]]);}}
 for(int k=0;k<6;k++){M&m=mat[k];n++;
 if(m==M{}){zero++;zeroBase[g.n]++;continue;}
 bool done=false;for(auto&t:mins)if(sub(t.m,m)){done=true;break;}
 if(done)continue;
 mins.erase(remove_if(mins.begin(),mins.end(),[&](const Data&t){return sub(m,t.m);}),mins.end());
 mins.push_back({m,gi,v,k});}
 }
 if(gi+1==gs.size()||gs[gi+1].n!=g.n)cout<<"through group "<<g.n<<" nonempty minimal pentagon transfers "<<mins.size()<<" empty "<<zero<<endl;
 }
 M bare{};
 for(int t:{0,1}){
 int l=enc(0,t?1:2,3),r=enc(0,t?2:1,3);rect(bare,allow[l],opp[r]);}
 ofstream out("mat");for(auto m:{bare}){for(auto r:m)out<<r<<" ";out<<"\n";}
 for(auto&t:mins){for(auto r:t.m)out<<r<<" ";out<<"\n";}
 map<int,int>bySize;int coversBare=0,coveredByBare=0;
 for(auto&t:mins){int sz=0;for(auto r:t.m)sz+=pc(r);bySize[sz]++;coversBare+=sub(bare,t.m);coveredByBare+=sub(t.m,bare);}
 cout<<"ordered "<<n<<" no clean-spoke transition "<<zero<<" minima above/below bare "<<coversBare<<"/"<<coveredByBare<<endl;
 cout<<"zero by order";for(auto [n,c]:zeroBase)cout<<" "<<n<<":"<<c;cout<<endl;
 cout<<"minimal transition counts";for(auto [n,c]:bySize)cout<<" "<<n<<":"<<c;cout<<endl;
}
'''
with tempfile.TemporaryDirectory(dir=".") as d:
    p=Path(d)
    (p/"go.cpp").write_bytes(gen+prof+main.encode())
    subprocess.run(["g++","-O3","-std=c++17","go.cpp","-o","go"],cwd=p,check=True)
    subprocess.run(["./go"],cwd=p,input="""14 28 76 515 1027 4129 2128 8226 3584 14336 1156 648 416 8464 4416
18 50 131077 74 16404 65545 8257 32804 26624 45056 99328 133632 132224 82176 416 4232 832 4624 3074
""",text=True,check=True,timeout=269)
    rows=(p/"mat").read_bytes()
    blob=base64.b85encode(zlib.compress(rows,9)).decode()
    print("minimal transfer matrix blob length",len(blob))
    if len(blob)<12000:print("TRANSFER",blob)
```
