```python
import base64, zlib, itertools as it, tempfile, subprocess
from collections import Counter
from pathlib import Path

def unpack(s):
    return zlib.decompress(base64.b85decode(s.encode()))

gen = unpack(r"""c-n<l+j65g5PkPokl7jv6|%>8oZU%;*vEW<=fy=*TofDQ2p1AF*u?Yg+buzGQcmrQ+`4tQ&N<y?@>e0VeUl3(Obe~PDV=A&Kifu=Mip}7$mB(+Ly`#xc38i-;*C_rMhaLdq;?LOw{lw2)j~J5be^8lrr7I3J{_t<Ry9(4En#PKbYFdPG}9-0O6j`EwDZtS9K0a;oF#Rg9K#h|%%h|`vx)PoDso47xZhG7kEBbK5;a7+;YZiK@sf2LN72y@2w`Zy@}LRBBiP5@ZXuZUlz;F9#~&|_KaR)oL|s+dBUvSt?w+gK+$|u>B9yG~eNsGo07$YfV#4`?^e-(~l2(u(F;PXPt2#U+MIFL*3>-y{P=nj6`!%~3ZCKmE+Ab{E&Srq&qi6@uuV;rwZJ*L4E4{9uyE9>ZN;RZ%9ytBU`=G0cAqTjYC9;y9Ny&L|H}t2I5ugP_GDf<zs`idL><i7Glf4qmZmk@359fY5IkQuZQ^@JY)2^qdzzFH`i>x$Z5CcTe2n1*4r0ZqOfoOZZ<eHVNba@F^(=}kbnI&rwQb}T05n!`)r{!Dl_C7@bT5=h}D9eH6e5Q(%@JN*P2I;{1ogBQJF#8tJpI~V%l9HY6r5m$B`ZcS96Q2e&6-x8FyAQ;mNe2HHlE_dJQQ*3R9pZg*;)QiIEHe}I6wXQ46QMpt*vu^X-O8z9;S&w?Fd3h*o2_>-sjc*PO!++9Cbd_S(Tt)W08=jxWvS3STc2X8gup`V)2W4egZmvjkWXsaFxt?+3)xG<9^P_v#I|hf@-3XV=z2q@DTyC@b4z04{_)aRZ|hFC1SMm<U6NyN<0^TR54wNlDFgBGjOCCzO!8SFO>f9&sn`_KBmT(`sD4Zl>H%VI)xM!11n>)QoQao%K6>Q!RfRBxN>==(`XxLy!epR0Px{(<h@7lR*TFwAJyd&v2AkLxQzRai5Ym(o(>IbvSI)Yn$N2tgy?5Q524@Q60>+>pzr(nI@k}-|;U#`c6aR?nHeoU$Rilg;_QeZmw(p{%JwS*xRMnh<SGu6LG`OQbZt3m(jxOha&(A%hw&yOH47u^ZB<gJ9G_tC5QH%UZ2_0I{BBvBbl!AH6q0xNp#@>UoK_NUh`#twiZIVm_U?j7;mR}cEC%Cnl*>1`*-lY_;Jf>%M79bf1mT=*0uVJKt$APJgkeL!deooNszXo#|-y;VyCKvU;0fa8XTPq5JQ91VY_z-t%9ZZ9meBfz2!yZjKcp~32^Jl=J7JZ*>X1NDP2t!s{T3e&W6~M*BA0s%Mdz<QX5kqGLH<}Mf(8PMAY5&`DC<m+x9TR#SCyxf(mY{|)x~45**67pFG#QN48p&w1)=2*^!{sL#GRzKig2LX6fs#vamt7qJ=X`0f!@F?xeNS6{`gew&;g9QDo^M<skS1}cQOnY`rVKTG(Uq^o>a3X8fK<$dg4W5*Jfpdp?_xHR-}V$8FGSEooO>BI5~SuG+P#qt9Oa{CE{HgfwOI07R)$=DTd>lH&xwnd8-~hJr0#AY4Hn@cHc`Y{vQfzRviqGCG6pXFgqD7<i|xR1>F;{;5_VHH{D<qxuS?G7BboBbw+WJM)lpdIh5wzxuq0n4czf@a^I&=1-QqKM^T7xxcz)**K00+6ezD!q`2sBnX83D6Lob3b6f)nl{=*TXdGEI2>#c8_0Df#(`41X;lv)""")
prof = unpack(r"""c-n1MTW{hz5Ps)Zqz{ea#!wu3+c*wVU-tD#t3E~Eqg+cM7aBX1F3{h8W*ng9XeDs$@yvMUo6qA>ugd1tdKO8kRjz}(A8Z!#k<wkCYU|goY_yfqm?r$dN53qkW1TxF)MPiZ%EHkB^GKKLzH6+VzI~v~b@cTExt+mGU(dkosCIu=^XQc7F=M!QlFd+ZN2ee=jPQWGNuA+z9Ah&kWOvk018<(*Jh)CgX5?n(CS&HOLU?n=+{9;hZp;TaWwteLw#LDS8ULK!cuzlWwk~_T`EdUn4VtZvW->w`WaLRc+O%b6l})J~Ou1+~<F6D`UK+S~>AK`3UV?ZT%=i*y2oQ+g#Zrjr9FFo~!shJJXH<*w_WhbY^0?P+WDu5OKvxrh1*2HXsFcxEia2ER(tW>i5EIZHGn$aGCjOXRs4^*%|EW>{=A?Q6WS_0HYE|Fm&a<U1^MPDEUWS<0cub&X3Vi-Gv6F1&pU+1971$Cr0U9|g@>N=e6+IH_pEzCZUaXqOT^D}@;DpY?47qhuDDyOjuzp&v9FJH-E%=L7^i_4V8O9gtO+$JYT1i}0y91~+36{;fe~>%mm2u>xZKJgH(@tWQo6=`_b*f9fj=ZU)D>0>*-0P$fs5WT~s+V;hHcX`<(eg?dKj5L1V&%FVghnNfU_*vsX*05p04phs5@2t|O68q)fCDqa(LI*lim>v&G0v4k(0y#&+jcS>^E$~La1u)jV<Hh*ghM#24+4mqT*SM8co$Ho#kV@ug7G>4Xn6fa%Z*svJh@ft)Pw_e3mMf?94EF@18wBq+28^5SIBE4{VBmTE`fPHqO!v}09O$ZjH~1)y$%lV0x{zqsEtg$qR!|I(=o%vKF*fTcY!$zelHg80A+}&<>}%=pi>OgyT6xvSb$9(hEM0UXV&b&AfL2tWr2B<r#jEz8owAwFhb68^(JZ)06+owzX?&FdQ~li;a)A?_yJs*X0Qept06fGuHc`>4c&nEwhNHrq22bTL0;1Q3%rXqVfq^g-WO$+J8{t2_SJwzEF)l%ly*%>3^dDNA+WPq;D562)#Bd-j&pW3%??P6!39KvS@i-Y_80~Z|KFnLL*N~)_dUhE&r>yk20f7!qdwyPY^}St0B_2)J?IwvdxEK=nL7Hzc8(y?RFR`-b`oWZ9MeX&+o=ya=T+vz_6`tFC$*hTOo?^b^f|}6SM9sO-u}e>J?_&gFSLLS3V6|?D%T1wy?_gEI(Gpenp(Fj0qrC|1A=CVNFi`$k8z~EDCp*7k#F+m(xyOzMhWCaL2Nh_xzQ-wLEU-pZwT4JK}B4toF`o#ugvujpz`VT`wij7=@pJ>ieJ+2MZt5hur@e5n8)#|U6H{7=AE|nT7W%WtKp8Xf$C&`oU*T}XL<p`2Nw1kfHi<L1-2cO!EU^VvYVvErxAUf_zmoHqlgu>Lyn)oVL{Lo#4M1dFV+^QcS+!;FboEVs1=4wXnWh=Vu)iY`Os<bJ>`F6KE55oJX90IY<wmC>^z_O&NdA30@!Rm^%<dq9vxIL`Qf#}H(mosR0BLP05HVd)~^=`C=IW|f2V@d*Z""")

def enc(m,c,d): return 12*m+4*c+d
def dec(t): return (t//12,t//4%3,t%4)
def harder(t,u):
    a,b,c=dec(t);x,y,z=dec(u)
    return not(a&~x) and b>=y and c>=z

# Test whether replacing an already coloured bare vertex can ALWAYS be done
# while keeping the exterior colours fixed. Enumerate exterior requirements;
# these are an overapproximation, so passing is a sufficient certificate.
states=[(k,c,d) for k in range(4) for c in range(3) for d in range(4)
        if (k==2)==(c==0) and (k==3)==(d==0)]
perm=list(it.permutations(range(3)))
def maximal(qs):
    qs=sorted(set(qs),key=lambda q:sum(20*(2-dec(t)[0].bit_count())+dec(t)[1]+dec(t)[2] for t in q),reverse=True)
    keep=[]
    for q in qs:
        if not any(all(harder(t,u) for t,u in zip(p,q)) for p in keep):keep.append(q)
    return keep
root=[]
for k in (0,2,3):
    qs=[]
    for t in it.product(states,repeat=3):
        if any(s==k if k<2 else c<2 if k==2 else d<3 for s,c,d in t):continue
        # A cycle through an unexpanded quotient vertex has length at least 5:
        # different branches cannot reach the SAME high vertex in 0+0 or 0+1
        # steps from the two neighbors. Distinct high vertices conflict there.
        if any(c+e<1 or d+f<2 for (_,c,d),(_,e,f) in it.combinations(t,2)):continue
        qs.append(tuple(enc(3^(1<<s) if s<2 else 3,2-c,3-d) for s,c,d in t))
    root.append(maximal(qs))
print("maximal exterior contexts for low,C,D",list(map(len,root)),flush=True)
boxes=[]
for s in (r"c-j+`l9dyZ6ylYX)zuZ$)s^Fw1d)=w03VhDp8",r"c-j->l@yfZ1tDHZUOph3k5`gUkWUf-6;uJW"):
    b=unpack(s)
    boxes.append([(tuple(b[i:i+3]),tuple(b[i+3:i+6])) for i in range(0,len(b),6)])
keys=sorted(set(it.chain.from_iterable(root))|{q for rr in boxes for pair in rr for q in pair})
allkeys=sorted({tuple(q[i] for i in p) for p in perm for q in keys})
index={q:i for i,q in enumerate(allkeys)}
data=[str(len(allkeys)),*[" ".join(map(str,q)) for q in allkeys]]
for rr in root:data+=[" ".join(map(str,[len(rr),*[index[q] for q in rr]]))]
for rr in boxes:
    data+=[" ".join(str(index[q]) for pair in rr for q in pair)]
for p in perm:
    data+=[" ".join(str(index[tuple(q[p.index(j)] for j in range(3))]) for q in allkeys)]
data+=["14 28 76 515 1027 4129 2128 8226 3584 14336 1156 648 416 8464 4416",
       "18 50 131077 74 16404 65545 8257 32804 26624 45056 99328 133632 132224 82176 416 4232 832 4624 3074"]
main=r'''
int main(){
 int m;cin>>m;vector<array<int,3>> key(m);vector<B> accept(m);
 for(int j=0;j<m;j++){
 for(int&x:key[j])cin>>x;
 for(int i=0;i<4913;i++){
 bool ok=true;int k=0;
 for(int w:{289,17,1}){auto x=state(i/w%17);int t=key[j][k++];
 if((x.c<2&&!(t/12>>x.c&1))||x.a<t/4%3||x.b<t%4){ok=false;break;}}
 if(ok)accept[j].set(i);
 }}
 vector<int> roots[3],pm[6];int bx[2][8];for(auto&r:roots){int k;cin>>k;r.resize(k);for(int&x:r)cin>>x;}
 for(auto&r:bx)for(int&x:r)cin>>x;
 for(auto&r:pm){r.resize(m);for(int&x:r)cin>>x;}
 census(16);vector<G> gs;
 for(int n=4;n<=16;n+=2)for(auto&g:cub[n])gs.push_back(g);
 for(int i=0;i<2;i++){G g;cin>>g.n;for(int j=0;j<g.n;j++)cin>>g.a[j];gs.push_back(g);}
 using L=long long;L ext[8]={},hist[2][256]={},n=0;
 map<pair<int,int>,L> failcounts;map<string,L> extTypes;
 for(auto&g:gs)for(int v=0;v<g.n;v++){
 Piece h(g,v);if(!h.connected())continue;
 B sig=h.profiles();vector<bool> pass(m);
 for(int j=0;j<m;j++)pass[j]=(sig&accept[j]).any();
 for(auto&r:pm){
 n++;int role=0;string bits;
 for(int k=0;k<3;k++){
 int nf=0;for(int j:roots[k]){nf+=!pass[r[j]];bits+=pass[r[j]]?'1':'0';}
 role|=(nf==0)<<k;failcounts[{k,nf}]++;}
 ext[role]++;extTypes[bits]++;
 for(int b=0;b<2;b++){int s=0;for(int i=0;i<8;i++)s|=pass[r[bx[b][i]]]<<i;hist[b][s]++;}
 }}
 cout<<"port ordered library "<<n<<endl;
 for(int b=0;b<2;b++){
 L bad=0;int types=0;
 for(int x=0;x<256;x++)if(hist[b][x]){types++;
 for(int y=0;y<256;y++)if(hist[b][y]&&!(x&(y>>1)&85))bad+=hist[b][x]*hist[b][y];}
 cout<<"two-site "<<b<<" classes "<<types<<" D-free rectangles covered "<<n*n-bad<<" out of "<<n*n<<endl;
 cout<<"failed signature pairs:";int shown=0;for(int x=0;x<256;x++)for(int y=0;y<256;y++)
 if(hist[b][x]&&hist[b][y]&&!(x&(y>>1)&85)&&shown++<10)cout<<" "<<x<<","<<y;
 cout<<endl;}
 cout<<"unconditional extension by old bare colour (bit 0=low,1=C,2=D):";
 for(int i=0;i<8;i++)cout<<" "<<i<<":"<<ext[i];cout<<endl;
 cout<<"distinct exterior capability types "<<extTypes.size()<<endl;
 for(int k=0;k<3;k++){cout<<"maximal contexts failed, histogram for root type "<<k<<":";
 for(auto&[p,c]:failcounts)if(p.first==k)cout<<" "<<p.second<<":"<<c;cout<<endl;}
 ofstream f("types");for(auto&[s,c]:extTypes)f<<s<<" "<<c<<"\n";
}
'''
with tempfile.TemporaryDirectory(dir=".") as d:
    p=Path(d)
    (p/"go.cpp").write_bytes(gen+prof+main.encode())
    subprocess.run(["g++","-O3","-std=c++17","go.cpp","-o","go"],cwd=p,check=True)
    subprocess.run(["./go"],cwd=p,input="\n".join(data),text=True,check=True,timeout=269)
    rows=(p/"types").read_bytes()
    blob=base64.b85encode(zlib.compress(rows,9)).decode()
    print("exterior spectrum compressed size",len(blob))
    if len(blob)<12000:print("EXT",blob)
```
