```python
from pathlib import Path
from itertools import product, permutations, combinations
import networkx as nx
import tempfile, subprocess, base64, zlib

def unpack(s):
    return zlib.decompress(base64.b85decode(s.encode()))

gen = unpack(r"""c-n<l+j65g5PkPokl7jv6|%>8oZU%;*vEW<=fy=*TofDQ2p1AF*u?Yg+buzGQcmrQ+`4tQ&N<y?@>e0VeUl3(Obe~PDV=A&Kifu=Mip}7$mB(+Ly`#xc38i-;*C_rMhaLdq;?LOw{lw2)j~J5be^8lrr7I3J{_t<Ry9(4En#PKbYFdPG}9-0O6j`EwDZtS9K0a;oF#Rg9K#h|%%h|`vx)PoDso47xZhG7kEBbK5;a7+;YZiK@sf2LN72y@2w`Zy@}LRBBiP5@ZXuZUlz;F9#~&|_KaR)oL|s+dBUvSt?w+gK+$|u>B9yG~eNsGo07$YfV#4`?^e-(~l2(u(F;PXPt2#U+MIFL*3>-y{P=nj6`!%~3ZCKmE+Ab{E&Srq&qi6@uuV;rwZJ*L4E4{9uyE9>ZN;RZ%9ytBU`=G0cAqTjYC9;y9Ny&L|H}t2I5ugP_GDf<zs`idL><i7Glf4qmZmk@359fY5IkQuZQ^@JY)2^qdzzFH`i>x$Z5CcTe2n1*4r0ZqOfoOZZ<eHVNba@F^(=}kbnI&rwQb}T05n!`)r{!Dl_C7@bT5=h}D9eH6e5Q(%@JN*P2I;{1ogBQJF#8tJpI~V%l9HY6r5m$B`ZcS96Q2e&6-x8FyAQ;mNe2HHlE_dJQQ*3R9pZg*;)QiIEHe}I6wXQ46QMpt*vu^X-O8z9;S&w?Fd3h*o2_>-sjc*PO!++9Cbd_S(Tt)W08=jxWvS3STc2X8gup`V)2W4egZmvjkWXsaFxt?+3)xG<9^P_v#I|hf@-3XV=z2q@DTyC@b4z04{_)aRZ|hFC1SMm<U6NyN<0^TR54wNlDFgBGjOCCzO!8SFO>f9&sn`_KBmT(`sD4Zl>H%VI)xM!11n>)QoQao%K6>Q!RfRBxN>==(`XxLy!epR0Px{(<h@7lR*TFwAJyd&v2AkLxQzRai5Ym(o(>IbvSI)Yn$N2tgy?5Q524@Q60>+>pzr(nI@k}-|;U#`c6aR?nHeoU$Rilg;_QeZmw(p{%JwS*xRMnh<SGu6LG`OQbZt3m(jxOha&(A%hw&yOH47u^ZB<gJ9G_tC5QH%UZ2_0I{BBvBbl!AH6q0xNp#@>UoK_NUh`#twiZIVm_U?j7;mR}cEC%Cnl*>1`*-lY_;Jf>%M79bf1mT=*0uVJKt$APJgkeL!deooNszXo#|-y;VyCKvU;0fa8XTPq5JQ91VY_z-t%9ZZ9meBfz2!yZjKcp~32^Jl=J7JZ*>X1NDP2t!s{T3e&W6~M*BA0s%Mdz<QX5kqGLH<}Mf(8PMAY5&`DC<m+x9TR#SCyxf(mY{|)x~45**67pFG#QN48p&w1)=2*^!{sL#GRzKig2LX6fs#vamt7qJ=X`0f!@F?xeNS6{`gew&;g9QDo^M<skS1}cQOnY`rVKTG(Uq^o>a3X8fK<$dg4W5*Jfpdp?_xHR-}V$8FGSEooO>BI5~SuG+P#qt9Oa{CE{HgfwOI07R)$=DTd>lH&xwnd8-~hJr0#AY4Hn@cHc`Y{vQfzRviqGCG6pXFgqD7<i|xR1>F;{;5_VHH{D<qxuS?G7BboBbw+WJM)lpdIh5wzxuq0n4czf@a^I&=1-QqKM^T7xxcz)**K00+6ezD!q`2sBnX83D6Lob3b6f)nl{=*TXdGEI2>#c8_0Df#(`41X;lv)""")
prof = unpack(r"""c-n1MTW{hz5Ps)Zqz{ea#!wu3+c*wVU-tD#t3E~Eqg+cM7aBX1F3{h8W*ng9XeDs$@yvMUo6qA>ugd1tdKO8kRjz}(A8Z!#k<wkCYU|goY_yfqm?r$dN53qkW1TxF)MPiZ%EHkB^GKKLzH6+VzI~v~b@cTExt+mGU(dkosCIu=^XQc7F=M!QlFd+ZN2ee=jPQWGNuA+z9Ah&kWOvk018<(*Jh)CgX5?n(CS&HOLU?n=+{9;hZp;TaWwteLw#LDS8ULK!cuzlWwk~_T`EdUn4VtZvW->w`WaLRc+O%b6l})J~Ou1+~<F6D`UK+S~>AK`3UV?ZT%=i*y2oQ+g#Zrjr9FFo~!shJJXH<*w_WhbY^0?P+WDu5OKvxrh1*2HXsFcxEia2ER(tW>i5EIZHGn$aGCjOXRs4^*%|EW>{=A?Q6WS_0HYE|Fm&a<U1^MPDEUWS<0cub&X3Vi-Gv6F1&pU+1971$Cr0U9|g@>N=e6+IH_pEzCZUaXqOT^D}@;DpY?47qhuDDyOjuzp&v9FJH-E%=L7^i_4V8O9gtO+$JYT1i}0y91~+36{;fe~>%mm2u>xZKJgH(@tWQo6=`_b*f9fj=ZU)D>0>*-0P$fs5WT~s+V;hHcX`<(eg?dKj5L1V&%FVghnNfU_*vsX*05p04phs5@2t|O68q)fCDqa(LI*lim>v&G0v4k(0y#&+jcS>^E$~La1u)jV<Hh*ghM#24+4mqT*SM8co$Ho#kV@ug7G>4Xn6fa%Z*svJh@ft)Pw_e3mMf?94EF@18wBq+28^5SIBE4{VBmTE`fPHqO!v}09O$ZjH~1)y$%lV0x{zqsEtg$qR!|I(=o%vKF*fTcY!$zelHg80A+}&<>}%=pi>OgyT6xvSb$9(hEM0UXV&b&AfL2tWr2B<r#jEz8owAwFhb68^(JZ)06+owzX?&FdQ~li;a)A?_yJs*X0Qept06fGuHc`>4c&nEwhNHrq22bTL0;1Q3%rXqVfq^g-WO$+J8{t2_SJwzEF)l%ly*%>3^dDNA+WPq;D562)#Bd-j&pW3%??P6!39KvS@i-Y_80~Z|KFnLL*N~)_dUhE&r>yk20f7!qdwyPY^}St0B_2)J?IwvdxEK=nL7Hzc8(y?RFR`-b`oWZ9MeX&+o=ya=T+vz_6`tFC$*hTOo?^b^f|}6SM9sO-u}e>J?_&gFSLLS3V6|?D%T1wy?_gEI(Gpenp(Fj0qrC|1A=CVNFi`$k8z~EDCp*7k#F+m(xyOzMhWCaL2Nh_xzQ-wLEU-pZwT4JK}B4toF`o#ugvujpz`VT`wij7=@pJ>ieJ+2MZt5hur@e5n8)#|U6H{7=AE|nT7W%WtKp8Xf$C&`oU*T}XL<p`2Nw1kfHi<L1-2cO!EU^VvYVvErxAUf_zmoHqlgu>Lyn)oVL{Lo#4M1dFV+^QcS+!;FboEVs1=4wXnWh=Vu)iY`Os<bJ>`F6KE55oJX90IY<wmC>^z_O&NdA30@!Rm^%<dq9vxIL`Qf#}H(mosR0BLP05HVd)~^=`C=IW|f2V@d*Z""")

P=nx.petersen_graph()
N=[sorted(P[i]) for i in P]
def boxes(v):
    bare=sorted(set(P)-{0,v})
    def end(x,y):return (x,N[x].index(y)) if x in (0,v) else x
    g=nx.Graph()
    for x,y in P.edges:g.add_edge(end(x,y),end(y,x))
    for x in (0,v):g.add_edges_from(combinations([(x,j) for j in range(3)],2))
    ports=[(x,j) for x in (0,v) for j in range(3)]
    d=dict(nx.all_pairs_shortest_path_length(g))
    result=set()
    for c in product(range(4),repeat=8):
        if any(c[i]==c[j] and d[x][y]<=(1,1,2,3)[c[i]]
               for i,x in enumerate(bare) for j,y in enumerate(bare[:i])):continue
        req=[]
        for p in ports:
            m,a,b=3,0,1
            for x,k in zip(bare,c):
                if k<2 and d[p][x]==1:m &= ~(1<<k)
                if k==2:a=max(a,3-d[p][x])
                if k==3:b=max(b,4-d[p][x])
            req.append((m,a,b))
        if v==1:
            i,j=N[0].index(v),3+N[v].index(0)
            for s,t,u in product(range(4),range(3),(1,2)):
                r=req.copy()
                for h,sign,cc,dd in ((i,s,t,u),(j,3^s,2-t,3-u)):
                    m,a,b=r[h];r[h]=(m&sign,max(a,cc),max(b,dd))
                result.add(tuple(12*m+4*a+b for m,a,b in r))
        else:
            short=[(i,j) for i in range(3) for j in range(3,6) if d[ports[i]][ports[j]]==2]
            assert len(short)==1
            for h in short[0]:
                r=req.copy();m,a,b=r[h];r[h]=(m,max(1,a),b)
                result.add(tuple(12*m+4*a+b for m,a,b in r))
    return sorted(result)
boxes2=[boxes(v) for v in (1,2)]
seeds=[]
for s in (r"c-j+`l9dyZ6ylYX)zuZ$)s^Fw1d)=w03VhDp8",r"c-j->l@yfZ1tDHZUOph3k5`gUkWUf-6;uJW"):
    r=unpack(s)
    seeds.append([tuple(r[j:j+6]) for j in range(0,len(r),6)])
assert all(set(s)<=set(b) for s,b in zip(seeds,boxes2))
keys=sorted({q for b in boxes2 for row in b for q in (row[:3],row[3:])})
ps=list(permutations(range(3)))
keys=sorted({tuple(q[j] for j in p) for q in keys for p in ps})
ix={q:i for i,q in enumerate(keys)}
data=[str(len(keys)),*[" ".join(map(str,q)) for q in keys]]
for p in ps:data+=[" ".join(str(ix[tuple(q[p.index(j)] for j in range(3))]) for q in keys)]
for b,s in zip(boxes2,seeds):
    data+=[str(len(b))]
    data+=["%d %d"%(ix[q[:3]],ix[q[3:]]) for q in s+b]
data+=["14 28 76 515 1027 4129 2128 8226 3584 14336 1156 648 416 8464 4416",
       "18 50 131077 74 16404 65545 8257 32804 26624 45056 99328 133632 132224 82176 416 4232 832 4624 3074"]

main=r'''
using L=long long;
struct Rect{int x,y;};
struct Item{int g,v,k;B sig;};
int main(){
 int m;cin>>m;vector<B> accept(m);
 for(int j=0;j<m;j++){int t[3];for(int&x:t)cin>>x;
 for(int i=0;i<4913;i++){
 bool ok=true;int k=0;
 for(int w:{289,17,1}){auto x=state(i/w%17);int y=t[k++];
 if((x.c<2&&!(y/12>>x.c&1))||x.a<y/4%3||x.b<y%4){ok=false;break;}}
 if(ok)accept[j].set(i);
 }}
 vector<int> pm[6];for(auto&r:pm){r.resize(m);for(int&x:r)cin>>x;}
 vector<Rect> bx[2],seed[2];
 for(int j=0;j<2;j++){int n;cin>>n;seed[j].resize(4);bx[j].resize(n);
 for(auto*q:{&seed[j],&bx[j]})for(auto&r:*q)cin>>r.x>>r.y;}
 census(16);vector<G> gs;for(int n=4;n<=16;n+=2)for(auto&g:cub[n])gs.push_back(g);
 for(int i=0;i<2;i++){G g;cin>>g.n;for(int j=0;j<g.n;j++)cin>>g.a[j];gs.push_back(g);}
 // Intern unpermuted signatures to keep only one full profile bitset per distinct signature.
 unordered_map<B,int> sigids;vector<B> sigs;vector<array<int,4>> items[2][256];
 int sample[4][3]={{-1,-1,-1},{-1,-1,-1},{-1,-1,-1},{-1,-1,-1}};
 L total=0;map<int,L> polar;
 for(int gi=0;gi<(int)gs.size();gi++)for(int v=0;v<gs[gi].n;v++){
 Piece h(gs[gi],v);if(!h.connected())continue;
 B s=h.profiles();auto [pos,fresh]=sigids.emplace(s,sigs.size());
 if(fresh)sigs.push_back(s);int id=pos->second;
 int low=0;
 for(int i=s._Find_first();i<4913;i=s._Find_next(i)){int pat=0;bool ok=true;
 for(int w:{289,17,1}){auto x=state(i/w%17);if(x.c>=2||x.b<2){ok=false;break;}pat=2*pat+x.c;}
 if(ok)low|=1<<min(pat,7-pat);}
 polar[low]+=6;total+=6;
 for(int b=0;b<2;b++)for(int k=0;k<6;k++){
 int mask=0;for(int j=0;j<4;j++){auto r=seed[b][j];mask|=(s&accept[pm[k][r.x]]).any()<<(2*j);
 mask|=(s&accept[pm[k][r.y]]).any()<<(2*j+1);}
 items[b][mask].push_back({gi,v,k,id});}
 }
 cout<<"library "<<total<<" exact pre-permutation signatures "<<sigs.size()<<endl;
 cout<<"AAA/AAB/ABA/ABB low-port options, all D clearances >=2 (unpermuted labels, multiplicity six):";
 for(auto&[m,c]:polar)cout<<" "<<m<<":"<<c;cout<<endl;
 for(int b=0;b<2;b++){
 L nbad=0,passed=0;set<pair<int,int>> residual;
 for(int x=0;x<256;x++)for(int y=0;y<256;y++)if(!(x&(y>>1)&85)&&!items[b][x].empty()&&!items[b][y].empty()){
 nbad+=L(items[b][x].size())*items[b][y].size();
 for(auto i:items[b][x])residual.insert({i[3],i[2]});
 for(auto i:items[b][y])residual.insert({i[3],i[2]});}
 struct Flags{vector<uint64_t>x,y;};map<pair<int,int>,Flags> flags;
 int W=(bx[b].size()+63)/64;
 for(auto [id,k]:residual){auto&f=flags[{id,k}];f.x.assign(W,0);f.y.assign(W,0);
 const B&s=sigs[id];vector<bool> pass(m);
 for(int i=0;i<m;i++)pass[i]=(s&accept[pm[k][i]]).any();
 for(int j=0;j<(int)bx[b].size();j++){auto r=bx[b][j];
 if(pass[r.x])f.x[j/64]|=1ull<<(j%64);if(pass[r.y])f.y[j/64]|=1ull<<(j%64);}}
 int printed=0;set<int> extra;
 for(int x=0;x<256;x++)for(int y=0;y<256;y++)if(!(x&(y>>1)&85)&&!items[b][x].empty()&&!items[b][y].empty())
 for(auto i:items[b][x])for(auto j:items[b][y]){
 auto&f=flags.at({i[3],i[2]}).x;auto&g=flags.at({j[3],j[2]}).y;int wit=-1;
 for(int w=0;w<W;w++)if(auto z=f[w]&g[w]){wit=w*64+__builtin_ctzll(z);break;}
 if(wit>=0){passed++;extra.insert(wit);}else if(printed++<5){
 cout<<"residual sites 0,"<<b+1;for(auto u:{i,j}){cout<<" [del "<<u[1]<<" perm "<<u[2]<<" rows";
 for(int n=0;n<gs[u[0]].n;n++)cout<<" "<<gs[u[0]].a[n];cout<<"]";}cout<<endl;}}
 cout<<"sites 0,"<<b+1<<" after seed "<<nbad<<" additionally certified "<<passed<<" remaining "<<nbad-passed<<" of "<<total*total<<" used extra boxes "<<extra.size()<<endl;
 cout<<"extra box indices";for(int j:extra)cout<<" "<<j;cout<<endl;
 }
}
'''
with tempfile.TemporaryDirectory(dir=".") as d:
    p=Path(d)
    (p/"go.cpp").write_bytes(gen+prof+main.encode())
    subprocess.run(["g++","-O3","-std=c++17","go.cpp","-o","go"],cwd=p,check=True)
    subprocess.run(["./go"],cwd=p,input="\n".join(data),text=True,check=True,timeout=265)
```
